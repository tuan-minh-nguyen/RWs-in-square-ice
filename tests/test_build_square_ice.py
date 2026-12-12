from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent


class BuildContentClusterTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="build-cluster-")
        self.work = Path(self.temp.name)
        (self.work / "scripts").mkdir()
        (self.work / "SquareIce").mkdir()
        shutil.copy2(ROOT / "scripts/build_square_ice.py", self.work / "scripts")
        (self.work / "lakefile.lean").write_text("package plugin")
        (self.work / "lake-manifest.json").write_text('{"packages": []}')
        (self.work / "lean-toolchain").write_text("leanprover/lean4:v4.33.1")
        (self.work / "SquareIce/Leaf.lean").write_text("def leaf := 1")
        (self.work / "SquareIce/Middle.lean").write_text(
            "import SquareIce.Leaf" + chr(10) + "def middle := leaf")
        (self.work / "SquareIce.lean").write_text(
            "import SquareIce.Middle" + chr(10) + "def root := middle")

    def tearDown(self):
        self.temp.cleanup()

    def run_build(self, args=("--incremental",)):
        calls = []
        def fake_run(command, **kwargs):
            out, src = Path(command[2]), Path(command[3])
            calls.append(src.relative_to(self.work).as_posix())
            out.write_text("compiled " + src.name)
            return subprocess.CompletedProcess(command, 0)
        old_argv = sys.argv[:]
        try:
            sys.argv = [str(self.work / "scripts/build_square_ice.py"), *args]
            with mock.patch.object(sys, "path", [str(ROOT / "scripts"), *sys.path]), \
                 mock.patch("subprocess.run", side_effect=fake_run):
                script = self.work / "scripts/build_square_ice.py"
                exec(compile(script.read_text(), str(script), "exec"),
                     {"__name__": "__main__", "__file__": str(script)})
        finally:
            sys.argv = old_argv
        return calls

    def test_dependency_change_rebuilds_dependents_not_siblings(self):
        (self.work / "SquareIce/Sibling.lean").write_text("def sibling := 1")
        self.assertEqual(len(self.run_build()), 4)
        self.assertEqual(self.run_build(), [])
        # Change an imported source without touching either dependent's bytes
        # or advancing dependent timestamps. A timestamp-only cache fails here.
        (self.work / "SquareIce/Leaf.lean").write_text("def leaf := 2")
        self.assertEqual(self.run_build(), [
            "SquareIce/Leaf.lean", "SquareIce/Middle.lean", "SquareIce.lean"])
        self.assertEqual(self.run_build(), [])

    def test_manifest_loss_forces_rebuild(self):
        (self.work / "SquareIce/Sibling.lean").write_text("def sibling := 1")
        self.assertEqual(len(self.run_build()), 4)
        manifest = self.work / ".lake/build/lib/lean/square-ice-build-state.json"
        manifest.write_text("invalid json")
        self.assertEqual(len(self.run_build()), 4)

    def test_toolchain_change_rebuilds_entire_root(self):
        (self.work / "SquareIce/Sibling.lean").write_text("def sibling := 1")
        self.assertEqual(len(self.run_build()), 4)
        (self.work / "lean-toolchain").write_text("deliberately different format")
        self.assertEqual(len(self.run_build()), 4)

    def test_full_mode_does_not_use_hash_cache(self):
        (self.work / "SquareIce/Sibling.lean").write_text("def sibling := 1")
        self.assertEqual(len(self.run_build()), 4)
        self.assertEqual(len(self.run_build(args=())), 4)


if __name__ == "__main__":
    unittest.main()
