#!/usr/bin/env python3
import json
from pathlib import Path
import tempfile
import unittest

from square_ice_build_executor import BuildError, Executor, Job
from square_ice_module_artifacts import (
    artifact_paths, complete_artifacts, generate_module_setup, is_module_source,
)

ROOT = Path(__file__).resolve().parent.parent


class ModuleArtifactTests(unittest.TestCase):
    def test_module_header_detection(self):
        self.assertTrue(is_module_source("module\npublic import Mathlib\n"))
        self.assertTrue(is_module_source("/- copyright -/\n\nmodule\nimport Foo\n"))
        self.assertTrue(is_module_source("/- nested /- comment -/ -/\nmodule\n"))
        self.assertFalse(is_module_source("import Mathlib\n-- module\n"))
        self.assertFalse(is_module_source("public import Mathlib\n"))

    def test_setup_and_artifact_set(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".scratch") as directory:
            root = Path(directory)
            path = generate_module_setup("Carleson.ToMathlib.Data.ENNReal", True, root)
            setup = json.loads(path.read_text())
            self.assertEqual(setup["name"], "Carleson.ToMathlib.Data.ENNReal")
            self.assertIs(setup["isModule"], True)
            for field, expected in [("importArts", {}), ("dynlibs", []),
                                    ("plugins", []), ("options", {})]:
                self.assertEqual(setup[field], expected)
            self.assertIsNone(generate_module_setup("SquareIce.Height", False, root / "other"))
            output = root / "out.olean"
            expected = (root / "out.olean", root / "out.olean.server",
                        root / "out.olean.private", root / "out.ir", root / "out.ir.sig")
            self.assertEqual(artifact_paths(output, True), expected)
            self.assertFalse(complete_artifacts(output, True))
            for artifact in expected:
                artifact.write_text("artifact")
            self.assertTrue(complete_artifacts(output, True))
            expected[2].unlink()
            self.assertFalse(complete_artifacts(output, True))

    def test_executor_companion_commit_and_cache(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".scratch") as directory:
            root = Path(directory)
            output = root / "out.olean"

            def companion(job, temporary):
                return ((temporary.with_suffix(".extra"), output.with_suffix(".extra")),)

            def runner(_job, temporary):
                temporary.write_text("main")
                temporary.with_suffix(".extra").write_text("metadata")
                return ""

            engine = Executor({"a": Job("a", output)}, runner, memory_budget_mib=128,
                              workers=1, artifacts=companion)
            self.assertEqual(engine.run().committed, ("a",))
            self.assertEqual(output.read_text(), "main")
            self.assertEqual(output.with_suffix(".extra").read_text(), "metadata")
            self.assertEqual(list(root.glob(".*.tmp.*")), [])
            self.assertTrue(complete_artifacts(output, False))

    def test_missing_companion_fails_without_partial_output(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".scratch") as directory:
            root = Path(directory)
            output = root / "out.olean"
            output.write_text("stale main")
            output.with_suffix(".extra").write_text("stale metadata")

            def companion(job, temporary):
                return ((temporary.with_suffix(".extra"), output.with_suffix(".extra")),)

            def runner(_job, temporary):
                temporary.write_text("new main without companion")
                return ""

            engine = Executor({"a": Job("a", output)}, runner, memory_budget_mib=128,
                              workers=1, artifacts=companion)
            with self.assertRaises(BuildError) as caught:
                engine.run()
            self.assertIn("nonempty companion", str(caught.exception))
            self.assertFalse(output.exists())
            self.assertFalse(output.with_suffix(".extra").exists())
            self.assertEqual(list(root.glob(".*.tmp.*")), [])

    def test_no_shared_output_ownership(self):
        with tempfile.TemporaryDirectory(dir=ROOT / ".scratch") as directory:
            root = Path(directory)
            out = root / "out.olean"
            jobs = {
                "a": Job("a", root / "a.olean"),
                "b": Job("b", root / "b.olean"),
            }
            def artifact_pairs(job, temporary):
                return ((temporary.with_suffix(".server"), out),)
            with self.assertRaisesRegex(ValueError, "owned by"):
                Executor(jobs, lambda _job, _temporary: "", memory_budget_mib=128,
                         artifacts=artifact_pairs)


if __name__ == "__main__":
    unittest.main()
