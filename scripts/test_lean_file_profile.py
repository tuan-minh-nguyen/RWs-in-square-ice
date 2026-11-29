#!/usr/bin/env python3
"""Offline tests; these never start Lean, Lake, or a project build."""
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import lean_file_profile as runner
import static_profile_candidates as candidates
import summarize_firefox_profile as summary

SCRATCH = Path(__file__).resolve().parent / ".scratch"
GNU_TIME = """\tUser time (seconds): 1.25
\tSystem time (seconds): 0.33
\tPercent of CPU this job got: 99%
\tElapsed (wall clock) time (h:mm:ss or m:ss): 1:02.50
\tMaximum resident set size (kbytes): 123456
\tExit status: 0
"""


def profile_fixture() -> dict:
    return {
        "threads": [{
            "name": "synthetic",
            "stringArray": ["runFrontend", "Elab.definition.header", "Elab.step: tactic.simp", "Meta.simp"],
            "funcTable": {"name": [0, 1, 2, 3], "length": 4},
            "frameTable": {"func": [0, 1, 2, 3], "length": 4},
            "stackTable": {"frame": [0, 1, 2, 3], "prefix": [None, 0, 1, 2], "length": 4},
            "samples": {
                "stack": [0, 1, 3, 2],
                "time": [0.0, 0.5, 1.5, 4.0],
                "weight": [0.5, 1.0, 2.25, 0.25],
                # Deliberately bogus CPU values: the summarizer must ignore them.
                "threadCPUDelta": [9999, 9999, 9999, 9999],
                "weightType": "tracing-ms", "length": 4,
            },
        }]
    }


class SummaryTests(unittest.TestCase):
    def rows(self):
        return {row["name"]: row for row in summary.summarize(profile_fixture())["functions"]}

    def test_self_and_inclusive_nested_time(self):
        result = summary.summarize(profile_fixture())
        rows = {row["name"]: row for row in result["functions"]}
        self.assertEqual(result["sum_self_ms"], 4.0)
        self.assertEqual(result["observed_span_ms"], 4.0)
        self.assertEqual(rows["runFrontend"], {"name": "runFrontend", "self_ms": 0.5, "inclusive_ms": 4.0})
        self.assertEqual(rows["Elab.definition.header"]["inclusive_ms"], 3.5)
        self.assertEqual(rows["Elab.step: tactic.simp"], {"name": "Elab.step: tactic.simp", "self_ms": 0.25, "inclusive_ms": 2.5})
        self.assertEqual(rows["Meta.simp"], {"name": "Meta.simp", "self_ms": 2.25, "inclusive_ms": 2.25})

    def test_recursive_name_is_counted_once_per_inclusive_sample(self):
        profile = profile_fixture()
        # The leaf and an ancestor now have the same function name.
        profile["threads"][0]["stringArray"][1] = "Meta.simp"
        rows = {row["name"]: row for row in summary.summarize(profile_fixture())["functions"]}
        # Guard against accidentally testing the modified fixture below twice.
        self.assertEqual(rows["Meta.simp"]["inclusive_ms"], 2.25)
        result = summary.summarize(profile)
        rows = {row["name"]: row for row in result["functions"]}
        # 1.0 ms ancestor self + 0.25 ms child self + 2.25 ms leaf self;
        # the leaf's inclusive ancestor occurrence adds no second 2.25 ms.
        self.assertEqual(rows["Meta.simp"]["inclusive_ms"], 3.5)
        self.assertEqual(rows["Meta.simp"]["self_ms"], 3.25)

    def test_negative_weight_rejected(self):
        profile = profile_fixture()
        profile["threads"][0]["samples"]["weight"][1] = -1
        with self.assertRaisesRegex(ValueError, "invalid sample weight"):
            summary.summarize(profile)

    def test_parallel_length_mismatch_rejected(self):
        profile = profile_fixture()
        profile["threads"][0]["samples"]["weight"].pop()
        with self.assertRaisesRegex(ValueError, "parallel-array length mismatch"):
            summary.summarize(profile)

    def test_prefix_cycle_rejected(self):
        profile = profile_fixture()
        profile["threads"][0]["stackTable"]["prefix"][0] = 0
        with self.assertRaisesRegex(ValueError, "cycle"):
            summary.summarize(profile)

    def test_gnu_time_units_and_clock_conversion(self):
        result = summary.parse_gnu_time(GNU_TIME)
        self.assertEqual(result["user_seconds"], 1.25)
        self.assertEqual(result["system_seconds"], 0.33)
        self.assertEqual(result["maximum_rss_kib"], 123456)
        self.assertEqual(result["elapsed_seconds"], 62.5)
        self.assertEqual(result["exit_status"], 0)


class RunnerTests(unittest.TestCase):
    def setUp(self):
        SCRATCH.mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(dir=SCRATCH)
        self.root = Path(self.temporary.name) / "repo"
        self.root.mkdir()
        for config in runner.CONFIG_FILES:
            (self.root / config).write_text(config + "\n")
        self.source = self.root / "SquareIce/TorusLimit/SourceJordanArm.lean"
        self.source.parent.mkdir(parents=True)
        self.source.write_text("import Mathlib\nexample : True := by trivial\n")
        self.work_value = Path(".ultramath/test/m3/run")
        self.arguments = [
            "--root", str(self.root), "--target", "SquareIce/TorusLimit/SourceJordanArm.lean",
            "--work-dir", str(self.work_value), "--dry-run",
        ]

    def tearDown(self):
        self.temporary.cleanup()

    def args(self, *extra):
        values = self.arguments + list(extra)
        if "--execute" in extra:
            values.remove("--dry-run")
        return runner.parser().parse_args(values)

    def test_dry_run_starts_nothing_and_creates_nothing(self):
        with patch("subprocess.run") as run, redirect_stdout(io.StringIO()) as output:
            status = runner.main(self.arguments)
        self.assertEqual(status, 0)
        run.assert_not_called()
        plan = json.loads(output.getvalue())
        self.assertEqual(plan["trace_format"], "json")
        self.assertFalse((self.root / self.work_value).exists())
        self.assertIn("--profile", plan["command"])
        self.assertNotIn(str(self.root / ".lake/build"), plan["olean"])

    def test_plain_baseline_omits_both_profilers(self):
        plan = runner.make_plan(self.args("--plain"))
        self.assertNotIn("--profile", plan["command"])
        self.assertFalse(any("trace.profiler" in token for token in plan["command"]))
        self.assertEqual(plan["trace_format"], "none")

    def test_private_output_and_symlink_escape_guards(self):
        with self.assertRaisesRegex(ValueError, "work-dir"):
            runner.private_work_dir(self.root, Path(".lake/build/private-profile"))
        outside = Path(self.temporary.name) / "Outside.lean"
        outside.write_text("example : True := by trivial\n")
        link = self.root / "SquareIce/Outside.lean"
        link.symlink_to(outside)
        with self.assertRaisesRegex(ValueError, "symlink escape"):
            runner.resolve_target(self.root, link)

    def test_success_writes_private_artifacts_and_summary(self):
        args = self.args("--execute")
        plan = runner.make_plan(args)

        def fake_run(command, **kwargs):
            self.assertEqual(command, plan["command"])
            Path(plan["olean"]).write_bytes(b"olean")
            Path(plan["resources"]).write_text(GNU_TIME)
            Path(plan["trace"]).write_text(json.dumps(profile_fixture()))
            return runner.subprocess.CompletedProcess(command, 0)

        with patch.object(runner, "git_metadata", return_value={"head": "test"}), \
                patch.object(runner.subprocess, "run", side_effect=fake_run), \
                redirect_stdout(io.StringIO()):
            status = runner.execute(plan)
        self.assertEqual(status, 0)
        manifest = json.loads((Path(plan["work_dir"]) / "manifest.json").read_text())
        self.assertEqual(manifest["resources"]["maximum_rss_kib"], 123456)
        result = json.loads((Path(plan["work_dir"]) / "summary.json").read_text())
        self.assertEqual(result["sum_self_ms"], 4.0)

    def test_failure_preserves_logs_but_removes_partial_olean(self):
        args = self.args("--execute")
        plan = runner.make_plan(args)

        def fake_run(command, **kwargs):
            Path(plan["olean"]).write_bytes(b"partial")
            Path(plan["resources"]).write_text(GNU_TIME.replace("Exit status: 0", "Exit status: 7"))
            return runner.subprocess.CompletedProcess(command, 7)

        with patch.object(runner, "git_metadata", return_value={}), \
                patch.object(runner.subprocess, "run", side_effect=fake_run), \
                redirect_stdout(io.StringIO()):
            status = runner.execute(plan)
        self.assertEqual(status, 7)
        self.assertFalse(Path(plan["olean"]).exists())
        self.assertTrue(Path(plan["resources"]).is_file())
        manifest = json.loads((Path(plan["work_dir"]) / "manifest.json").read_text())
        self.assertTrue(manifest["partial_olean_removed"])

    def test_source_mutation_invalidates_successful_profile(self):
        args = self.args("--execute")
        plan = runner.make_plan(args)

        def fake_run(command, **kwargs):
            Path(plan["olean"]).write_bytes(b"olean")
            Path(plan["resources"]).write_text(GNU_TIME)
            Path(plan["trace"]).write_text(json.dumps(profile_fixture()))
            self.source.write_text("-- changed during the simulated run\n")
            return runner.subprocess.CompletedProcess(command, 0)

        with patch.object(runner, "git_metadata", return_value={}), \
                patch.object(runner.subprocess, "run", side_effect=fake_run), \
                redirect_stdout(io.StringIO()):
            status = runner.execute(plan)
        self.assertEqual(status, 3)
        manifest = json.loads((Path(plan["work_dir"]) / "manifest.json").read_text())
        self.assertIn("source changed", manifest["profile_error"])

    def test_success_without_trace_is_not_a_valid_profile(self):
        args = self.args("--execute")
        plan = runner.make_plan(args)

        def fake_run(command, **kwargs):
            Path(plan["olean"]).write_bytes(b"olean")
            Path(plan["resources"]).write_text(GNU_TIME)
            return runner.subprocess.CompletedProcess(command, 0)

        with patch.object(runner, "git_metadata", return_value={}), \
                patch.object(runner.subprocess, "run", side_effect=fake_run), \
                redirect_stdout(io.StringIO()):
            status = runner.execute(plan)
        self.assertEqual(status, 3)
        manifest = json.loads((Path(plan["work_dir"]) / "manifest.json").read_text())
        self.assertIn("was not created", manifest["profile_error"])

    def test_execute_refuses_existing_directory(self):
        plan = runner.make_plan(self.args("--execute"))
        Path(plan["work_dir"]).mkdir(parents=True)
        with self.assertRaisesRegex(ValueError, "refusing to reuse"):
            runner.execute(plan)

    def test_static_candidates_ignore_comments_and_strings(self):
        self.source.write_text(
            '-- set_option maxHeartbeats 4000000\n'
            '/- set_option maxHeartbeats 4000000 -/\n'
            'def s := "set_option maxHeartbeats 4000000"\n'
            'set_option maxHeartbeats 800000\n'
            'set_option trace.profiler true\n')
        row = candidates.source_row(self.root, self.source)
        self.assertEqual(row["max_heartbeats"], 800000)
        self.assertEqual(row["heartbeat_annotation_count"], 1)
        self.assertEqual(row["trace_option_lines"], 1)

    def test_static_census_deduplicates_cumulative_log(self):
        log = self.root / "build.log"
        log.write_text("lean SquareIce/TorusLimit/SourceJordanArm.lean\n"
                       "lean SquareIce/TorusLimit/SourceJordanArm.lean\n"
                       "cached SquareIce/TorusLimit/SourceJordanArm.lean\n")
        result = candidates.analyze(self.root, log)
        self.assertEqual(result["log_summary"]["lean_lines"], 2)
        self.assertEqual(result["log_summary"]["unique_sources_on_lean_lines"], 1)
        self.assertEqual(result["source_summary"]["project_sources"], 1)
        self.assertEqual(len(result["reached_heartbeat_candidates"]), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
