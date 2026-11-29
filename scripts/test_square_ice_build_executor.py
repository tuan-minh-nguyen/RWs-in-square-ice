from __future__ import annotations

import json
import os
from pathlib import Path
import random
import tempfile
import threading
import time
import unittest

from square_ice_build_executor import BuildError, BuildLock, Executor, Job, JsonState, RunnerError


class ExecutorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.scratch = Path(__file__).parent / ".test-tmp"
        cls.scratch.mkdir(exist_ok=True)

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(dir=self.scratch)
        self.root = Path(self.temp.name)

    def tearDown(self):
        self.temp.cleanup()

    def jobs(self, edges, *, memory=50):
        """edges maps each node to its dependencies."""
        root = self.root / "out"
        return {
            name: Job(name, root / f"{name}.olean", tuple(deps), memory)
            for name, deps in edges.items()
        }

    def test_ready_ownership_no_duplicates_and_two_worker_cap(self):
        edges = {"c": ("a", "b"), "a": (), "b": (), "d": ("c",)}
        jobs = self.jobs(edges)
        lock = threading.Lock()
        active = 0
        maximum = 0
        calls = []
        starts = []
        coordinator = threading.get_ident()
        state_threads = []

        def runner(job, temporary):
            nonlocal active, maximum
            for dep in job.deps:
                # Publication, not merely worker return, releases a dependent.
                self.assertEqual(jobs[dep].output.read_text(), f"{dep}\n")
            with lock:
                calls.append(job.name)
                active += 1
                maximum = max(maximum, active)
                if len(calls) <= 2:
                    starts.append(threading.get_ident())
            time.sleep(0.04)
            temporary.write_text(f"{job.name}\n")
            with lock:
                active -= 1
            return f"log:{job.name}\n"

        result = Executor(jobs, runner, workers=2, memory_budget_mib=100,
                          state_sink=lambda _name: state_threads.append(threading.get_ident())).run()
        self.assertEqual(sorted(calls), sorted(jobs), "each node ran exactly once")
        self.assertLessEqual(maximum, 2)
        self.assertEqual(maximum, 2)
        self.assertEqual(result.committed[-1], "d")
        self.assertTrue(all(thread == coordinator for thread in state_threads))
        self.assertEqual(result.ordered_logs(), tuple(
            (name, f"log:{name}\n") for name in result.plan_order
        ))
        for name, job in jobs.items():
            self.assertEqual(job.output.read_text(), f"{name}\n")
        self.assertEqual(list((self.root / "out").glob(".*.tmp.olean")), [])

    def test_deterministic_artifacts_state_and_log_rendering(self):
        edges = {"e": ("c", "d"), "c": ("a",), "d": ("b",), "a": (), "b": ()}
        fingerprints = []
        for run in range(2):
            with tempfile.TemporaryDirectory(dir=self.scratch) as directory:
                old_root = self.root
                self.root = Path(directory)
                try:
                    jobs = self.jobs(edges)
                    state = JsonState(self.root / "state.json", {"modules": {}})

                    def runner(job, temporary):
                        delay = (0.03 if run == 0 else 0.001) * (ord(job.name) - ord("a") + 1)
                        time.sleep(delay)
                        temporary.write_text(f"artifact:{job.name}\n")
                        return f"output:{job.name}\n"

                    def record(name):
                        state.set_value("modules", name, f"hash:{name}")

                    result = Executor(jobs, runner, workers=2,
                                      memory_budget_mib=100, state_sink=record).run()
                    artifacts = {name: job.output.read_bytes() for name, job in jobs.items()}
                    fingerprints.append((artifacts, state.path.read_bytes(), result.ordered_logs()))
                finally:
                    self.root = old_root
        self.assertEqual(fingerprints[0], fingerprints[1])

    def test_cached_dependency_is_satisfied_without_running(self):
        jobs = self.jobs({"a": (), "b": ("a",)}, memory=50)
        jobs["a"].output.parent.mkdir(parents=True)
        jobs["a"].output.write_text("cached\n")
        calls = []

        def runner(job, temporary):
            calls.append(job.name)
            self.assertEqual(jobs["a"].output.read_text(), "cached\n")
            temporary.write_text("fresh\n")
            return "b-log\n"

        result = Executor(jobs, runner, satisfied={"a"}, memory_budget_mib=100).run()
        self.assertEqual(calls, ["b"])
        self.assertEqual(result.satisfied, frozenset({"a"}))
        self.assertEqual(jobs["a"].output.read_text(), "cached\n")
        self.assertEqual(jobs["b"].output.read_text(), "fresh\n")

    def test_fail_fast_drains_running_and_never_starts_queued_work(self):
        jobs = self.jobs({"a": (), "b": (), "c": ("a",), "d": ()})
        jobs["a"].output.parent.mkdir(parents=True)
        jobs["a"].output.write_text("stale\n")
        calls = []

        def runner(job, temporary):
            calls.append(job.name)
            if job.name == "a":
                time.sleep(0.01)
                raise RuntimeError("intentional-a")
            time.sleep(0.05)
            temporary.write_text("b-new\n")
            return "b finished\n"

        with self.assertRaises(BuildError) as caught:
            Executor(jobs, runner, workers=2, memory_budget_mib=100).run()
        summary = caught.exception.summary
        self.assertEqual(summary.started, ("a", "b"))
        self.assertEqual(summary.committed, ("b",))
        self.assertEqual(summary.skipped, ("c", "d"))
        self.assertIn("intentional-a", summary.failed["a"])
        self.assertFalse(jobs["a"].output.exists(), "stale failed output was invalidated")
        self.assertEqual(jobs["b"].output.read_text(), "b-new\n")
        self.assertFalse(jobs["c"].output.exists())
        self.assertFalse(jobs["d"].output.exists())
        self.assertEqual(list(jobs["a"].output.parent.glob(".*.tmp.olean")), [])

    def test_multiple_failures_report_primary_in_plan_order(self):
        jobs = self.jobs({"a": (), "b": ()})

        def runner(job, temporary):
            time.sleep(0.04 if job.name == "a" else 0.005)
            raise RuntimeError(f"bad-{job.name}")

        with self.assertRaises(BuildError) as caught:
            Executor(jobs, runner, workers=2, memory_budget_mib=100).run()
        message = str(caught.exception)
        self.assertLess(message.index("bad-a"), message.index("bad-b"))
        self.assertEqual(set(caught.exception.failed), {"a", "b"})

    def test_external_cancellation_commits_drain_but_skips_pending(self):
        jobs = self.jobs({"a": (), "b": ()}, memory=100)
        cancel = threading.Event()
        calls = []

        def runner(job, temporary):
            calls.append(job.name)
            temporary.write_text(f"{job.name}\n")
            cancel.set()
            return "done\n"

        with self.assertRaises(BuildError) as caught:
            Executor(jobs, runner, workers=2, memory_budget_mib=100,
                     cancel_event=cancel).run()
        summary = caught.exception.summary
        self.assertTrue(summary.cancelled)
        self.assertEqual(calls, ["a"])
        self.assertEqual(summary.committed, ("a",))
        self.assertEqual(summary.skipped, ("b",))
        self.assertEqual(jobs["a"].output.read_text(), "a\n")

    def test_state_commit_failure_does_not_release_dependents(self):
        jobs = self.jobs({"a": (), "b": ("a",), "c": ()})
        calls = []

        def runner(job, temporary):
            calls.append(job.name)
            temporary.write_text(f"{job.name}\n")
            return ""

        def broken_state(_name):
            raise OSError("state disk full")

        with self.assertRaises(BuildError) as caught:
            Executor(jobs, runner, workers=1, memory_budget_mib=100,
                     state_sink=broken_state).run()
        self.assertEqual(calls, ["a"])
        self.assertIn("state disk full", caught.exception.failed["a"])
        self.assertFalse(jobs["a"].output.exists())
        self.assertEqual(caught.exception.skipped, ("b", "c"))

    def test_empty_or_missing_output_is_failure(self):
        for write_empty in (False, True):
            with self.subTest(write_empty=write_empty):
                jobs = self.jobs({"a": ()})

                def runner(_job, temporary):
                    if write_empty:
                        temporary.write_bytes(b"")
                    return "claimed success\n"

                with self.assertRaises(BuildError) as caught:
                    Executor(jobs, runner, memory_budget_mib=100).run()
                self.assertIn("no nonempty output", caught.exception.failed["a"])

    def test_final_output_is_absent_until_atomic_complete_publish(self):
        jobs = self.jobs({"a": ()})
        entered = threading.Event()
        release = threading.Event()
        errors = []

        def runner(_job, temporary):
            temporary.write_text("partial")
            entered.set()
            self.assertTrue(release.wait(2))
            temporary.write_text("complete")
            return ""

        def run():
            try:
                Executor(jobs, runner, memory_budget_mib=100).run()
            except BaseException as error:  # surfaced by this test thread
                errors.append(error)

        thread = threading.Thread(target=run)
        thread.start()
        self.assertTrue(entered.wait(2))
        self.assertFalse(jobs["a"].output.exists())
        release.set()
        thread.join(2)
        self.assertFalse(thread.is_alive())
        self.assertEqual(errors, [])
        self.assertEqual(jobs["a"].output.read_text(), "complete")

    def test_memory_reservations_serialize_expensive_jobs(self):
        for memories, expected_maximum in ((60, 1), (50, 2)):
            with self.subTest(memory=memories):
                root = self.root / str(memories)
                jobs = {name: Job(name, root / f"{name}.olean", (), memories)
                        for name in ("a", "b")}
                lock = threading.Lock()
                active = 0
                maximum = 0

                def runner(_job, temporary):
                    nonlocal active, maximum
                    with lock:
                        active += 1
                        maximum = max(maximum, active)
                    time.sleep(0.04)
                    temporary.write_text("ok")
                    with lock:
                        active -= 1
                    return ""

                Executor(jobs, runner, workers=2, memory_budget_mib=100).run()
                self.assertEqual(maximum, expected_maximum)

    def test_unknown_memory_runs_exclusively(self):
        jobs = self.jobs({"a": (), "b": ()}, memory=None)
        active = 0
        maximum = 0
        lock = threading.Lock()

        def runner(_job, temporary):
            nonlocal active, maximum
            with lock:
                active += 1
                maximum = max(maximum, active)
            time.sleep(0.03)
            temporary.write_text("ok")
            with lock:
                active -= 1
            return ""

        Executor(jobs, runner, workers=2, memory_budget_mib=100).run()
        self.assertEqual(maximum, 1)

    def test_duplicate_output_cycle_unknown_and_bad_memory_rejected_preflight(self):
        jobs = self.jobs({"a": (), "b": ()})
        jobs["b"] = Job("b", jobs["a"].output)
        calls = []
        with self.assertRaisesRegex(ValueError, "owned by both"):
            Executor(jobs, lambda *_args: calls.append(1), memory_budget_mib=100)
        self.assertEqual(calls, [])
        cases = [
            {"a": Job("a", self.root / "a", ("missing",))},
            {"a": Job("a", self.root / "a", ("a",))},
            {"a": Job("a", self.root / "a", (), 101)},
            {"a": Job("a", self.root / "a", ("b",)),
             "b": Job("b", self.root / "b", ("a",))},
        ]
        for case in cases:
            with self.subTest(case=case):
                with self.assertRaises(ValueError):
                    Executor(case, lambda *_args: calls.append(1), memory_budget_mib=100)

    def test_coordinator_base_exception_drains_and_cleans_private_outputs(self):
        jobs = self.jobs({"a": (), "b": ()})
        b_finished = threading.Event()

        def runner(job, temporary):
            if job.name == "a":
                raise KeyboardInterrupt()
            time.sleep(0.02)
            temporary.write_text("uncommitted-b")
            b_finished.set()
            return ""

        with self.assertRaises(KeyboardInterrupt):
            Executor(jobs, runner, workers=2, memory_budget_mib=100).run()
        self.assertTrue(b_finished.is_set(), "running worker was drained, not orphaned")
        self.assertFalse(jobs["a"].output.exists())
        self.assertFalse(jobs["b"].output.exists())
        self.assertEqual(list(jobs["a"].output.parent.glob(".*.tmp.olean")), [])

    def test_failed_runner_retains_captured_log(self):
        jobs = self.jobs({"a": ()})

        def runner(_job, _temporary):
            raise RunnerError("exit 1", "specific compiler diagnostic\n")

        with self.assertRaises(BuildError) as caught:
            Executor(jobs, runner, memory_budget_mib=100).run()
        self.assertEqual(caught.exception.summary.logs["a"],
                         "specific compiler diagnostic\n")

    def test_build_lock_excludes_independent_handles(self):
        path = self.root / "locks" / "build.lock"
        with BuildLock(path):
            with self.assertRaisesRegex(RuntimeError, "another builder"):
                with BuildLock(path):
                    self.fail("nested independent lock unexpectedly succeeded")
        with BuildLock(path):
            pass

    def test_randomized_dags_and_failures(self):
        for seed in range(32):
            with self.subTest(seed=seed), tempfile.TemporaryDirectory(dir=self.scratch) as directory:
                rng = random.Random(seed)
                root = Path(directory)
                names = [f"n{index:02d}" for index in range(18)]
                edges = {
                    name: tuple(rng.sample(names[:index], rng.randrange(min(index, 3) + 1)))
                    for index, name in enumerate(names)
                }
                jobs = {
                    name: Job(name, root / f"{name}.olean", edges[name], 50)
                    for name in names
                }
                bad = names[rng.randrange(len(names))]
                calls = []

                def runner(job, temporary):
                    calls.append(job.name)
                    for dep in job.deps:
                        self.assertTrue(jobs[dep].output.is_file(), (seed, job.name, dep))
                        self.assertEqual(jobs[dep].output.read_text(), f"{dep}\n")
                    time.sleep(rng.random() * 0.002)
                    if job.name == bad:
                        raise RuntimeError("injected failure")
                    temporary.write_text(f"{job.name}\n")
                    return f"{job.name}\n"

                with self.assertRaises(BuildError) as caught:
                    Executor(jobs, runner, workers=2, memory_budget_mib=100).run()
                summary = caught.exception.summary
                self.assertEqual(len(calls), len(set(calls)))
                self.assertEqual(set(summary.failed), {bad})
                self.assertEqual(set(calls), set(summary.started))
                self.assertFalse(set(summary.committed) & set(summary.failed))
                self.assertEqual(set(summary.committed) | set(summary.failed) | set(summary.skipped),
                                 set(jobs))
                self.assertTrue(set(summary.committed).isdisjoint(summary.skipped))
                self.assertTrue(set(summary.failed).isdisjoint(summary.skipped))
                self.assertEqual(set(calls) - set(summary.failed), set(summary.committed))
                self.assertEqual(set(jobs) - set(calls), set(summary.skipped))
                position = {name: index for index, name in enumerate(summary.plan_order)}
                for name in names:
                    for dep in edges[name]:
                        self.assertLess(position[dep], position[name])
                    if name in summary.committed:
                        self.assertEqual(jobs[name].output.read_text(), f"{name}\n")
                self.assertEqual(list(root.glob(".*.tmp.olean")), [])

    def test_json_state_atomic_and_stable(self):
        path = self.root / "nested" / "state.json"
        state = JsonState(path, {"z": 1, "a": 2})
        state.save()
        first = path.read_bytes()
        self.assertEqual(first, b'{"a": 2, "z": 1}\n')
        state.payload = {"z": 1, "a": 2}
        state.save()
        self.assertEqual(path.read_bytes(), first)
        self.assertEqual(json.loads(first), {"a": 2, "z": 1})
        self.assertEqual(list(path.parent.glob(".*.tmp")), [])

    def test_json_state_failed_nested_update_rolls_back(self):
        path = self.root / "state.json"
        state = JsonState(path, {"format": 1})
        state.save()
        before_disk = path.read_bytes()
        before_memory = dict(state.payload)
        with self.assertRaises(TypeError):
            state.set_value("modules", "bad", object())
        self.assertEqual(state.payload, before_memory)
        self.assertEqual(path.read_bytes(), before_disk)
        self.assertEqual(list(path.parent.glob(".*.tmp")), [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
