"""Schedule independent Lean jobs, publish their outputs and record build state."""
from __future__ import annotations

from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from dataclasses import dataclass
import fcntl
import json
import os
from pathlib import Path
import threading
import traceback
import uuid
from typing import Callable, Iterable, Mapping


@dataclass(frozen=True)
class Job:
    name: str
    output: Path
    deps: tuple[str, ...] = ()
    # None means unknown: reserve the whole budget and therefore run alone.
    memory_mib: int | None = None


@dataclass(frozen=True)
class Attempt:
    log: str
    error: str | None


@dataclass
class RunSummary:
    plan_order: tuple[str, ...]
    started: tuple[str, ...]
    committed: tuple[str, ...]
    satisfied: frozenset[str]
    failed: dict[str, str]
    skipped: tuple[str, ...]
    logs: dict[str, str]
    cancelled: bool

    def ordered_logs(self) -> tuple[tuple[str, str], ...]:
        """Completion-independent rendering of recorded job logs."""
        return tuple((name, self.logs[name]) for name in self.plan_order
                     if name in self.logs)


class RunnerError(RuntimeError):
    """A failed runner, optionally retaining captured process output."""

    def __init__(self, message: str, log: str = ""):
        super().__init__(message)
        self.log = log


class BuildError(RuntimeError):
    def __init__(self, summary: RunSummary):
        self.summary = summary
        self.failed = summary.failed
        self.skipped = summary.skipped
        self.cancelled = summary.cancelled
        reasons = []
        for name in summary.plan_order:
            if name in summary.failed:
                lines = [line.strip() for line in summary.failed[name].splitlines()
                         if line.strip()]
                reasons.append(f"{name}: {lines[-1] if lines else 'unknown error'}")
        if summary.cancelled:
            reasons.append("cancellation requested")
        if summary.skipped:
            reasons.append(f"not admitted: {', '.join(summary.skipped)}")
        super().__init__("; ".join(reasons) or "build failed")


Runner = Callable[[Job, Path], str]
StateSink = Callable[[str], None]
ArtifactPairs = Callable[[Job, Path], tuple[tuple[Path, Path], ...]]


class Executor:
    """Execute a finite DAG, with fail-fast admission and cooperative drain.

    A failure or cancellation prevents every new launch.  Already-running jobs
    are not killed: successful ones may still be committed because their own
    dependencies had committed before launch.  Python callables cannot be
    safely interrupted; real process cancellation needs owned Popen handles.
    """

    def __init__(
        self,
        jobs: Mapping[str, Job],
        runner: Runner,
        *,
        memory_budget_mib: int,
        workers: int = 2,
        satisfied: Iterable[str] = (),
        state_sink: StateSink | None = None,
        cancel_event: threading.Event | None = None,
        run_id: str | None = None,
        admission_key: Callable[[str], tuple] | None = None,
        artifacts: ArtifactPairs | None = None,
    ):
        if workers < 1:
            raise ValueError("workers must be positive")
        if memory_budget_mib < 1:
            raise ValueError("memory budget must be positive")
        self.jobs = dict(jobs)
        if set(self.jobs) != {job.name for job in self.jobs.values()}:
            raise ValueError("mapping key and Job.name must agree")
        self.runner = runner
        self.workers = workers
        self.memory_budget_mib = memory_budget_mib
        self.satisfied = frozenset(satisfied)
        if not self.satisfied <= set(self.jobs):
            raise ValueError("satisfied contains an unknown job")
        self.state_sink = state_sink or (lambda _name: None)
        self.cancel_event = cancel_event or threading.Event()
        self.run_id = run_id or uuid.uuid4().hex
        self.admission_key = admission_key or (lambda name: (name,))
        self.artifacts = artifacts or (lambda _job, _temporary: ())
        self.plan_order = self._validate()
        self.rank = {name: index for index, name in enumerate(self.plan_order)}
        self._temporary: dict[str, Path] = {}

    def _validate(self) -> tuple[str, ...]:
        owners: dict[Path, str] = {}
        for name, job in self.jobs.items():
            if not name:
                raise ValueError("empty job name")
            if len(set(job.deps)) != len(job.deps):
                raise ValueError(f"{name}: duplicate dependency")
            unknown = set(job.deps) - set(self.jobs)
            if unknown:
                raise ValueError(f"{name}: unknown dependencies {sorted(unknown)}")
            output = Path(os.path.abspath(job.output))
            if output in owners:
                raise ValueError(f"output owned by both {owners[output]} and {name}: {output}")
            identity = self._owner_identity(output)
            if identity in owners:
                raise ValueError(f"output owned by both {owners[identity]} and {name}: {output}")
            owners[identity] = name
            for _source, target in self.artifacts(job, output):
                target = self._owner_identity(target)
                if target in owners:
                    raise ValueError(f"artifact owned by both {owners[target]} and {name}: {target}")
                owners[target] = name
            if job.memory_mib is not None and not 0 < job.memory_mib <= self.memory_budget_mib:
                raise ValueError(f"{name}: memory reservation outside budget")

        state: dict[str, int] = {}
        ordered: list[str] = []
        stack: list[str] = []

        def visit(name: str) -> None:
            if state.get(name) == 2:
                return
            if state.get(name) == 1:
                cycle = stack[stack.index(name):] + [name]
                raise ValueError("dependency cycle: " + " -> ".join(cycle))
            state[name] = 1
            stack.append(name)
            for dep in sorted(self.jobs[name].deps):
                visit(dep)
            stack.pop()
            state[name] = 2
            ordered.append(name)

        for name in sorted(self.jobs):
            visit(name)
        return tuple(ordered)

    def _cost(self, job: Job) -> int:
        return self.memory_budget_mib if job.memory_mib is None else job.memory_mib

    def _temporary_path(self, name: str) -> Path:
        output = self.jobs[name].output.absolute()
        # Keep the final suffix (e.g. .olean) and the same filesystem.
        return output.with_name(
            f".{output.stem}.{self.run_id}-{self.rank[name]}.tmp{output.suffix}"
        )

    @staticmethod
    def _owner_identity(path: Path) -> Path:
        """Canonicalize a target's parent, not a replaceable final symlink."""
        path = Path(os.path.abspath(path))
        return path.parent.resolve() / path.name

    @staticmethod
    def _discard(path: Path) -> None:
        try:
            path.unlink(missing_ok=True)
        except OSError:
            # Cleanup errors must not hide the primary job error.  A production
            # adapter should retain the path in its diagnostic for manual audit.
            pass

    def _invoke(self, job: Job, temporary: Path) -> Attempt:
        try:
            log = self.runner(job, temporary)
            return Attempt(log, None)
        except Exception as error:
            return Attempt(getattr(error, "log", ""), traceback.format_exc())

    def run(self) -> RunSummary:
        pending = set(self.jobs) - self.satisfied
        committed: set[str] = set(self.satisfied)
        successful_fresh: list[str] = []
        started: list[str] = []
        failed: dict[str, str] = {}
        skipped: set[str] = set()
        logs: dict[str, str] = {}
        running: dict[Future[Attempt], str] = {}
        running_cost = 0
        stop_admission = False
        cancelled = False

        def summary() -> RunSummary:
            return RunSummary(
                self.plan_order, tuple(started), tuple(successful_fresh),
                self.satisfied, failed,
                tuple(name for name in self.plan_order if name in skipped),
                logs, cancelled,
            )

        try:
            with ThreadPoolExecutor(max_workers=self.workers) as pool:
                while pending or running:
                    if self.cancel_event.is_set():
                        cancelled = True
                        stop_admission = True
                    if failed:
                        stop_admission = True

                    # Nothing new is admitted after a failure/cancellation.
                    # Pending jobs are retained until drain so the final report
                    # accounts for every graph node.
                    if not stop_admission:
                        for name in sorted(pending, key=self.admission_key):
                            if self.cancel_event.is_set():
                                cancelled = True
                                stop_admission = True
                                break
                            job = self.jobs[name]
                            if not set(job.deps) <= committed:
                                continue
                            cost = self._cost(job)
                            if (len(running) >= self.workers or
                                    running_cost + cost > self.memory_budget_mib):
                                continue

                            temporary = self._temporary_path(name)
                            self._temporary[name] = temporary
                            output = job.output.absolute()
                            try:
                                output.parent.mkdir(parents=True, exist_ok=True)
                                temporary.parent.mkdir(parents=True, exist_ok=True)
                                # This node was deemed dirty.  Never leave its
                                # stale final artifact behind after a failure.
                                output.unlink(missing_ok=True)
                                for source, target in self.artifacts(job, temporary):
                                    target.unlink(missing_ok=True)
                                    self._discard(source)
                                self._discard(temporary)
                                future = pool.submit(self._invoke, job, temporary)
                            except Exception:
                                failed[name] = traceback.format_exc()
                                pending.remove(name)
                                stop_admission = True
                                break
                            pending.remove(name)
                            running[future] = name
                            running_cost += cost
                            started.append(name)
                            if (len(running) >= self.workers or
                                    running_cost >= self.memory_budget_mib):
                                break

                    if not running:
                        if stop_admission:
                            skipped.update(pending)
                            pending.clear()
                            break
                        if pending:
                            raise RuntimeError(
                                "scheduler stalled with ready/memory-valid jobs: " +
                                repr(sorted(pending))
                            )
                        break

                    done, _ = wait(
                        tuple(running), timeout=0.1, return_when=FIRST_COMPLETED
                    )
                    # A timeout is only a cancellation poll, not a job failure.
                    for future in sorted(done, key=lambda item: self.rank[running[item]]):
                        name = running.pop(future)
                        running_cost -= self._cost(self.jobs[name])
                        job = self.jobs[name]
                        temporary = self._temporary[name]
                        output = job.output.absolute()
                        try:
                            attempt = future.result()
                        except Exception:
                            attempt = Attempt("", traceback.format_exc())
                        logs[name] = attempt.log
                        error = attempt.error
                        if error is None:
                            try:
                                if (not temporary.is_file() or temporary.is_symlink()
                                        or temporary.stat().st_size == 0):
                                    raise RuntimeError("runner produced no nonempty output or a linked primary")
                                companions = self.artifacts(job, temporary)
                                for source, _target in companions:
                                    if (not source.is_file() or source.is_symlink()
                                            or source.stat().st_size == 0):
                                        raise RuntimeError(f"runner produced no nonempty companion or companion symlink: {source}")
                                # Publish every companion before the primary artifact.
                                # Dependents are released only after the whole set is present.
                                for source, target in companions:
                                    os.replace(source, target)
                                os.replace(temporary, output)
                                self.state_sink(name)
                            except Exception:
                                error = traceback.format_exc()
                        if error is None:
                            committed.add(name)
                            successful_fresh.append(name)
                        else:
                            # Also remove an output published just before a
                            # failed state commit.  Dependents were not released.
                            self._discard(temporary)
                            self._discard(output)
                            for _source, target in self.artifacts(job, temporary):
                                self._discard(target)
                            failed[name] = error
                            stop_admission = True
                    # If another running job is still active, loop only to drain;
                    # stop_admission prevents its dependents from being launched.

            result = summary()
            if failed or cancelled or skipped:
                raise BuildError(result)
            return result
        finally:
            # On coordinator interruption, ThreadPoolExecutor has drained before
            # this cleanup.  No private temporary becomes a final artifact.
            for name, temporary in self._temporary.items():
                self._discard(temporary)
                for source, _target in self.artifacts(self.jobs[name], temporary):
                    self._discard(source)


class JsonState:
    """Single-writer JSON state with atomic replacement and stable key order."""

    def __init__(self, path: Path, payload: Mapping[str, object]):
        self.path = path
        self.payload = dict(payload)

    def set_value(self, group: str, key: str, value: object) -> None:
        """Save a nested update or roll back the in-memory payload.

        In particular, a drained successful save after another job's failed
        save must not accidentally persist the failed job's module entry.
        """
        marker = object()
        previous = self.payload.get(group, marker)
        if previous is marker:
            updated = {}
        elif isinstance(previous, Mapping):
            updated = dict(previous)
        else:
            raise TypeError(f"state group is not a mapping: {group}")
        updated[key] = value
        self.payload[group] = updated
        try:
            self.save()
        except BaseException:
            if previous is marker:
                self.payload.pop(group, None)
            else:
                self.payload[group] = previous
            raise

    def save(self) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        temporary = self.path.with_name(f".{self.path.name}.{uuid.uuid4().hex}.tmp")
        try:
            with temporary.open("w", encoding="utf-8") as stream:
                json.dump(self.payload, stream, sort_keys=True)
                stream.write("\n")
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(temporary, self.path)
        finally:
            temporary.unlink(missing_ok=True)


class BuildLock:
    """Nonblocking advisory exclusion for independent builder processes."""

    def __init__(self, path: Path, *, read_only: bool = False):
        self.path = path
        self.read_only = read_only
        self._stream = None

    def __enter__(self):
        if self.read_only:
            # A dry run on a clean checkout should leave no build directory.
            try:
                self._stream = self.path.open("r")
            except FileNotFoundError:
                return self
        else:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            self._stream = self.path.open("a+")
        mode = fcntl.LOCK_SH if self.read_only else fcntl.LOCK_EX
        try:
            fcntl.flock(self._stream.fileno(), mode | fcntl.LOCK_NB)
        except BlockingIOError as error:
            self._stream.close()
            self._stream = None
            raise RuntimeError(f"another builder holds {self.path}") from error
        return self

    def __exit__(self, exc_type, exc_value, traceback_object):
        if self._stream is None:
            return
        try:
            fcntl.flock(self._stream.fileno(), fcntl.LOCK_UN)
        finally:
            self._stream.close()
            self._stream = None
