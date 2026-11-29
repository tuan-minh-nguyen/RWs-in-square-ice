#!/usr/bin/env python3
"""Directly profile one local Lean file without running Lake or a DAG build.

Every generated artifact goes below a new private --work-dir under .ultramath
or .scratch. --dry-run prints the exact plan and starts no process. Only use
--execute after the coordinator declares Lean runs safe and dependencies warm.
The default performs no source edits, cache deletion, or cache skips.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
from typing import Any

from summarize_firefox_profile import parse_gnu_time, summarize

TIME = "/usr/bin/time"
CONFIG_FILES = ("lakefile.lean", "lake-manifest.json", "lean-toolchain")


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def private_work_dir(root: Path, value: Path) -> Path:
    candidate = value if value.is_absolute() else root / value
    candidate = candidate.resolve()
    allowed = tuple((root / name).resolve() for name in (".ultramath", ".scratch"))
    if not any(candidate.is_relative_to(parent) and candidate != parent for parent in allowed):
        raise ValueError("--work-dir must be a strict descendant of ROOT/.ultramath or ROOT/.scratch")
    return candidate


def resolve_target(root: Path, value: Path) -> tuple[Path, Path]:
    source = value if value.is_absolute() else root / value
    try:
        resolved = source.resolve(strict=True)
    except FileNotFoundError as error:
        raise ValueError(f"target does not exist: {source}") from error
    if not resolved.is_file() or resolved.suffix != ".lean":
        raise ValueError("target must be an existing .lean file")
    if not resolved.is_relative_to(root):
        raise ValueError("target must resolve inside ROOT (a symlink escape is rejected)")
    relative = resolved.relative_to(root)
    if relative.parts[0] not in ("SquareIce", "Carleson", "PicksTheorem") and relative != Path("SquareIce.lean"):
        raise ValueError("target must be a project source, not a test/audit/generated file")
    return resolved, relative


def make_plan(args: argparse.Namespace) -> dict[str, Any]:
    root = args.root.resolve(strict=True)
    if not (root / "lakefile.lean").is_file():
        raise ValueError("ROOT is not the expected Lake project")
    source, relative = resolve_target(root, args.target)
    work = private_work_dir(root, args.work_dir)
    olean = work / "olean" / relative.with_suffix(".olean")
    trace = work / "trace.json"
    resources = work / "resources.time"
    log = work / "lean.log"
    lean = shutil.which("lean")
    if lean is None:
        raise ValueError("lean is not on PATH")
    command = [TIME, "-v", "-o", str(resources), lean, "-R", str(root),
               "-o", str(olean)]
    if not args.plain:
        command += ["--profile", f"-Dprofiler.threshold={args.profiler_threshold_ms}"]
        if args.trace_format == "json":
            command += ["-Dtrace.profiler=true",
                        f"-Dtrace.profiler.threshold={args.trace_threshold_ms}",
                        f"-Dtrace.profiler.output={trace}",
                        "-Dtrace.profiler.output.pp=false"]
        elif args.trace_format == "text":
            command += ["-Dtrace.profiler=true",
                        f"-Dtrace.profiler.threshold={args.trace_threshold_ms}"]
    if args.stats:
        command.append("--stats")
    command.append(str(source))
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (
        str(root / ".lake/build/lib/lean"), env.get("LEAN_PATH", ""))))
    return {
        "root": str(root), "source": str(source), "source_relative": str(relative),
        "work_dir": str(work), "olean": str(olean), "trace": str(trace),
        "resources": str(resources), "lean_log": str(log),
        "command": command, "shell_command": shlex.join(command),
        "cwd": str(root), "lean_path": env["LEAN_PATH"], "environment": env,
        "trace_format": "none" if args.plain else args.trace_format,
        "plain": args.plain,
    }


def git_metadata(root: Path) -> dict[str, Any]:
    def run(*arguments: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["git", "-C", str(root), *arguments], text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
    try:
        tracked = run("status", "--porcelain=v1", "--untracked-files=no").stdout.splitlines()
        untracked = run("ls-files", "--others", "--exclude-standard", "-z").stdout
        return {"head": run("rev-parse", "HEAD").stdout.strip(),
                "tracked_status": tracked, "untracked_file_count": untracked.count("\0")}
    except (OSError, subprocess.CalledProcessError) as error:
        return {"unavailable": str(error)}


def public_plan(plan: dict[str, Any]) -> dict[str, Any]:
    return {key: value for key, value in plan.items() if key != "environment"}


def execute(plan: dict[str, Any]) -> int:
    work = Path(plan["work_dir"])
    olean = Path(plan["olean"])
    trace = Path(plan["trace"])
    root = Path(plan["root"])
    if work.exists():
        raise ValueError(f"refusing to reuse or overwrite existing work directory: {work}")
    olean.parent.mkdir(parents=True, exist_ok=False)
    started = datetime.now(timezone.utc)
    manifest: dict[str, Any] = {
        "format": 1, "started_utc": started.isoformat(), **public_plan(plan),
        "source_sha256": sha256(Path(plan["source"])),
        "configuration_sha256": {name: sha256(root / name) for name in CONFIG_FILES},
        "git": git_metadata(root),
        "host_cpu_count": os.cpu_count(),
    }
    with Path(plan["lean_log"]).open("w") as log:
        completed = subprocess.run(plan["command"], cwd=root, env=plan["environment"],
                                   stdout=log, stderr=subprocess.STDOUT, check=False)
    manifest["returncode"] = completed.returncode
    manifest["finished_utc"] = datetime.now(timezone.utc).isoformat()
    manifest["source_sha256_after"] = sha256(Path(plan["source"]))
    if Path(plan["resources"]).is_file():
        manifest["resources"] = parse_gnu_time(Path(plan["resources"]).read_text())
    manifest["olean_created"] = olean.is_file()
    manifest["trace_created"] = trace.is_file()
    result = 0 if completed.returncode == 0 else completed.returncode
    if completed.returncode != 0:
        olean.unlink(missing_ok=True)
        manifest["partial_olean_removed"] = True
    else:
        if manifest["source_sha256_after"] != manifest["source_sha256"]:
            manifest["profile_error"] = "source changed while Lean was running; discard this profile"
            result = 3
        if not olean.is_file() or olean.stat().st_size == 0:
            manifest["profile_error"] = "Lean succeeded but did not create a nonempty private .olean"
            result = 3
        if plan["trace_format"] == "json":
            if not trace.is_file():
                manifest["profile_error"] = "Lean succeeded but trace.profiler.output was not created"
                result = 3
            else:
                try:
                    summary = summarize(json.loads(trace.read_text()))
                    (work / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
                except (ValueError, TypeError, json.JSONDecodeError) as error:
                    manifest["profile_error"] = f"trace JSON validation failed: {error}"
                    result = 3
    manifest_path = work / "manifest.json"
    temporary = work / "manifest.json.tmp"
    temporary.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    temporary.replace(manifest_path)
    print(json.dumps({"returncode": result, "manifest": str(manifest_path),
                      "profile_error": manifest.get("profile_error")}, sort_keys=True))
    return result


def parser() -> argparse.ArgumentParser:
    result = argparse.ArgumentParser(description=__doc__)
    result.add_argument("--root", required=True, type=Path, help="canonical project root (read-only)")
    result.add_argument("--target", required=True, type=Path, help="one project .lean source")
    result.add_argument("--work-dir", required=True, type=Path,
                        help="new private run directory below ROOT/.ultramath or ROOT/.scratch")
    mode = result.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-run", action="store_true", help="print plan; start no process and create no files")
    mode.add_argument("--execute", action="store_true", help="run only after coordinator clearance")
    result.add_argument("--plain", action="store_true",
                        help="unprofiled matched wall/CPU/RSS baseline; no trace flags")
    result.add_argument("--trace-format", choices=("json", "text", "none"), default="json",
                        help="json: Firefox stacks; text: source-positioned timed messages; none: phases only")
    result.add_argument("--profiler-threshold-ms", type=int, default=10)
    result.add_argument("--trace-threshold-ms", type=int, default=25)
    result.add_argument("--stats", action="store_true", help="also emit Lean --stats environment/import totals")
    return result


def main(argv: list[str] | None = None) -> int:
    args = parser().parse_args(argv)
    if args.profiler_threshold_ms < 0 or args.trace_threshold_ms < 0:
        parser().error("profiler thresholds must be nonnegative")
    try:
        plan = make_plan(args)
        if args.dry_run:
            print(json.dumps(public_plan(plan), indent=2, sort_keys=True))
            return 0
        return execute(plan)
    except (OSError, ValueError) as error:
        print(f"error: {error}", file=os.sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
