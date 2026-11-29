#!/usr/bin/env python3
"""Read-only source/build-log census for choosing files to profile first.

The ranking uses explicit heartbeat annotations and source size only. It does
not predict or measure elaboration time. No Lean/Lake/build process is run.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
from typing import Any

IMPORT_ROOTS = ("SquareIce", "Carleson", "PicksTheorem")
HEARTBEAT = re.compile(r"^\s*set_option\s+maxHeartbeats\s+(\d+)", re.MULTILINE)
TRACE = re.compile(r"^\s*set_option\s+trace\.", re.MULTILINE)
PROFILER = re.compile(r"^\s*set_option\s+profiler(?:\s|\.)", re.MULTILINE)
DECLARATION = re.compile(
    r"^\s*(?:(?:private|protected|public|noncomputable)\s+)*"
    r"(?:theorem|lemma|def|instance|structure|class|abbrev|example)\b")


def code_only(source: str) -> str:
    """Blank nested comments and strings, preserving positions and newlines."""
    out: list[str] = []
    i = 0
    depth = 0
    string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif string:
            char = source[i]
            out.append("\n" if char == "\n" else " ")
            if char == "\\" and i + 1 < len(source):
                out.append(" ")
                i += 2
                continue
            if char == '"':
                string = False
            i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                out.append(" ")
                i += 1
        elif source[i] == '"':
            string = True
            out.append(" ")
            i += 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def project_sources(root: Path) -> list[Path]:
    return sorted(
        [path for name in IMPORT_ROOTS for path in (root / name).rglob("*.lean")]
        + ([root / "SquareIce.lean"] if (root / "SquareIce.lean").exists() else []))


def source_row(root: Path, path: Path) -> dict[str, Any]:
    raw = path.read_text()
    code = code_only(raw)
    heartbeats = [int(value) for value in HEARTBEAT.findall(code)]
    return {
        "path": str(path.relative_to(root)),
        "lines": len(raw.splitlines()),
        "bytes": len(raw.encode()),
        "declaration_lines_approximate": sum(bool(DECLARATION.match(line)) for line in code.splitlines()),
        "max_heartbeats": max(heartbeats, default=0),
        "heartbeat_annotation_count": len(heartbeats),
        "trace_option_lines": len(TRACE.findall(code)),
        "profiler_option_lines": len(PROFILER.findall(code)),
    }


def analyze(root: Path, log_path: Path) -> dict[str, Any]:
    log_bytes = log_path.read_bytes()
    lines = log_bytes.decode().splitlines()
    lean_lines = [line.removeprefix("lean ") for line in lines if line.startswith("lean ")]
    cached_lines = [line for line in lines if line.startswith("cached ")]
    error_files = Counter(
        re.sub(r":\d+:\d+: error.*", "", line).removeprefix(str(root) + "/")
        for line in lines if re.search(r":\d+:\d+: error", line))
    sources = project_sources(root)
    rows = {row["path"]: row for row in map(lambda path: source_row(root, path), sources)}
    reached = sorted(set(lean_lines))
    missing = sorted(set(reached) - set(rows))
    if missing:
        raise ValueError(f"build log names unknown sources: {missing}")
    reached_rows = [rows[path] for path in reached]
    heartbeat_reached = sorted(
        (row for row in reached_rows if row["heartbeat_annotation_count"]),
        key=lambda row: (-row["max_heartbeats"], -row["lines"], row["path"]))
    large_plain = sorted(
        (row for row in reached_rows if not row["heartbeat_annotation_count"]),
        key=lambda row: (-row["lines"], row["path"]))
    heartbeat_rows = [row for row in rows.values() if row["heartbeat_annotation_count"]]
    return {
        "captured_utc": datetime.now(timezone.utc).isoformat(),
        "root": str(root), "log": str(log_path),
        "log_sha256": hashlib.sha256(log_bytes).hexdigest(), "log_line_count": len(lines),
        "log_summary": {
            "lean_lines": len(lean_lines), "unique_sources_on_lean_lines": len(reached),
            "cached_lines": len(cached_lines), "error_messages_by_source": dict(sorted(error_files.items())),
        },
        "source_summary": {
            "project_sources": len(sources),
            "sources_with_heartbeat_annotations": len({row["path"] for row in heartbeat_rows}),
            "heartbeat_annotations": sum(row["heartbeat_annotation_count"] for row in heartbeat_rows),
            "sources_with_trace_options": sum(bool(row["trace_option_lines"]) for row in rows.values()),
            "sources_with_profiler_options": sum(bool(row["profiler_option_lines"]) for row in rows.values()),
        },
        "ranking_semantics": "Priority only: descending maximum explicit heartbeat value, then lines; not a runtime estimate.",
        "reached_heartbeat_candidates": heartbeat_reached,
        "reached_largest_without_heartbeat_annotations": large_plain,
        "largest_sources_overall": sorted(rows.values(), key=lambda row: (-row["lines"], row["path"]))[:50],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--log", type=Path,
                        default=Path("results/formalization/BUILD_ELABORATION_IMPORTS.log"))
    parser.add_argument("--output", type=Path, help="optional private JSON output")
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    log = args.log if args.log.is_absolute() else root / args.log
    result = analyze(root, log.resolve(strict=True))
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        output = args.output if args.output.is_absolute() else root / args.output
        private = (root / ".ultramath").resolve()
        if not output.resolve().is_relative_to(private):
            parser.error("--output must be private, below ROOT/.ultramath")
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(text)
    print(json.dumps({"source_summary": result["source_summary"],
                      "log_summary": result["log_summary"],
                      "log_sha256": result["log_sha256"]}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
