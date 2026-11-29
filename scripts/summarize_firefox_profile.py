#!/usr/bin/env python3
"""Summarize self/inclusive wall time in Lean's Firefox trace-profiler JSON.

This intentionally does not treat ``threadCPUDelta`` as CPU time: Lean 4.33.1
fills it with elapsed trace deltas. Use GNU time output for user/system CPU.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
from typing import Any


def _array(obj: dict[str, Any], key: str) -> list[Any]:
    value = obj.get(key)
    if not isinstance(value, list):
        raise ValueError(f"missing or non-array field {key!r}")
    return value


def _checked_length(obj: dict[str, Any], keys: list[str]) -> int:
    arrays = [_array(obj, key) for key in keys]
    if not arrays:
        raise ValueError("no parallel arrays supplied")
    lengths = {len(a) for a in arrays}
    if len(lengths) != 1:
        raise ValueError(f"parallel-array length mismatch: {dict(zip(keys, map(len, arrays)))}")
    length = next(iter(lengths))
    if "length" in obj and obj["length"] != length:
        raise ValueError(f"declared length {obj['length']} != array length {length}")
    return length


def _stack_names(thread: dict[str, Any], stack_index: int, cache: dict[int, tuple[str, ...]]) -> tuple[str, ...]:
    """Return top-to-root function names for a Firefox stack index."""
    if stack_index in cache:
        return cache[stack_index]
    stacks = thread["stackTable"]
    frames = thread["frameTable"]
    funcs = thread["funcTable"]
    strings = _array(thread, "stringArray")
    seen: set[int] = set()
    names: list[str] = []
    cursor: int | None = stack_index
    while cursor is not None:
        if not isinstance(cursor, int) or isinstance(cursor, bool) or not 0 <= cursor < len(stacks["frame"]):
            raise ValueError(f"invalid stack index {cursor!r}")
        if cursor in seen:
            raise ValueError(f"cycle in stack prefixes at {cursor}")
        seen.add(cursor)
        frame_index = stacks["frame"][cursor]
        if not isinstance(frame_index, int) or not 0 <= frame_index < len(frames["func"]):
            raise ValueError(f"invalid frame index {frame_index!r}")
        func_index = frames["func"][frame_index]
        if not isinstance(func_index, int) or not 0 <= func_index < len(funcs["name"]):
            raise ValueError(f"invalid function index {func_index!r}")
        string_index = funcs["name"][func_index]
        if not isinstance(string_index, int) or not 0 <= string_index < len(strings):
            raise ValueError(f"invalid string index {string_index!r}")
        name = strings[string_index]
        if not isinstance(name, str):
            raise ValueError(f"non-string function name at string index {string_index}")
        names.append(name)
        cursor = stacks["prefix"][cursor]
    result = tuple(names)
    cache[stack_index] = result
    return result


def summarize(profile: dict[str, Any]) -> dict[str, Any]:
    threads = _array(profile, "threads")
    self_ms: defaultdict[str, float] = defaultdict(float)
    inclusive_ms: defaultdict[str, float] = defaultdict(float)
    total_ms = 0.0
    sample_count = 0
    nonempty_samples = 0
    timestamps: list[float] = []

    for thread_number, thread in enumerate(threads):
        if not isinstance(thread, dict):
            raise ValueError(f"thread {thread_number} is not an object")
        _checked_length(thread["stackTable"], ["frame", "prefix"])
        _checked_length(thread["frameTable"], ["func"])
        _checked_length(thread["funcTable"], ["name"])
        samples = thread["samples"]
        count = _checked_length(samples, ["stack", "time", "weight"])
        if samples.get("weightType") != "tracing-ms":
            raise ValueError(f"unsupported sample weightType {samples.get('weightType')!r}")
        cache: dict[int, tuple[str, ...]] = {}
        for index in range(count):
            weight = samples["weight"][index]
            instant = samples["time"][index]
            if not isinstance(weight, (int, float)) or isinstance(weight, bool) or weight < 0:
                raise ValueError(f"invalid sample weight {weight!r} at thread {thread_number}:{index}")
            if not isinstance(instant, (int, float)) or isinstance(instant, bool):
                raise ValueError(f"invalid sample time {instant!r} at thread {thread_number}:{index}")
            weight = float(weight)
            timestamps.append(float(instant))
            names = _stack_names(thread, samples["stack"][index], cache)
            if not names:
                raise ValueError(f"empty stack at thread {thread_number}:{index}")
            self_ms[names[0]] += weight
            # Recursive repetitions of a name still represent only one inclusive
            # interval for this sample.
            for name in set(names):
                inclusive_ms[name] += weight
            total_ms += weight
            sample_count += 1
            nonempty_samples += int(weight > 0)

    names = set(self_ms) | set(inclusive_ms)
    rows = [
        {"name": name, "self_ms": round(self_ms[name], 6),
         "inclusive_ms": round(inclusive_ms[name], 6)}
        for name in names
    ]
    rows.sort(key=lambda row: (-row["self_ms"], -row["inclusive_ms"], row["name"]))
    return {
        "units": "milliseconds of trace wall-clock weight (not CPU time)",
        "threads": len(threads),
        "samples": sample_count,
        "positive_weight_samples": nonempty_samples,
        "sum_self_ms": round(total_ms, 6),
        "observed_span_ms": round(max(timestamps) - min(timestamps), 6) if timestamps else 0.0,
        "warning": "Inclusive sums overlap nested events and threads; neither total is process CPU time.",
        "functions": rows,
    }


def parse_gnu_time(text: str) -> dict[str, Any]:
    """Extract portable fields from ``/usr/bin/time -v`` without guessing units."""
    result: dict[str, Any] = {}
    for raw in text.splitlines():
        line = raw.strip()
        if ": " not in line:
            continue
        key, value = line.rsplit(": ", 1)
        if key == "User time (seconds)":
            result["user_seconds"] = float(value)
        elif key == "System time (seconds)":
            result["system_seconds"] = float(value)
        elif key == "Maximum resident set size (kbytes)":
            result["maximum_rss_kib"] = int(value)
        elif key == "Percent of CPU this job got":
            result["cpu_percent_reported"] = value
        elif key == "Elapsed (wall clock) time (h:mm:ss or m:ss)":
            pieces = value.split(":")
            if len(pieces) not in (2, 3):
                raise ValueError(f"unrecognized GNU elapsed time {value!r}")
            seconds = float(pieces[-1]) + 60 * int(pieces[-2])
            if len(pieces) == 3:
                seconds += 3600 * int(pieces[0])
            result["elapsed_seconds"] = seconds
        elif key == "Exit status":
            result["exit_status"] = int(value)
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=Path, help="trace.profiler.output JSON")
    parser.add_argument("--resources", type=Path, help="optional /usr/bin/time -v log")
    parser.add_argument("--limit", type=int, default=25, help="rows in text output (default: 25)")
    parser.add_argument("--json", action="store_true", help="emit complete JSON summary")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")
    profile = json.loads(args.profile.read_text())
    if not isinstance(profile, dict):
        parser.error("profile root must be a JSON object")
    result = summarize(profile)
    if args.resources:
        result["resources"] = parse_gnu_time(args.resources.read_text())
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
        return 0
    print(f"Threads: {result['threads']}; nonzero samples: {result['positive_weight_samples']}; "
          f"observed span: {result['observed_span_ms']:.3f} ms")
    print("Wall-clock trace weights, not CPU time. Inclusive values overlap nested events/threads.")
    print(f"{'self ms':>12} {'inclusive ms':>13}  function")
    for row in result["functions"][:args.limit]:
        print(f"{row['self_ms']:12.3f} {row['inclusive_ms']:13.3f}  {row['name']}")
    if args.resources:
        print("GNU time: " + json.dumps(result["resources"], sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
