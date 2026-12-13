#!/usr/bin/env python3
"""Check the Lean sources and the two manuscript test files."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TESTS = ("tests/Main.lean", "tests/Manuscript.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

_COMMENT_OR_STRING = re.compile(r'/-|--|"')


def code_only(source: str) -> str:
    """Blank nested block/line comments and strings, preserving positions."""
    out = []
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
            # Copy ordinary code in one slice, stopping at the next delimiter.
            marker = _COMMENT_OR_STRING.search(source, i + 1)
            end = marker.start() if marker else len(source)
            out.append(source[i:end])
            i = end
    return "".join(out)


def check_source(path):
    source = path.read_text(encoding="utf-8")
    if not any(word in source for word in ("sorry", "admit", "axiom", "unsafe")):
        return
    for number, line in enumerate(code_only(source).splitlines(), 1):
        if (re.search(r"\b(?:sorry|admit|axiom)\b", line) or
                re.search(r"(?:^|\])\s*(?:(?:private|protected|public|noncomputable)\s+)*unsafe\b", line)):
            raise ValueError(f"{path}:{number}: forbidden declaration or placeholder: {line.strip()}")


def check_reports(source, output):
    expected = Counter(re.findall(r"^#print axioms (\S+)", code_only(source), re.MULTILINE))
    if not expected:
        raise ValueError("no axiom checks requested")
    if re.search(r"declaration uses [`'‘]sorry[`'’]", output):
        raise ValueError("Lean reported a placeholder")
    reports = re.findall(
        r"'([^\n]+?)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        output)
    actual = Counter(name for name, _ in reports)
    if expected != actual:
        raise ValueError(f"missing {dict(expected - actual)}, unexpected {dict(actual - expected)}")
    for name, axioms in reports:
        used = {a.strip().removesuffix(".{u}") for a in axioms.split(",") if a.strip()}
        if used - ALLOWED:
            raise ValueError(f"{name}: unexpected axioms {sorted(used - ALLOWED)}")
    return len(reports)


def check_test(name):
    return subprocess.run(
        ["lean", "-DwarningAsError=true", name], cwd=ROOT, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2,
                        help="number of simultaneous Lean tests (default 2)")
    args = parser.parse_args()
    sources = [ROOT / "SquareIce.lean", *(ROOT / p for p in TESTS)]
    for directory in ("SquareIce", "Carleson", "PicksTheorem"):
        sources.extend((ROOT / directory).rglob("*.lean"))
    for path in sources:
        check_source(path)
    print(f"Scanned {len(sources)} Lean files.", flush=True)
    # Both tests read the compiled library. Keep diagnostics in manuscript order.
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, result in zip(TESTS, pool.map(check_test, TESTS)):
            print(result.stdout, end="", flush=True)
            if result.returncode:
                sys.exit(result.returncode)
            count = check_reports((ROOT / name).read_text(encoding="utf-8"), result.stdout)
            print(f"{name}: {count} axiom checks passed.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit(str(exc))
