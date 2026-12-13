#!/usr/bin/env python3
"""Check the actual revision of every dependency against the committed manifest."""
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
manifest = json.loads((ROOT / "lake-manifest.json").read_text())
packages_dir = ROOT / manifest["packagesDir"]
for package in manifest["packages"]:
    if package["type"] != "git":
        raise SystemExit(f"Unexpected non-Git dependency: {package['name']}")
    name = package["name"]
    checkout = packages_dir / name
    if not checkout.is_dir():
        # An isolated worktree may not materialize every package. The main
        # checkout is a read-only source of record for those packages.
        fallback = ROOT.parents[1] / packages_dir.relative_to(ROOT) / name
        if not fallback.is_dir():
            raise SystemExit(f"{name}: no materialized source checkout at {checkout}")
        checkout = fallback
        print(f"{name}: using full main checkout for source verification", flush=True)
    # Git otherwise walks up to the parent repository for an unpacked archive.
    if not (checkout / ".git").exists():
        raise SystemExit(f"{name}: no Git metadata in {checkout}, cannot verify its revision")
    expected = package["rev"]
    try:
        actual = subprocess.check_output(
            ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
        ).strip()
    except subprocess.CalledProcessError:
        # Lake can materialize a package as a sparse source cache whose HEAD
        # is the intentional `refs/heads/.invalid` sentinel. Validate the
        # expected object directly, then allow non-materialized deletions but
        # reject every actual modification/addition. Do not call this a full
        # working-tree check: sparse-layout gaps are reported explicitly.
        try:
            actual = subprocess.check_output(
                ["git", "-C", str(checkout), "rev-parse", f"{expected}^{{commit}}"],
                text=True,
            ).strip()
        except subprocess.CalledProcessError as error:
            raise SystemExit(
                f"{name}: neither HEAD nor expected commit {expected} is available"
            ) from error
        if actual != expected:
            raise SystemExit(f"{name}: expected {expected}, found {actual}")
        process = subprocess.Popen(
            ["git", "-C", str(checkout), "diff", "--name-status", expected, "--"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        modified = []
        missing = 0
        for line in process.stdout:
            status, path = line.rstrip("\n").split("\t", 1)
            if status == "D":
                missing += 1
            else:
                modified.append((status, path))
        error_output = process.stderr.read()
        if process.wait() != 0:
            raise SystemExit(f"{name}: pinned-source diff failed: {error_output}")
        if modified:
            raise SystemExit(f"{name}: modified or added tracked files: {modified[:10]}")
        print(
            f"{name}: {actual} (sparse cache; {missing} non-materialized "
            "tracked paths documented; no modified or added files)",
            flush=True,
        )
        continue
    print(f"{name}: {actual}", flush=True)
    if actual != expected:
        raise SystemExit(f"{name}: expected {expected}, found {actual}")
    # Check tracked files without rejecting untracked build artifacts.
    subprocess.run(["git", "-C", str(checkout), "diff", "--exit-code", "HEAD"], check=True)
print("Pinned commits checked. Complete checkouts have no differences; sparse "
      "package caches explicitly document non-materialized paths and have "
      "no modified or added files.")
