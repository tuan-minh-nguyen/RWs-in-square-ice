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
    actual = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
    ).strip()
    expected = package["rev"]
    print(f"{name}: {actual}", flush=True)
    if actual != expected:
        raise SystemExit(f"{name}: expected {expected}, found {actual}")
    # Check tracked files without rejecting untracked build artifacts.
    subprocess.run(["git", "-C", str(checkout), "diff", "--exit-code", "HEAD"], check=True)
print("All pinned dependency revisions and tracked sources verified.")
