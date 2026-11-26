#!/usr/bin/env python3
"""Audit/delete only rebuildable binaries from inactive project caches.

Sources, proofs, declarations, logs, provenance, transcripts, repositories and
current-run directories are intentionally excluded. The default is dry-run.
Never run this against active or unknown workspaces without checking first.
"""
from __future__ import annotations

import argparse
import json
import os
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ACTIVE_SWARMS = ("smwy0ftvr", "smwy13iux", "smwy191jj")
PRESERVED = (
    ".scratch/o1-coherent-balanced-integration",
    ".scratch/o1-sign-radius",
    ".scratch/o1-balanced-high-probability",
    ".scratch/review-smwy0ftvr",
    ".scratch/review-smwxzl6km",
    ".scratch/review-smwy13iux",
    ".scratch/review-smwy191jj",
)
HEADS = (".lake", ".build", ".scratch")
SUFFIXES = (".olean.private", ".olean.server", ".olean", ".ilean")


def under(path: Path, parent: Path) -> bool:
    try:
        path.relative_to(parent)
        return True
    except ValueError:
        return False


def excluded(path: Path) -> bool:
    return any(under(path, ROOT / ".ultramath" / name) for name in ACTIVE_SWARMS) or any(
        under(path, ROOT / name) for name in PRESERVED
    )


def binary_kind(path: Path) -> str | None:
    for suffix in SUFFIXES:
        if path.name.endswith(suffix):
            return suffix
    return None


def candidates():
    # Restrict traversal to known private build directories, not proof/report trees.
    for member in sorted((member for swarm in (ROOT / ".ultramath").iterdir()
                          if swarm.is_dir() for member in swarm.iterdir()
                          if member.is_dir() and member.name.startswith("m"))):
        if excluded(member):
            continue
        for head in HEADS:
            directory = member / head
            if directory.is_dir() and not directory.is_symlink():
                # Keep proof sources inside these workspaces; only binary files match.
                yield from walk(directory, "inactive-member-cache")
    release = ROOT / ".scratch/release-check"
    if (release / "lean-toolchain").is_file() and (release / "SquareIce.lean").is_file():
        for head in (release / ".lake", release / ".scratch", release / ".build"):
            if head.is_dir() and not head.is_symlink():
                yield from walk(head, "release-check-build")
    for work in (ROOT / ".scratch").glob("review-*"):
        if excluded(work) or not work.is_dir() or work.is_symlink():
            continue
        for head in HEADS:
            directory = work / head
            if directory.is_dir() and not directory.is_symlink():
                yield from walk(directory, "inactive-review-cache")


def walk(start: Path, group: str):
    for current, dirs, files in os.walk(start, followlinks=False):
        dirs[:] = sorted(name for name in dirs
                         if name != ".git" and not (Path(current) / name).is_symlink())
        for name in sorted(files):
            path = Path(current) / name
            if binary_kind(path):
                stat = path.lstat()
                yield {"path": path.relative_to(ROOT).as_posix(), "group": group,
                       "kind": binary_kind(path), "size": stat.st_size,
                       "inode": stat.st_ino, "device": stat.st_dev,
                       "is_symlink": path.is_symlink()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="unlink audited binaries (no directories or sources)")
    args = parser.parse_args()
    found = list(candidates())
    assert not any(excluded(ROOT / file["path"]) for file in found)
    counts = Counter(file["group"] for file in found)
    sizes = Counter({group: sum(file["size"] for file in found if file["group"] == group)
                     for group in counts})
    deleted, skipped = [], []
    if args.apply:
        for file in found:
            path = ROOT / file["path"]
            assert under(path, ROOT) and not excluded(path)
            # Never follow a symlink to a directory. A deleted symlink affects only
            # its own entry; hard links affect only the obsolete workspace entry.
            if not path.is_symlink() and not path.is_file():
                skipped.append(file)
                continue
            stat = path.lstat()
            if stat.st_ino != file["inode"] or stat.st_dev != file["device"] or stat.st_size != file["size"]:
                skipped.append(file)
                continue
            path.unlink()  # Files only: sources, text, repositories and active paths are never removed.
            deleted.append(file)
    record = {
        "recorded_at_utc": datetime.now(timezone.utc).isoformat(),
        "root": str(ROOT),
        "dry_run": not args.apply,
        "candidates": counts,
        "nominal_candidate_bytes": sizes,
        "candidate_file_count": len(found),
        "deleted_file_count": len(deleted),
        "nominal_deleted_bytes": sum(file["size"] for file in deleted),
        "skipped_after_stat": skipped,
        "active_excluded": ACTIVE_SWARMS,
        "preserved_paths": PRESERVED,
        "preserved_in_all_scanned_paths": [
            "all .lean and other source files", "README/SOLUTION/REPORT documents",
            "audits and declarations", "verification logs and hashes", "transcripts",
            "Git repositories and package sources", "the project-root .lake build",
            "all active swarm paths and pending integration/review paths"
        ],
        "byte_count_note": "st_size is nominal, not a physical-space accounting; shared hard links can reduce actual reclamation. Measure du separately.",
        "candidate_files": found,
    }
    destination = ROOT / ".scratch/cache-cleanup"
    destination.mkdir(parents=True, exist_ok=True)
    name = "applied.json" if args.apply else "dry-run.json"
    (destination / name).write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps({key: value for key, value in record.items() if key != "candidate_files"}, indent=2))
    print(f"Candidate manifest: {destination / name}")


if __name__ == "__main__":
    main()
