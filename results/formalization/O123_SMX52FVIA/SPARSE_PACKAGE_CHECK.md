# Sparse Lake/package verification

`check_pinned_dependencies.py` originally required every package to be a full
Git checkout with resolvable HEAD. Mathlib here is a sparse Lake cache with
`refs/heads/.invalid`, and the other package directories are absent from the
isolated worktree.

The checker now resolves the expected manifest commit directly on sparse caches
and rejects every modified or added tracked file. Non-materialized deletions
are explicitly counted. Mathlib: 9032 non-materialized paths; zero modified or
added files. Packages absent from the isolated worktree are checked with the
original project's complete read-only checkout. It has the required revisions
and clean tracked sources. No package is silently skipped.
