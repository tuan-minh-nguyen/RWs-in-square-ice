# Pending O2 formalisation (single-branch development)

The files in this directory are **unverified development sources**, not part
of the certified SquareIce import tree. They were transferred without changing
the O3 source files, root imports, pinned dependencies or existing audit suite.
The previous O2 branch is historical; all new work is on main.

Run `lake env python3 development/o2/verify.py` after fetching and verifying
the pinned Mathlib artifacts. The verifier rebuilds the exact local dependency
closure into a fresh output directory, checks every pending module with warnings
fatal, and runs the declaration-level axiom gate and manuscript audit. It fails
on an error or an unregistered O2 module. Use `--plan` or
`--mathlib-imports` to inspect the dependency closure without Lean.

The prior branch's CI run 46532559509 is not certification of this snapshot.
After the independent build succeeds, move the checked sources into their
canonical paths and register the full audit in the main verification suite.
Do not mark O2 closed until the actual manuscript consumers are checked.

Current pending modules include physical norms, common representatives,
strong forward/curl projection and Hodge identities, qualitative and
quantitative mass residuals, general vectors, the real projection
identification, and first-difference low-frequency bounds. The actual cutoff
covariance and moment hypotheses, quantitative projection-error identities,
full physical positive-mass comparison and occupation consumers remain open.
