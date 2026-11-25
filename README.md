# Random walks in square ice

Lean 4 formalisation supporting Tuan-Minh Nguyen's *Superdiffusive invariance
principle for random walks in square ice*. The mathematical targets are the
second-moment theorem `thm:main` and the stronger quenched invariance principle
`qip` from the paper.

## Proof status: partial formalisation

**Neither `thm:main` nor `qip` is proved here.** A compiling module count is not
a completion claim. The principal `qip` proposition is defined in
[`SquareIce/Probability/QuenchedJ1Statement.lean`](SquareIce/Probability/QuenchedJ1Statement.lean).
The repository contains proved interfaces and mathematical components developed
so far, together with their explicit missing statistical-mechanics, analytic and
probabilistic inputs.

The current checked scope is **785 local `SquareIce`/`Carleson`/`JordanPick`
files and 581 audit files**, with **714 unique aggregate imports**. All
audited declarations use only the expected `propext`, `Classical.choice`, and
`Quot.sound` axioms. Wave 81 integrates eight accepted source modules and eight
audit files, covering **34 declarations**. They prove strong J1 measurability of
the literal scaled path, including terminal arrivals, plus random finite-grid
Hermitian positivity, continuous Whitt bracket-jump support, fixed-cell
vertex-moment and normalized-rate steps, cardinality-free spatial-hitting
moments, a full finite-diamond output-height law, and an every-input raw `L²`
singular-sheet convolution.
Normalized random predictable bracket convergence, changing-cell statistics,
physical logarithmic response and tightness remain open. The eight accepted
directions have genuinely different bounded scopes; they do not complete the
principal targets. The old `hpath` obligation is discharged, but quenched J1
convergence is still its own required input. See
[`results/formalization/WAVE81.md`](results/formalization/WAVE81.md),
following [`results/formalization/WAVE80.md`](results/formalization/WAVE80.md).

The current goal is **conditional QIP from precisely cited external results**.
Near-proved external inputs can remain sourced hypotheses once transcribed with
their exact assumptions. General singular Mikhlin, augmented CCW, full Whitt
FCLT and separated-region Ray--Spinka coupling remain open; the new Freedman and
Joukowski mechanisms are narrower than their intended applications. NguyenQ
remains a native obligation. Full-plane physical response, global cell
statistics, normalized brackets, Brownian corrected-path convergence, tightness
and complete spatial corrector removal remain internal work, not hidden external
premises. `qip`, conditional QIP and `MainMomentStatement` remain unproved. See
[`results/formalization/QIP_CONDITIONAL_TARGET.md`](results/formalization/QIP_CONDITIONAL_TARGET.md),
[`results/formalization/QIP_EXTERNAL_REMAINING.md`](results/formalization/QIP_EXTERNAL_REMAINING.md)
and [`results/formalization/DEPENDENCIES.md`](results/formalization/DEPENDENCIES.md).

## Detailed remaining work and public source reuse

[`REMAINING_OBLIGATIONS.md`](results/formalization/REMAINING_OBLIGATIONS.md)
lists each native proof obligation, its current interface, the missing
mathematical step and a useful bounded next target. The accompanying public
source map has checked proof bodies rather than repository-title matches:
[`PUBLIC_REUSE_PLAYBOOK.md`](results/formalization/PUBLIC_REUSE_PLAYBOOK.md)
maps usable mechanisms and rejected routes, while
[`PUBLIC_REUSE_RECEIPTS.md`](results/formalization/PUBLIC_REUSE_RECEIPTS.md)
records immutable source revisions, licences, toolchains, selected hashes and
inspection limits. These are engineering guides, not additional theorem
hypotheses or a newer completion claim.

## Dependencies

- Lean toolchain `leanprover/lean4:v4.33.1`, pinned by `lean-toolchain`;
- Mathlib4 tag `v4.33.1`, commit
  [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474);
- Python 3 for the deterministic build and audit drivers.

Mathlib and its dependencies are resolved by Lake and are not vendored as build
products. `Carleson` and `JordanPick` sources needed by project imports are
retained here with their notices.

## Build and audit

From the repository root:

```sh
lake update
lake exe cache get
lake build
lake env python3 scripts/build_square_ice.py --incremental
lake env python3 scripts/verify_square_ice_additions.py
```

`lake update` resolves the pinned dependency revisions on first checkout.
`lake exe cache get` reuses Mathlib's compatible prebuilt artifacts when
available. The two project scripts can also be used directly when a matching
Mathlib is already supplied on `LEAN_PATH`.

`build_square_ice.py` builds all three local source trees with import-cycle
checking. `verify_square_ice_additions.py` runs every registered `#print axioms`
audit and scans every local source for `sorry`, `admit`, `axiom`, and prohibited
unsafe declarations. It checks mathematical fragments, not the still-unproved
paper propositions. The verifier overlaps independent audit processes using two
workers by default; use `--jobs 1` for serial mode, especially under memory
pressure. The matched two-worker experiment and full validation are documented in
[`PERFORMANCE_AUDIT_JOBS.md`](results/formalization/PERFORMANCE_AUDIT_JOBS.md).

The current successful reference logs are
[`BUILD_785.log`](results/formalization/BUILD_785.log) and
[`verification/run-785.log`](results/formalization/verification/run-785.log).
They record a complete root build and all **581/581** registered audits, using
verified cache for eligible baseline modules. The eight Wave 81 source modules
and aggregate were freshly elaborated; this was not from-empty. The verifier
reports **9,706** permitted axiom groups, including repeated integrated probes,
and **43 axiom-free declarations**. The root has **977 artifacts** and **566**
integrated probes. File-level integrity records are under
[`verification`](results/formalization/verification/). The two-worker audit
timing is retained in `run-785.log`; the matched benchmark remains in
`PERFORMANCE_AUDIT_JOBS.md`.

## Provenance and licensing

The Square-ice source includes Apache-2.0 licensed code and namespace-adapted
ports; the per-file notices are retained. See
[`SquareIce/THIRD_PARTY_NOTICES.md`](SquareIce/THIRD_PARTY_NOTICES.md),
[`SquareIce/LICENSE-APACHE`](SquareIce/LICENSE-APACHE),
[`Carleson/LICENSE`](Carleson/LICENSE), and
[`Vendor/JORDAN_PICK_NOTICE`](Vendor/JORDAN_PICK_NOTICE). All except the explicitly
partial mathematical targets are compiled proofs, not asserted external axioms.

Public source-inspection references relevant to the QIP work are catalogued in
[`QIP_PUBLIC_SOURCES.md`](results/formalization/QIP_PUBLIC_SOURCES.md). Referenced
external packages have their own toolchains and are not silently substituted for
the pinned build environment. Temporary swarm workspaces, generated `.olean`
artifacts, logs from superseded checkpoints, source-paper attachments and
standalone research notes are not required for compilation and are not part of
this source release.
