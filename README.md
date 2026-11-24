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

The current checked scope is **693 local `SquareIce`/`Carleson`/`JordanPick`
modules and 489 audit files**, with **622 unique aggregate imports**. All
audited declarations use only the expected `propext`, `Classical.choice`, and
`Quot.sound` axioms. Wave 69 adds nine source modules and nine audit files,
covering **134 declarations** in **134 ordinary axiom groups**. They provide
completed-arrival predictable covariation, sharp reciprocal-kernel strong
approximation, actual natural-path finite-grid stopping, changing-cell
pointwise quartic minimizer bounds, finite DLR/open support, nested
common-interior splices, a concrete normalized coefficient-one estimate and
finite-mass original-source propagation. Their exact bounded scopes and
remaining statistical inputs are recorded in
[`results/formalization/WAVE69.md`](results/formalization/WAVE69.md), following
[`results/formalization/WAVE68.md`](results/formalization/WAVE68.md).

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
paper propositions.

The current successful reference logs are
[`BUILD_693.log`](results/formalization/BUILD_693.log) and
[`verification/run-693.log`](results/formalization/verification/run-693.log).
They record a complete root build/audit pass using the verified cache for the
683 eligible baseline non-aggregate modules. The nine Wave 69 source modules
and the aggregate were freshly elaborated; this was not a from-empty-cache
rebuild. The verifier reports **8,520** permitted axiom groups.
File-level integrity records are under
[`verification`](results/formalization/verification/).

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
