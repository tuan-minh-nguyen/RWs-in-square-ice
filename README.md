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

The current checked scope is **617 local `SquareIce`/`Carleson`/`JordanPick`
modules and 415 audit files**. All audited declarations use only the expected
`propext`, `Classical.choice`, and `Quot.sound` axioms. The eight mechanisms added
in Wave 58 cover finite completed-arrival brackets, fixed-stratum renewed-path
kernels, a real-time pre-stopping increment, local-$J_1$ evaluation at continuity
points, a full/reversible resolvent-minimizer defect, exact mixed full-field cell
moments, restricted pivotal packings, and fixed-profile two-site wiring
comparisons. Their boundaries and the next gates are documented in
[`results/formalization/WAVE58.md`](results/formalization/WAVE58.md).
Wave 59 additionally proves exact count-stratum conditional increments with
global L1 control, explicit stopped-L2 completed-arrival brackets, and new
profile/residual/cutoff mechanisms; see
[`results/formalization/WAVE59.md`](results/formalization/WAVE59.md).

The continuous natural-path martingale, normalized physical bracket and
tightness/FCLT assembly, small-mass response asymptotics, and the paper's
scale-uniform/DKKLM/DCHLRR inputs remain open. See
[`results/formalization/DEPENDENCIES.md`](results/formalization/DEPENDENCIES.md)
and [`results/formalization/README.md`](results/formalization/README.md).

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
[`BUILD_601.log`](results/formalization/BUILD_601.log) and
[`verification/run-601.log`](results/formalization/verification/run-601.log).
They record a complete root build/audit pass using the verified cache for
eligible unchanged modules. File-level integrity records are under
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
