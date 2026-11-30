# E8 circuit comparison, planar fibre transport and protective disjointness

## Scope

Base before this integration: `938b17a0a2fd865dbff96cfdc00df7f721f44a88`.
The tree includes the earlier main-6/E8 checkpoint and the two supplied modules
from `ecf997f1b0e888c75312db906a6d72cbed311d7c`. The two supplied audits are
now registered, and the two accepted conditional packages from `smx2s7u2n`
are integrated with canonical import paths.

This is **not a proof of DKKLM (331), a geometric highest-envelope construction,
a uniform positive local fibre fraction, or a completed adaptive decrement**.
The original high-height/intermediate-level statistical argument is still
needed. A conditional theorem must not be cited as though it discharged its
planar, geometric, or probability hypotheses. `qip`, `MainMomentStatement`,
and `thm:main` remain open.

## Supplied geometric and planar results

`E8GeometricCircuitComparison.lean` proves the actual normalized both-zero
comparisons, including
`zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison`.
It has 69 audited declarations. `E8PlanarHeightFibre.lean` has 36 audited
declarations, including the exact square-ice planar counting probability
`zeroWindingPMF_one_exteriorFibre_planar_probability`.

Both are now imported by `SquareIce.lean`, and
`E8GeometricCircuitComparisonAudit.lean` and
`E8PlanarHeightFibreAudit.lean` are registered. The initial integration gate
covered **1,717 local sources and 1,089 audits**, with full serial registry
`python3 scripts/verify_square_ice_additions.py --jobs 1` completing in
43:14.45, without swap and with exit status 0. Its source build log is
`BUILD_ECF997F_INTEGRATION.log`; its summary is
`verification/run-ECF997F-serial-summary.log`.

## Added conditional transport and disjointness

`SquareIce/TorusLimit/E8PlanarConditionalTransport.lean` is m3's
`PlanarConditionalTransport` package. It has 39 audited declarations.
Its new `squareIcePlanarState` exposes an actual auxiliary state on the
square-ice planar fibre. It proves PMF-mass preservation of the image-preimage,
including off-support states, conditional cardinal cancellation, and the
homogeneous full-circuit exterior identity by the actual
`negativeOpenFamilyEvent` representation.

`le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_single_planar_fibre`
transports a displayed lower bound on one positive-mass reference planar fibre
to the homogeneous positive-contour probability on the actual both-zero law.
An alternative aggregates disjoint exterior fibres, rather than weighting a
fibre by its number of representatives. The final consumer
`le_zeroWindingPMF_one_positiveBoundary_partialNegativeCircuit_fibre_of_single_planar_fibre`
then applies the supplied (329)–(330) comparison. A reference planar bound
`hplanar` remains an explicit input; this is not the high-height theorem or
the intermediate-circuit construction.

`SquareIce/TorusLimit/PartialCircuitProtectiveDisjointness.lean` is m7's
`ProtectiveDisjointness` package. It has 26 audited declarations. With the
actual auxiliary open edges, it proves fixed-witness blocking, disjointness of
the existential partial negative circuit and a uniformly separated positive
path, an exterior/fibre residual partition, and the real-measure residual
consumer. A far-right-point constructor provides a nonvacuous separation
mechanism, and the two-gauge conversion preserves the true-gauge sign reversal.

Its conclusion
`zeroWindingPMF_uniformlySeparated_le_of_homogeneous_circuit_bound` still
requires the homogeneous circuit lower bound `hcircuit` and geometric
identification/inclusion `hNC`. It supplies no numerical positive delta and no
highest-envelope construction. The subsequent fibre-cardinality inequality
and `AdaptiveOrderedPairDecrement` remain to be established from the actual
adaptive observation.

The two canonical source hashes are:

```
c8b9d368ac7bb7fb2572971128f02d3394f5faf8bbf7fe1d49789344973b73af  SquareIce/TorusLimit/E8PlanarConditionalTransport.lean
3f42be66e19e2f7eadf52ff2ce7a1da72619ed12c235496a25c0b8be4c8716eb  SquareIce/TorusLimit/PartialCircuitProtectiveDisjointness.lean
```

The canonical audit wrappers change only imports and the audited module names:

```
5bf38c53307d046bff9f9a7146c311d11ca4c5c1d6469c0afd5ae65d7b602fbc  tests/square_ice/E8PlanarConditionalTransportAudit.lean
3c20e6ac3bf33d3290025ef1d613b975ac34aa65e45afc16a400e8dae64e79a5  tests/square_ice/PartialCircuitProtectiveDisjointnessAudit.lean
```

The two new audits are `E8PlanarConditionalTransportAudit.lean` and
`PartialCircuitProtectiveDisjointnessAudit.lean`.

## Independent submissions and rejected shortcuts

m1's high-checkerboard example was reproduced with 30 permitted-axiom
declarations and independent finite geometry/winding computations. It
establishes that a high adjacent-face circuit can coexist with no negative
signed agreement circuit anywhere; it is not a counterexample to DKKLM, but
shows why the low circuit and intermediate-level construction cannot simply
be omitted. Its primary-source audit also identifies the explicit large-scale,
bounded-boundary hypotheses of DCKMO/JEMS Theorem 1.4 and small-scale work.
It is an audit artifact and is not renamed as a proof of (331).

m8's original reproduction freshly elaborated the two supplied sources with
warnings fatal, snapshotted 427 cached local dependencies, and independently
checked the 69+36 declarations. The coordinator reran that script successfully
at current HEAD. m1 and m3 had strict HEAD-equality guards; coordinator-only
scratch runners replaced them by verified base ancestry without editing their
mathematical sources. All four accepted submissions have bounded scope.
The solved board label does not discharge the remaining theorem obligations.

## Final verified checkpoint and limitations

The current `SquareIce.lean` imports all four supplied/accepted modules, and
`AUDITS` contains **1,091 unique entries**. Checks run:

```sh
python3 scripts/build_square_ice_parallel.py
lean -DwarningAsError=true tests/square_ice/E8PlanarConditionalTransportAudit.lean
lean -DwarningAsError=true tests/square_ice/PartialCircuitProtectiveDisjointnessAudit.lean
python3 scripts/verify_square_ice_additions.py --jobs 1
```

Results:

- **1,719 local modules built**, with three fresh elaborations in the final
  incremental build (the two accepted modules and the root umbrella);
- **1,091 audits verified**, and all **1,719 local Lean sources scanned**;
- only `propext`, `Classical.choice`, and `Quot.sound` in audited declarations;
- focused canonical audits cover **39** and **26** declarations respectively;
- final full serial registry took **43:36.51**, maximum RSS **7,790,120 KiB**,
  no swap, exit status 0;
- toolchain Lean 4.33.1/compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
  Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` unchanged;
- one focused invocation without the project LEAN_PATH failed before the
  corrected invocation with the project library passed; no source weakening
  or mathematical theorem failure was involved.

Evidence is in `BUILD_SMX2S7U2N_INTEGRATION.log`,
`verification/run-SMX2S7U2N-serial-summary.log`, and the two new canonical
audit logs. The raw serial output is retained locally under `.scratch/`;
reference log byte equality and reproducibility of cached outputs do not make
this a from-empty build.

### Remaining mathematical work

1. Prove the exact positive-contour circuit bound in (331), including DKKLM's
   low circuit, intermediate signed diagonal levels, planar uniformity, small
   scales, surrounding domains, and real centre/radius hypotheses. Merely
   quoting a high `h >= k` adjacent-face circuit is insufficient.
2. Construct the canonical highest geometric crossing and identify its
   adaptive prescribed edges/exterior observation. Lexicographic selection,
   agreement-only circuits, generic four-point association and frozen full
   start histories are rejected shortcuts.
3. Prove the genuine protective-event inclusion/disjointness with all unread
   edge-support conditions, and descend to a volume-uniform positive local
   fibre count before passing delta into `AdaptiveOrderedPairDecrement`.
4. Complete and identify the full model and simultaneous both-zero law where
   needed. Do not infer `qip`, `MainMomentStatement` or `thm:main` from the
   conditional transport or a registered axiom report.
