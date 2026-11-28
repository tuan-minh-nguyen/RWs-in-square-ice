# Restricted bounded-component flips on the common square-ice law

## Established conclusion

With `H : RectangularTorusLimitInput` and the maximal-entropy uniqueness input `U`,
let `D := (commonLimitCertificate H U).balancedPlaneLimit.model`.
For every finite set of odd seeds `s` and every odd seed `i`, the primary proof
`commonLimit_boundedComponentFlips_restrict_goodSeeds_raw` establishes

```lean
MeasurePreserving (boundedComponentFlip i.1 i.2)
  (D.π.restrict {ω : Environment | GoodSeeds s ω})
  (D.π.restrict {ω : Environment | GoodSeeds s ω})
```

There are no extra escape, winding, continuity, all-odd finiteness or native-flip
invariance assumptions. `commonLimit_coherentE3Input_raw` then applies
`coherentE3Input_of_goodSeeds_native_flips` to obtain `CoherentE3Input D`.

This is the requested restricted flip and coherent-E3 result. It is not QIP or a
main-moment theorem, and it does not manufacture the geometric statistics needed
for simultaneous marked signs.

## Construction

*Finite torus exchange.* `FinitePatternExchange.lean` exchanges finite patterns
only when exactly one of two alternatives occurs, fixing matching-overlap and
other configurations. It fixes all outside arrows. Vanishing signed outflow
difference gives ice preservation, exact exterior-fibre cardinality and uniform
raw probability identities. The both-zero-winding versions retain separate
homology requirements and are not silently used as a global substitute.

*Embedding and limit.* `RawNativePatternExchange.lean` embeds two arrow patterns
of a native bounded-component flip on large raw even tori. On a two-layer halo,
each vertex either sees no changed incident arrow or a complete embedded star;
the two full-plane ice equations prove zero outflow difference. Raw tori may
have nonzero homology. The exchange concerns two finite patterns on the same
torus, not a requirement that the full-plane flipped lift remain in that torus's
environment range. `CommonFinitePatternExchange.lean` transports eventual exact
clopen probabilities to the actual raw limit.

*Exact arrow/height support.* `finiteArrowPattern_arrowBox_eq_heightCylinder`
keeps all predecessor face values needed to reconstruct heights, not merely a
one-way arrow consequence. `arrow_boundedComponentFlip_eq_outside` proves the
actual altered-arrow support from the literal bounded-component formula.

*Witness exhaustion.* `NativeBoundedComponentWitness.lean` defines common clopen
boxes for every component in `insert i s`, finite realized height patterns, and
monotone box exhaustions of both original and flipped bounded branches. The
selected field and `GoodSeeds` are unchanged by the native flip. A fixed box
therefore has controlled flipped/original finite-height cylinders without a
radius-tail or frontier argument. `RawNativeWitnessAssembly.lean` uses native
involutivity and a common increment formula to pair finite before/after patterns
and then sums the raw-limit equalities. The infinite branch is the identity on
both sides of the measure comparison.

No periodized full-plane flip law, zero-winding shared completion, independent
geometry, or Gaussian/Wick argument is used.

## Remaining inputs

The still separate inputs are actual same-model `A : CrossingArmTails ... D.π`
and `hradius : ActualRadiusCircuitInterface D A`, all-odd finite-component data
under that interface, DCHLRR/log-height premises and nested/external geometry.
After those are supplied, use
`commonLimit_simultaneous_marked_sign_law_of_goodSeeds_native_flips`
with the newly proved flip input. `actualRadiusCircuitInterface_of_K_eq` still
requires an already supplied crossing-tail record and identification of its
counter; it is not an `H,U` constructor.

Independent alternatives in `smx0yyqd9/m1` (two one-sided pattern inequalities)
and `.../m3` (an explicit finite involution) reached the same exact conclusion.
They were replayed but are not counted as three different mathematical results
or all installed under duplicate names. `.../m4` independently replayed the
target and checked the flat-star locality disclosed in its scope note.

## Verification accounting

The five production modules are:

- `FinitePatternExchange`;
- `CommonFinitePatternExchange`;
- `RawNativePatternExchange`;
- `NativeBoundedComponentWitness`;
- `RawNativeWitnessAssembly`.

The combined audit `RawNativeFlipAudit.lean` covers 156 distinct declarations.
Each has a full-`@` signature with full names, universes and explicit arguments
and an individual permitted-axiom report. The coordinator replay of all five
sources and the audit passed with warnings as errors and only `propext`,
`Classical.choice`, and `Quot.sound`; see
`.scratch/review-smx0yyqd9/m2/coordinator.log` and the target-assembly replay in
`.scratch/review-smx0yyqd9/m4/`.

## Completed canonical gate

The dependency-aware build and serial registry passed **1,626 modules and 1,026
audits**, with **26,462 permitted nonempty axiom groups and 374 axiom-free
reports**, in **3,015 seconds**, using verified caches rather than an empty
rebuild. All 156 new declarations are covered. Frozen inputs were unchanged:
`d6c3d7a8f4cd81e91bc94bbc8580d457e3030d281ea96593986739ec660212e3`.
See `BUILD_1626_dependency_aware.log`, `verification/run-1626.log`,
`verification/final-1626-gate.json` and `verification/source-1626-scan.txt`.
Build SHA-256:
`723aca349615fe1eb54e0af13946db0e1e7aed3f56305ce021e47ffbdabaee3f`.
Registry SHA-256:
`928bc5334622b58bc17a0389afb9c5cdffa6699c8b53271f240726bdb4a51edf`.

This does not construct the remaining same-law geometric statistics, prove
backward hcur, or prove QIP/MainMomentStatement.
