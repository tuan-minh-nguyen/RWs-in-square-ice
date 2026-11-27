# Projected compensation, flat-sector flips, parent geometry and phase L4

## Completed checkpoint

This record combines the three accepted packages from `smwyco4jc` with the
narrow, independently replayed `smwyd8rta` phase-L4 sequel. Eight source/client
modules and four audit files have been integrated. They follow the earlier
1258-module checkpoint at commit `69d2cffd81261277e1287fe0dbdd7f9318c17928`.

The **complete root gate passed**:

- **1,266 modules and 832 registered audits**;
- **21,508 permitted axiom groups** and **341 axiom-free declarations** in the
  combined registry output;
- only `propext`, `Classical.choice` and `Quot.sound`;
- no `sorryAx`, compiler error, `NativeDecide` or prohibited proof escape in the
  successful build or registry.

Evidence: `BUILD_1266_dependency_aware.log` and
`verification/run-1266.log`, whose final lines are
`Verified 832 audits and scanned 1266 local Lean source files.` and
`Only propext, Classical.choice and Quot.sound occur in audited declarations.`
The registry script returned exit status zero. The gate is incremental and
dependency-aware, not a from-empty rebuild. An intermediate 1262-module/830-
audit gate also passed before the last two packages were added.

**QIP, full O1, `MainMomentStatement` and `thm:main` remain unproved.** No
accepted declaration below is presented as the full physical input named by its
neighbouring manuscript proposition.

## Exact accepted scope

### Projected joint-natural Hermitian compensator

- `SquareIce/Probability/CorrectedNaturalProjectedHermitianCompensator[Client].lean`
- `tests/square_ice/ProjectedHermitianCompensatorAudit.lean` (16 declarations)

At each deterministic time, the compensator is the literal
`E[O_ij(t) | N_t]`, with `N_t` the actual joint corrected-natural filtration.
Strong fixed-time adaptation, pointwise integrability and `B_ij(0)=0` are
proved. The actual product `V_i conj(V_j)-B_ij` is AE equal to the existing
completed/holding-residual joint-natural projection and is a genuine
martingale. No completed arrival or current/unfinished residual is discarded
pathwise.

The ordered conditional increment is identified with the conditional literal
occupation increment using the tower law. Consequently the complete natural-
time Doob grid, and its inverse-square normalization, agree with the sums of
conditional physical-occupation increments. This avoids imposing adaptedness
of the literal mixed occupation.

Actual nonzero-drift clients use corrected drifts `+1,-1`; the initial
no-arrival stratum has positive quenched mass, with diagonal occupation one on
that same stratum. Off-diagonal martingale, conditional-increment and normalized
one-step clients are all constructed without an occupation-adaptedness premise.

The new B is an AE version at every fixed time, not yet a common predictable,
cadlag or locally finite-variation representative. There is no literal
product-minus-literal-occupation martingale, mesh convergence, normalized
bracket convergence, tightness or FCLT in this package.

### Restricted flat-sector flipping through actual weak clusters

- `SquareIce/TorusLimit/NativeFlatFamilyLimitFlip[Client].lean`
- `tests/square_ice/NativeFlatFamilyLimitFlipAudit.lean` (25 signatures, 21
  nontrivial axiom reports)

On flat-singleton sectors the native flip changes only its marked centre and
is continuous/measurable. For a finite height window having only the central
member of the flipped torus residue class, it agrees with the period-residue
flip on that window. Every fixed window has this property eventually along a
cofinal positive-even torus sequence.

Exact involutive finite counting transports native-preimage masses to original
masses. At an actual zero-winding weak cluster, the finite height-cylinder
pi-system extends the identity to every measurable set:

```text
Measure.map nativeFlip (Measure.comap Subtype.val π)
  = π.restrict (FlatFamilyEvent seeds).
```

The operation is done on the full flat-family subtype, not on fixed periodic
laws or a claimed global measurable flip. The normalized conditional version
uses `ProbabilityTheory.cond` and retains positive sector mass explicitly.
Four-torus clients check a nontrivial two-residue window and strictly positive
native-preimage/original nonconstant height-one masses. The actual
`exists_zeroWinding_cluster` client supplies a genuine restricted weak-cluster
law, not intended E1.

This does not contradict the native single-seed non-invariance theorem on fixed
zero-winding torus lifts. Only local residue-unique windows and the restricted
limit law are involved. Arbitrary physical components, full all-seed hflip,
positive sector mass at the intended plane law and coherent E3 are not
constructed.

### Nested parent/external boundaries and correctly oriented potentials

- `SquareIce/Components/NestedParentExternalBoundary[Client].lean`
- `tests/square_ice/NestedParentExternalBoundaryAudit.lean` (23 declarations)

The actual NestedTent radius-four and radius-six agreement-circuit polygons
have strictly nested **real Jordan bounded complementary interiors**, not
surrogate metric balls. Convexity and winding constancy prove diamond
containment; unbounded outward rays rule out boundary-interior membership,
giving strict inclusion.

The actual native fills and raw primitives are retained while the data now use
those Jordan interiors and the actual `+1,-1` exterior signs. Total pair
nesting and the consecutive relation at the inner seed are proved simultaneously
with actual source-simple `SignedAgreementCircuit` data and physical-component
disjointness in the client.

Multiplying the native component primitive by its external sign changes its
gradient to the source's signed `componentForm s`, preserves the exterior
zero normalization and finite support, and repairs the polarity. For matching
odd spin, the uncentred source difference is `2χ`; the native origin-normalized
difference is instead `2(χ(z)-χ(0))`. Numerical clients retain `χ(0)=2` rather
than resetting it.

This is one checked deterministic nested family. No general parent-tree,
strict-fill input, finite-record measurability, intended Gibbs law or countable
full-plane E4 intersection has been constructed.

### Actual checkerboard-phase L4 residual and omitted increments

- `SquareIce/InfiniteVolume/NativePhaseCumulativeN4Bridge[Client].lean`
- `tests/square_ice/NativePhaseCumulativeN4BridgeAudit.lean` (23 declarations)

The two phase sectors are combined by a bounded checkerboard-sign even lift,
with the explicit 0/1 representative. Each anchored native residual is the
difference of two stream-translated **complex L4** native tails, at
`x - phaseAnchor σ` and `0 - phaseAnchor σ`. The finite-path proof preserves
the origin-to-anchor join and the nontrivial phase-one path.

An actual Tonelli calculation on `D.π.prod phaseLaw`, followed by evaluation of
the uniform two-point phase integral, gives

```text
‖twoPhaseLift4 D v₀ v₁‖⁴ = (‖v₀‖⁴ + ‖v₁‖⁴) / 2.
```

The two translated origin tails yield the conservative bound
`‖anchoredNativeTail4‖ ≤ 2*nativeShiftedTailBound4` for `18 < β`, and the
same bound on the augmented tail, with no extra averaging factor. Literal
full-height-minus-F omitted increments are packaged by `MemLp.toLp`, then
specialized to the south/west and two-edge diagonal paths from the real phase
cumulative dictionary. Balanced-plane clients retain the crossing-arm/radius
interfaces and give the corresponding negative-x bound.

This is the L4 bridge, not a weighted N4/hN4/dyadic estimate, physical response
or completed changing-cell covariance dictionary. The original broader phase-
N4 direction in `smwyco4jc` ended without files or a finding; `smwyd8rta` was
deliberately narrowed to this actual L4 transport target. No mathematical
impossibility claim was inferred from the abandoned direction.

## Review, integration and retained scope distinctions

Each member's `reproduce.sh` was rerun successfully. Reports contained exact
full-@ statements, standard axiom lists, non-vacuous actual clients and current
complete-root aggregate imports. Direct and complete-root reports were
compared where supplied. The root installation uses canonical `SquareIce.*`
imports and removes a client's complete-root umbrella import when it would
otherwise create an import cycle. No accepted statement was weakened to make
this integration succeed.

Source and audit SHA-256 records are in `SMWYCO4JC_PHASE_INTEGRATION.sha256`.
Original member packages are under `.ultramath/smwyco4jc/` and
`.ultramath/smwyd8rta/`. Coordinator review/replay logs are retained in the
same private directories. Earlier failed cosmetic elaboration attempts from
the previous integration remain documented separately; no failed build is
included as proof evidence here.

The next open steps include weighted phase N4 with its honest squared
transport loss, a genuinely usable four-block full-plane `celiso` assembly,
general parent/external-boundary generation beyond one example, predictable/
local-BV versions of the projected compensator, and the full E1/DLR, bracket,
tightness and three-part QIP conclusions.
