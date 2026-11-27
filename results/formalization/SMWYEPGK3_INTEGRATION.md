# `smwyepgk3`: mean-cell interfaces, phase N4, parents and diagonal compensators

## Verified scope

All four submissions were reviewed mathematically and replayed independently.
Their nine source/client modules and four canonical audit files are integrated.
The 1275-module dependency-aware build and the complete 836-audit registry
passed. The registry reports **21,640 permitted axiom groups** and **343
axiom-free declarations**, with only the three permitted logical axioms and no
forbidden markers.

The principal targets `qip`, full O1, `MainMomentStatement` and `thm:main`
remain unproved. None of the following conditional or finite fragments supplies
the intended full-plane DLR/statistical package, changing-cell response,
continuous bracket limit or tightness.

## Four-block mean-cell assembly and the strong-band obstruction

Source/client: `SquareIce/Components/NativeMeanCellAssembly[Client].lean`.
Audit: `NativeMeanCellAssemblyAudit.lean` (16 declarations).

The literal coordinates `(p₀,p₁,q₀,q₁)` index the actual four-representative
response matrix and the explicit target diagonal matrix. All three symmetries
(reflection, transposition and `SquareIce.reverse`) and all-P,Q
`OrbitYoungIntegrable` refer to one measure and band. The assembly derives
matrix symmetry, the reversal cancellation of both mixed blocks, the previously
proved Young product `ab≥1`, positivity of the inverse-flux coefficient,
`d≥0`, `sbar≥ν` and the exact pp/qq diagonal form. Nothing adds scalarity,
zero mixed blocks or a positive defect as a hypothesis.

The source also makes the carrier-level applicability obstruction explicit.
`InfiniteComponentWitness` supplies an environment with an infinite physical
complement for any marked seed. The strong band's all-environment finiteness
therefore forces every index type empty:

- `actualBand_index_isEmpty : IsEmpty ι`;
- `no_unit_actualBandData : IsEmpty (ActualBandData Unit)`;
- `actualBand_value_zero B x ω = 0` for all x and environments;
- all-P,Q strong-band coarse integrability follows from the zero-stream
  constant-cell computation.

Thus the strong matrix theorem cannot be a nonvacuous physical `celiso` proof.
The explicit empty-band finite-torus client checks all zero off-diagonal
coordinates and `a=ν>0`, `b=ν⁻¹>0`, `d=0`, `sbar=ν`. This demonstrates the
correct normalization, not nonempty physical applicability. Future cell work
must use a suitably proved AE/local carrier and its own coarse-integrability
argument; it must not replace these with the strong object.

## Weighted phase-augmented N4 budget

Source/client:
`SquareIce/InfiniteVolume/NativePhaseN4DyadicBudget[Client].lean`.
Audit: `NativePhaseN4DyadicBudgetAudit.lean` (26 declarations).

The new phase N4 amplitude is the sum of the three literal `Environment ×
Phase` L4 omitted-face norms with unit stream weights. The separate N2 datum
weights are not inserted into it. Its exact expansion is the sum of the south/
west/other-axis/diagonal native tails, hence

```text
phaseCelmass2N4 ≤ 3 * (2 * nativeShiftedTailBound4 E.beta N).
```

The tail factor two is the proved two-origin phase-anchor cost. Every anchored
tail is an actual L4 residual, not the existing scalar N4 hypothesis under a
new name.

For the scalar amplitude `Kβ`, the doubled quantity is inserted into the
existing scalar dyadic proof before squaring. The resulting exact budget is

```text
phaseNativeFourthBudgetConstant ν β
  = (9216 / ν) * Kβ²
  = 4 * nativeFourthBudgetConstant ν β.
```

No unfounded `4 * 2304` assertion is used: the 9216 normalization is computed
in Lean and tested at zero, nonzero scales and the sharp β=26,N=0 endpoint.
For positive ν,r, `1≤s`, `0≤d`, the selected common dyadic index discharges
both the fourth scale and the earlier N2 scale, using the same phase field and
the same dictionary. Unit-datum N2 has constant `160F`, while phase N4 uses
`9216/ν*K²`, with β>18 and actual arm/radius inputs explicitly retained.

The resulting coefficient is not identified with legacy scalar `celmass2N4`
or the old `Celmass2LocalStatistics` consumer. An augmented
covariance/dual-residual dictionary of the intended stream operator is still
needed. There is no nonzero phase-tail lower bound, reduction of the transport
constant, changing-cell scalar response or QIP conclusion here.

## General finite immediate parents and a three-layer geometry

Sources/clients: `SquareIce/Components/FiniteParentExternalBoundary.lean`,
`FiniteParentExternalBoundaryTriple.lean` and
`FiniteParentExternalBoundaryClient.lean`.
Audit: `FiniteParentExternalBoundaryAudit.lean` (72 declarations).

`NestingAlternationInputAt` requires only total nesting of the active interiors
at one selected face and sign reversal for genuine consecutive entries. It is
a selected-face restriction obtained from any existing `DKKLMInput`, not a
definition of desired parentage. A linear order on the finite active set by
interior inclusion then gives innermost-to-outermost enumeration.

The next enumerated element is the immediate parent of the preceding entry,
but only by proof: ascending order gives strict interior inclusion, successor
indices give no
active component between, and uniqueness follows from nonexistence of both
strict intermediates. Local sign alternation then reverses the actual exterior
sign. Minimal and successor-index identities cover next children and parent
chains. Disconnected raw unions do not get rebranded as source-simple parents.

`SourceSimpleFiniteGeometry` retains actual seeds, finite complement
components, actual signed agreement circuits, native primitives/fills and the
corresponding genuine Jordan bounded interiors. All four sign-orientation
reconstruction formulas are available. In particular the two normalized forms
retain the `χ(z)-χ(0)` gauge, including the opposite-orientation case. Fixed
finite circuits are arrow-cylinder measurable by finite height persistence.

The new radius-two external circuit joins the existing radius-four/six ones.
Strict genuine Jordan-interior nesting is derived by winding computations,
convex diamond containment and outward-ray exclusion. At one common face, all
three actual primitives are nonzero and all three Jordan interiors contain the
point, so immediate parents at positions 0 and 1 are exactly positions 1 and 2.
The three actual physical components are pairwise disjoint and their signs are
`-1,+1,-1`.

The literal environment of `NestedTent.height` realizes the nonempty,
measurable three-circuit condition. Computations preserve the opposite-spin
oriented potential values 2,1,0, raw origin difference 4, normalized origin
difference 0, and outside normalized difference -4.

This is finite source-simple parent machinery with a genuine new three-layer
client. It is not an infinite-plane parent AE intersection, global E4
certificate, generalized DLR transmission, strict-fill field or probabilistic
sector/response theorem.

## Diagonal projected occupation: order and regular version

Source/client:
`SquareIce/Probability/CorrectedNaturalDiagonalProjectedOccupationOrder[Client].lean`.
Audit: `DiagonalProjectedOccupationOrderAudit.lean` (20 declarations).

For the diagonal physical occupation `O(t)`, commuting real embedding with
conditional expectation gives the diagonal Hermitian projection as the real
conditional mean. Every deterministic diagonal projection is AE real and
nonnegative; its actual mean agrees with E[O(t)], is nondecreasing in t, and
inherits the energy cap. Ordered conditional diagonal increments are the
complex embedding of `E[‖ΔX_i‖²|N_s]`, hence AE real and nonnegative. These
are not pointwise ordering claims for arbitrary separately selected
conditional-expectation representatives.

The regular candidate is the exact complex embedding of the literal real
physical occupation. It has every-fibre continuity, local bounded variation,
zero initial value and monotone underlying real paths. Its integrability holds
at every fixed time. Under the retained native reconstruction `R` and null
visibility `hnull`, it is jointly strongly predictable for the actual
corrected-natural filtration and is a fixed-time version of the projected
occupation. The diagonal Hermitian square minus this common process is a
genuine joint-natural martingale.

The zero-imaginary-mean and strictly positive time-one mean are computed on
the native nonzero-drift (`+1,-1`) diagonal model. The initial no-arrival
stratum has positive actual quenched mass and occupation one there, so its
support has positive measure and the positive-integrability theorem applies.

Missing: reconstruction/null visibility for the intended physical model,
off-diagonal/accelerated bracket versions, every-scale normalized convergence,
and all-time indistinguishability of arbitrary raw projected versions. No full
Whitt covariation or QIP statement is inferred.

## Verification and integration

Each member's `reproduce.sh` passed fresh: direct source/client checks, full
canonical axioms, complete-root aggregate compatibility and unchanged root
hashes. Quantitative audit sizes are 16, 26, 72 and 20 declarations. The
combined build reported `Built 1275 local SquareIce/Carleson/JordanPick
modules (using the verified local cache where eligible).`

Commands for the global gate:

```bash
export TMPDIR="$PWD/.scratch/tmp"
python3 scripts/build_square_ice.py --incremental \
  > results/formalization/BUILD_1275_dependency_aware.log 2>&1
python3 scripts/verify_square_ice_additions.py --jobs 2 \
  > results/formalization/verification/run-1275.log 2>&1
```

This is a cache-assisted full check, not a claim of rebuilding every external
dependency from scratch. Exact source and audit hashes are in
`SMWYEPGK3_INTEGRATION.sha256`. Member packages and reproduction diagnostics
remain under `.ultramath/smwyepgk3/`.

The remaining gaps are now sharply defined: AE mean-cell band
well-posedness/invariance; the augmented physical covariance/dual-residual
bridge consuming the new N2/N4 bounds; actual E1/raw torus/same-law positive
sector data; global E4 and DLR; intended-model R,hnull; all-axis normalized
bracket estimates; maximal-path tightness; and the three-part QIP conclusion.
