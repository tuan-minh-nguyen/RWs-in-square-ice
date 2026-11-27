# `smwyhnisk`: bounded phase, finite-torus and cell/process mechanisms

## Verified integration checkpoint

The complete cache-assisted incremental gate passed for **1,291 local modules**
and **844 registered audits**. It reports **21,790 permitted axiom groups** and
**343 axiom-free declarations**. Only `propext`, `Classical.choice` and
`Quot.sound` occur in audited declarations. The additional scan found no
placeholder, forbidden declaration or `native_decide`. Evidence:
`BUILD_1291_dependency_aware.log` and `verification/run-1291.log`.
The root build retains two `unnecessarySimpa` linter warnings in the Hermitian
covariance module; they are not proof errors and do not alter its statements.
This is not a from-empty rebuild or a certificate that retained mathematical
hypotheses hold for the intended square-ice law.

All four submissions were read and independently replayed under bounded
scopes. Eight source/client modules and four audits are integrated. Their
axiom-report counts are 29, 24, 21 and 21; the full-signature counts are 29,
28, 16 and 21 respectively. The two nontrivial fourfold client declarations
are included in its 21 declaration audit and were not duplicated in the client
file. Source and audit hashes are in `SMWYHNISK_INTEGRATION.sha256`.

`qip`, full O1, `MainMomentStatement` and `thm:main` remain unproved. No result
below supplies the intended plane E1 law or discharges the full QIP.

## Phase-blind scalar promotion

`SquareIce/InfiniteVolume/PhaseZeroEvenExtension[Client].lean`;
`PhaseZeroEvenExtensionAudit.lean`.

For a fully covariant finite-range `G` satisfying the four phase-zero face
agreements, `ae_scalar_eq_phaseZero_of_faceAgreement` upgrades the origin and
one odd-face agreement to agreement with phase zero at every face. Covariance
then forces `ae_phaseOne_eq_phaseZero_of_faceAgreement`: both phase
representatives must agree almost everywhere on every face. Conversely,
phase blindness gives almost-everywhere full covariance of phase zero, but it
does not construct an exact finite-range scalar representative.

`ae_nativePhaseOne_eq_unphased_of_faceAgreement` specializes this necessary
condition to the literal `cumulativeNormalizedPhaseField`: a promoter would
force its phase-one representative to coincide with the unphased cumulative
field. This is a condition needed by the old scalar bridge, not a proof that
it holds for the actual cumulative field or for every cutoff.

The charged finite-orbit client instead constructs a genuine canonical even
extension and two-phase extension of the two normalized-band anchor values.
Phase zero is nonzero at the odd anchor on a positive-mass sample whereas phase
one there is zero. It consequently proves `no_finiteRangeScalarFaceAgreement`
for this particular constructed covariant field. It is not the all-odd-seed
cumulative field and is not an impossibility result for the intended plane law.
The conditional `640F` and `(36864/ν)K²` budgets stay conditional.

## Exact fixed-index flat-sector laws

`SquareIce/TorusLimit/NativeTwoTorusFlatSectorFloor[Client].lean`;
`NativeTwoTorusFlatSectorFloorAudit.lean`.

At index zero, centre-zero implies the literal east/north flat-pair certificate.
Exactly four of the six both-zero-winding configurations have it. The uniform
flat-family mass is `2/3` and every one of the four physical sign pairs has
unnormalized mass `1/6` and conditional mass `1/4`. Their total signed and
conditional masses are respectively `2/3` and one.

This is only the two-torus index-zero computation. It gives no eventual or
size-uniform flat-sector floor, no weak-limit positivity or large-torus
mixing/rectangle convergence, and no E1 or exterior-DLR input.

## Finite-stratum Hermitian covariance

`SquareIce/Components/HermitianComponentCovariance[Client].lean`;
`HermitianComponentCovarianceAudit.lean`.

Fair Hermitian products retain terms only when they share a physical component.
`expect_conditionalNormalizedBand_mul_conj_eq_unsignedCrossKernel` identifies
the expectation with the unsigned kernel, distinct dyadic bands have zero
covariance, and representatives in the same component are added before the
product is formed. `HeightEnsembleBridge.integral_conditioned_native_hermitianBand`
proves actual and resampled Bochner integrability on nonempty selected-field
fibres, not just an equality between formal integrals.

The actual nested two-component client gives zero mixed covariance with
nonzero inner and outer diagonal energies `4` and `9`; it is not a Gaussian or
deleted-walk test. Its native dyadic-band client includes the required
integrability. A positive-mass defect client with two distinct marks on one
physical component checks the same-component grouping without inventing
independent signs. These finite-stratum results say nothing about independence
of geometries, a common process covariation, a bracket limit or physical
response.

## Fourfold AE mean-cell assembly

`SquareIce/Components/AEFourfoldMeanCellAssembly[Client].lean`;
`AEFourfoldMeanCellAssemblyAudit.lean`.

`observableOrbitMean` explicitly averages the original, reflected, transposed
and reflected-then-transposed observables. Actual finite-range local observable
data discharge all fixed-cell and outer-offset integrability. Under separate
native reflection/transposition/reversal preservation hypotheses,
`phaseOrbitMean_celiso_package` gives scalar pp and qq blocks, zero qp/pq
blocks and the Young/zero-trial bounds

```text
1 ≤ a*b,  0 < b,  b ≤ ν⁻¹,  ν ≤ b⁻¹.
```

`transpose_phaseObservable_eq_phaseTransposedData` identifies the coordinate
transpose with its seed-mapped, phase-reanchored native version when the data
law is invariant.

The nonzero client uses `finiteOrbitSymmetricLaw`, a reversal-and-dihedral
augmentation of the genuine finite defect orbit. It constructs probability and
all three symmetries. Since the original law is a weight-`1/16` summand, its
known source moment `3/4` yields the lower bound `3/64` under the augmented
law. Other summands are left nonnegative, not assigned an unsupported moment.
This does not make the original anisotropic orbit transpose-invariant or
scalar. This is not E1, full changing-cell `celiso`, or a physical response.

## Next obligations

The intended native cumulative field at every needed scale remains to be
analysed; this wave's auxiliary finite-orbit obstruction does not settle it.
The intended E1/DLR model, raw torus/rectangle convergence, eventual uniform
flat-sector mass and winding-mixing data remain open. Full changing-cell
statistics and the augmented-to-legacy covariance/dual-residual response are
still missing. Intended-model reconstruction/null visibility, common
predictable local-BV covariation, normalized deterministic bracket,
tightness/corrector removal, terminal UI and the separate second-moment
assembly remain open. A solved four-direction board is evidence only for the
explicit fragments above.
