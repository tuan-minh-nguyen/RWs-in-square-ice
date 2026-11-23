# Wave 20: kernel identification, fixed-wiring FKG, and conditional cell residuals

## Main-theorem status

`thm:main` is not proved. In particular, the actual square-ice small-mass
logarithmic response bounds remain unproved. This wave supplies bounded
components, not a complete analytic or statistical assembly.

## Integrated additions

Sixteen new source modules extend the 160-module checkpoint.

### Massive kernels and multipliers

- `Analysis/ComplexJacobiAnger.lean` and
  `Analysis/MassiveWalkKernelIdentification.lean` prove the exact identification
  of `periodicKernel2 (massiveWalkPeriodicSymbol μ)` with the actual
  time-integrated Bessel-walk kernel. They use genuinely complex Laurent
  characteristics, absolute convergence, coefficient extraction, and an explicit
  joint integrability majorant for the time/period swaps. The Fourier-index map
  is `finTwoArrowEquiv ℤ` in the forward direction.
- `Analysis/BesselDerivativeRecurrence.lean` proves differentiation and
  recurrence formulas for the literal factorial-series modified Bessel
  functions. `Analysis/MassiveWalkHeatEquation.lean` proves the one- and
  two-dimensional discrete heat equations and
  `massiveWalkKernel_resolventEquation`.
- `Analysis/MassiveSecondFamilyB2A1Transference.lean` proves smoothness,
  fixed-mass Fourier-kernel summability, exact mass factors, and all-`Lp`
  convolution estimates for the literal `sqrt(μ) A_i/(μ+Λ)` and `b₂A₁/(μ+Λ)`
  symbols. Its all-`Lp` constants are mass-dependent and are not claimed to be
  uniform as `μ → 0`.
- `Analysis/SecondFamilyMultiplierL2Verified.lean` supplies the literal
  `ℓ²(ℤ²)` Fourier multiplier for `sqrt(μ) A₁/(μ+Λ)` with operator norm at most
  one, uniformly in mass. This is a symbol-operator statement, not an
  identification of the square-ice fields `u_i`, a proof of `lem:mult`, or an
  all-`Lp` uniform estimate.

The uniform all-`Lp` second-family kernel estimate and the separate literal
`b₂A₁` `64/μ` estimate are follow-up work, not consequences claimed here.

### Weighted absolute-height laws and fixed-wiring FKG

- `TorusLimit/GraphComponentSubmodular.lean` proves finite graph component-count
  submodularity. `RootedPositiveComponents.lean` decomposes non-root components
  into free positive components and isolated zeros.
- `TorusLimit/WeightedAbsoluteHeightExteriorComparison.lean` proves the general
  weighted two-fiber formulas, allowing an inserted component to touch the
  wired set. It retains all changing component counts and proves ordered
  component and numerical comparisons.
- `TorusLimit/AbsoluteProfileOuterLawThroughSumWeight.lean` proves the
  equal-support `1/2` branch, ordered one-site comparison, the two-profile
  classifier, weighted-profile conditional formulas, and the abstract ratio
  transfer through `sum_weight_class`.
- `TorusLimit/AbsoluteProfileRootedHolley.lean` and
  `TorusLimit/AbsoluteProfileGlobalFKG.lean` prove the literal `2^k` Holley
  condition and normalized FKG for the actual positively wired zero-winding
  environment. The main environment theorem is
  `SquareIce.TorusLimit.positiveBoundaryZeroWinding_abs_fkg_integral`.
  Common parity is essential: this is not an independent-sign argument.
- `TorusLimit/AbsoluteProfileCouplingInduction.lean` and
  `TorusLimit/AbsoluteProfileSquareIceInterface.lean` provide detailed-balance
  and ordered-coupling induction with explicit convergence/interface hypotheses.

The failing original `AbsoluteProfileOuterLaw.lean` and its stale `.olean` are
not integrated. In the follow-up `smwqrqb3i/m5` direction, the exact
`actual_conditionalMass_cases` statement has subsequently been proved and
independently accepted and integrated in the 182-module batch; see `WAVE21.md`. The repaired
argument normalizes the weighted numerator and denominator and uses the ratio
identity in the correct direction. Its scope remains the finite
positive-wired two-fibre law, not general `B_pos`/`B_sym` interval
conditioning, cross-law CBC, infinite-volume FKG, or spatial mixing.

### Cell residuals and winding sectors

- `Analysis/CellMassiveResidual.lean` proves the residual estimate
  `e + 2 sqrt(M δ) + δ`, a literal weighted-rectangle specialization, and the
  common-cell-scale and trial-residual gates to the existing discrete
  small-mass interpolation theorem. Its trial, energy, residual, Poincaré,
  gluing, omitted-stream and logarithmic-bracket hypotheses remain real
  premises. It is not an unconditional small-mass result.
- `TorusLimit/WindingSectorCardinalities.lean` proves exact finite winding-sector
  cardinality formulas, strict finite positivity, explicit nonuniform lower
  bounds, transposition symmetry, and reverse Bayes. It does not prove uniform
  liminf positivity, covariance decay, Gibbs uniqueness, or DKKLM mixing.

## Verification and provenance

The source packages came from the completed `smwqquwmr` directions, after
statement review and independent rebuilds. Graph/rooted files appear only once
in the integrated tree. The rejected source and failing upstream
`SecondFamilyMultiplierL2.lean` are excluded. The new integrated audits are:

- `MassiveSecondFamilyB2A1TransferenceAudit.lean`
- `SecondFamilyMultiplierL2VerifiedAudit.lean`
- `RescueCResidualAudit.lean`
- `ComplexJacobiAngerAudit.lean`
- `MassiveWalkHeatEquationAudit.lean`
- `CellMassiveResidualAudit.lean`
- `RescueBDependencyAudit.lean`
- `AbsoluteProfileOuterLawThroughSumWeightAudit.lean`
- `AbsoluteProfileGlobalAudit.lean`
- `WindingSectorCardinalitiesAudit.lean`

The complete integrated check passed: `Built 176 SquareIce modules` and
`Verified 81 audits and scanned 176 Lean source files` (175 source modules
plus the umbrella). Audited declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. See `BUILD_176.log` and
`verification/run.log`. No new external code was copied: these are
project-authored rescue modules, with the existing upstream ledger unchanged.

The active follow-up run `smwqrqb3i` addresses literal kernel bounds,
stationary tiled trials and residuals, remaining local profile branches,
`B_pos`/`B_sym`, and the two stream estimates. These are open work items, not
verified additions described by this ledger.
