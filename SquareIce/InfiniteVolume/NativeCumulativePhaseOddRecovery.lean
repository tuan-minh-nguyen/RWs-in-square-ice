/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCumulativePhaseFourier

/-!
# Direct phase-zero physical increments and their odd residual

The legacy phase-to-scalar bridge requires a fully covariant finite-range field
and four face agreements. This module constructs the literal phase-zero
height-minus-cutoff increments directly as bounded observables, without either
requirement. It proves their exact mean/odd-channel decomposition and their
second- and fourth-moment comparisons with the honest augmented increments.

These direct observables are not asserted to be `omittedNegYFace` (or its two
analogues) of a stationary cutoff stream: that stronger statement would again
require scalar covariance. Consequently the moment bounds below do not by
themselves instantiate the old `celmass2N2xi`, `celmass2N4`, or a response.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget

local instance phaseOddRecoveryFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

noncomputable section

/-- The literal phase-zero field increment as a bounded stationary observable.
No covariance of the unphased field is used or claimed. -/
noncomputable def phaseZeroIncrementFace (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (x : Lattice) : StreamBoundedFace D where
  toFun ω := F.toFun 0 ω x - F.toFun 0 ω 0
  measurable_toFun := (F.measurable_toFun 0 x).sub (F.measurable_toFun 0 0)
  bound := 2 * F.bound
  norm_le ω := by
    calc
      ‖F.toFun 0 ω x - F.toFun 0 ω 0‖ ≤
          ‖F.toFun 0 ω x‖ + ‖F.toFun 0 ω 0‖ := norm_sub_le _ _
      _ ≤ F.bound + F.bound := add_le_add (F.norm_le 0 ω x) (F.norm_le 0 ω 0)
      _ = 2 * F.bound := by ring

@[simp] theorem phaseZeroIncrementFace_complex (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (x : Lattice) (ω : Environment) :
    (phaseZeroIncrementFace D F x).complex ω =
      ((F.toFun 0 ω x - F.toFun 0 ω 0 : ℝ) : ℂ) := rfl

/-- The gradient of the odd channel, with the same sign as
`oddChannelIncrement`. The physical height cancels in this observable. -/
noncomputable def phaseOddResidualFace (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (x : Lattice) : StreamBoundedFace D where
  toFun ω := -((phaseOddField F).toFun ω x - (phaseOddField F).toFun ω 0)
  measurable_toFun :=
    ((phaseOddField F).measurable_toFun x |>.sub ((phaseOddField F).measurable_toFun 0)).neg
  bound := 2 * (phaseOddField F).bound
  norm_le ω := by
    rw [norm_neg]
    calc
      ‖(phaseOddField F).toFun ω x - (phaseOddField F).toFun ω 0‖ ≤
          ‖(phaseOddField F).toFun ω x‖ + ‖(phaseOddField F).toFun ω 0‖ :=
        norm_sub_le _ _
      _ ≤ (phaseOddField F).bound + (phaseOddField F).bound :=
        add_le_add ((phaseOddField F).norm_le ω x) ((phaseOddField F).norm_le ω 0)
      _ = 2 * (phaseOddField F).bound := by ring

@[simp] theorem phaseOddResidualFace_complex (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (x : Lattice) (ω : Environment) :
    (phaseOddResidualFace D F x).complex ω = oddChannelIncrement F x ω := by
  simp only [phaseOddResidualFace, StreamBoundedFace.complex, oddChannelIncrement]
  push_cast
  rfl

/-- Direct literal south omitted increment for phase zero. -/
noncomputable def phaseZeroDirectNegYFace (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) : StreamBoundedFace D :=
  streamFaceSub D (fullHeightNegYFace D) (phaseZeroIncrementFace D F (-step 1))

/-- Direct literal west omitted increment for phase zero. -/
noncomputable def phaseZeroDirectNegXFace (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) : StreamBoundedFace D :=
  streamFaceSub D (fullHeightNegXFace D) (phaseZeroIncrementFace D F (-step 0))

/-- Direct literal diagonal omitted increment for phase zero. -/
noncomputable def phaseZeroDirectNegDiagonalFace (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) : StreamBoundedFace D :=
  streamFaceSub D (fullHeightNegDiagonalFace D)
    (phaseZeroIncrementFace D F (-(step 0 + step 1)))

@[simp] theorem phaseZeroDirectNegYFace_complex (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (phaseZeroDirectNegYFace D F).complex ω =
      phaseOmittedIncrement F (-step 1) (ω, 0) := by
  rw [phaseZeroDirectNegYFace, streamFaceSub_complex,
    phaseZeroIncrementFace_complex, fullHeightNegYFace_eq_height]
  simp only [phaseOmittedIncrement, normalizedHeight_zero]
  push_cast
  ring

@[simp] theorem phaseZeroDirectNegXFace_complex (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (phaseZeroDirectNegXFace D F).complex ω =
      phaseOmittedIncrement F (-step 0) (ω, 0) := by
  rw [phaseZeroDirectNegXFace, streamFaceSub_complex,
    phaseZeroIncrementFace_complex, fullHeightNegXFace_eq_height]
  simp only [phaseOmittedIncrement, normalizedHeight_zero]
  push_cast
  ring

@[simp] theorem phaseZeroDirectNegDiagonalFace_complex (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (phaseZeroDirectNegDiagonalFace D F).complex ω =
      phaseOmittedIncrement F (-(step 0 + step 1)) (ω, 0) := by
  rw [phaseZeroDirectNegDiagonalFace, streamFaceSub_complex,
    phaseZeroIncrementFace_complex, fullHeightNegDiagonalFace_eq_height]
  simp only [phaseOmittedIncrement, normalizedHeight_zero]
  push_cast
  ring

/-- At every face the direct physical phase-zero increment is exactly the
scalar-mean omitted increment plus the odd residual. -/
theorem phaseZeroDirectNegYFace_eq_mean_add_odd (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (phaseZeroDirectNegYFace D F).complex ω =
      (omittedNegYFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).complex ω +
      (phaseOddResidualFace D F (-step 1)).complex ω := by
  rw [phaseZeroDirectNegYFace_complex, omittedNegY_phaseMean_average,
    phaseOddResidualFace_complex, oddChannelIncrement_eq_half_sub]
  ring

theorem phaseZeroDirectNegXFace_eq_mean_add_odd (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (phaseZeroDirectNegXFace D F).complex ω =
      (omittedNegXFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).complex ω +
      (phaseOddResidualFace D F (-step 0)).complex ω := by
  rw [phaseZeroDirectNegXFace_complex, omittedNegX_phaseMean_average,
    phaseOddResidualFace_complex, oddChannelIncrement_eq_half_sub]
  ring

theorem phaseZeroDirectNegDiagonalFace_eq_mean_add_odd (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (ω : Environment) :
    (phaseZeroDirectNegDiagonalFace D F).complex ω =
      (omittedNegDiagonalFace D
        (StationaryModel.boundedCutoffFace (phaseMeanField F))).complex ω +
      (phaseOddResidualFace D F (-(step 0 + step 1))).complex ω := by
  rw [phaseZeroDirectNegDiagonalFace_complex, omittedNegDiagonal_phaseMean_average,
    phaseOddResidualFace_complex, oddChannelIncrement_eq_half_sub]
  ring

/-- Generic direct phase-zero second-moment comparison. No finite-range field
or face-agreement structure appears. -/
theorem phaseZeroDirect_two_moment_le (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p)
    (χ : StreamBoundedFace D)
    (hχ : ∀ ω, χ.complex ω = phaseOmittedIncrement F x (ω, 0)) :
    ‖χ.toLp 2‖ ^ 2 ≤
      2 * ‖phaseOmittedIncrementLp D E hradius hβ N F p hgradient‖ ^ 2 := by
  exact scalar_toLp_two_moment_le_phaseOmittedIncrementLp
    D E hradius hβ N F p hgradient χ (ae_of_all _ fun ω => (hχ ω).symm)

/-- Generic direct phase-zero fourth-moment comparison. -/
theorem phaseZeroDirect_four_moment_le (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p)
    (χ : StreamBoundedFace D)
    (hχ : ∀ ω, χ.complex ω = phaseOmittedIncrement F x (ω, 0)) :
    ‖χ.toLp 4‖ ^ 4 ≤
      2 * ‖phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient‖ ^ 4 := by
  exact scalar_toLp_four_moment_le_phaseOmittedIncrementLp4
    D E hradius hβ N F p hgradient χ (ae_of_all _ fun ω => (hχ ω).symm)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery


namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

noncomputable section

/-- The uniform two-phase half-difference is also an exact second-moment
contraction. This estimates the omitted mean-to-unphased residual, rather than
assuming that it vanishes. -/
theorem phaseOdd_moment_two_le (D : StationaryModel)
    (v₀ : Lp ℂ 2 D.π) (v : Lp ℂ 2 (law D))
    (hodd : ∀ᵐ ω ∂D.π, v₀ ω = (v (ω, 0) - v (ω, 1)) / 2) :
    ‖v₀‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let f : Ω → ℝ := fun a => ‖v a‖ ^ 2
  have hf : Integrable f (law D) :=
    (Lp.memLp v).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hf₀ : Integrable (fun ω => ‖v₀ ω‖ ^ 2) D.π :=
    (Lp.memLp v₀).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hpoint : (fun ω => ‖v₀ ω‖ ^ 2) ≤ᵐ[D.π]
      fun ω => ∫ σ, f (ω, σ) ∂phaseLaw := by
    filter_upwards [hodd] with ω hω
    rw [integral_phaseLaw_eq_sector_average]
    change ‖v₀ ω‖ ^ 2 ≤ (‖v (ω, 0)‖ ^ 2 + ‖v (ω, 1)‖ ^ 2) / 2
    rw [hω]
    simpa only [sub_eq_add_neg, norm_neg] using
      norm_phaseAverage_sq_le (v (ω, 0)) (-v (ω, 1))
  calc
    ‖v₀‖ ^ 2 = ∫ ω, ‖v₀ ω‖ ^ 2 ∂D.π := norm_Lp_two v₀
    _ ≤ ∫ ω, ∫ σ, f (ω, σ) ∂phaseLaw ∂D.π :=
      integral_mono_ae hf₀ hf.integral_prod_left hpoint
    _ = ∫ a, f a ∂law D := (integral_prod f hf).symm
    _ = ‖v‖ ^ 2 := (norm_Lp_two v).symm

/-- Fourth-moment contraction of the same odd channel. -/
theorem phaseOdd_moment_four_le (D : StationaryModel)
    (v₀ : Lp ℂ 4 D.π) (v : Lp ℂ 4 (law D))
    (hodd : ∀ᵐ ω ∂D.π, v₀ ω = (v (ω, 0) - v (ω, 1)) / 2) :
    ‖v₀‖ ^ 4 ≤ ‖v‖ ^ 4 := by
  let f : Ω → ℝ := fun a => ‖v a‖ ^ 4
  have hf : Integrable f (law D) :=
    (Lp.memLp v).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hf₀ : Integrable (fun ω => ‖v₀ ω‖ ^ 4) D.π :=
    (Lp.memLp v₀).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hpoint : (fun ω => ‖v₀ ω‖ ^ 4) ≤ᵐ[D.π]
      fun ω => ∫ σ, f (ω, σ) ∂phaseLaw := by
    filter_upwards [hodd] with ω hω
    rw [integral_phaseLaw_eq_sector_average]
    change ‖v₀ ω‖ ^ 4 ≤ (‖v (ω, 0)‖ ^ 4 + ‖v (ω, 1)‖ ^ 4) / 2
    rw [hω]
    simpa only [sub_eq_add_neg, norm_neg] using
      norm_phaseAverage_pow_four_le (v (ω, 0)) (-v (ω, 1))
  calc
    ‖v₀‖ ^ 4 = ∫ ω, ‖v₀ ω‖ ^ 4 ∂D.π := norm_Lp_four v₀
    _ ≤ ∫ ω, ∫ σ, f (ω, σ) ∂phaseLaw ∂D.π :=
      integral_mono_ae hf₀ hf.integral_prod_left hpoint
    _ = ∫ a, f a ∂law D := (integral_prod f hf).symm
    _ = ‖v‖ ^ 4 := (norm_Lp_four v).symm

/-- The odd residual at any represented face has second moment no larger than
the full augmented omitted increment. -/
theorem phaseOddResidual_two_moment_le (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    ‖(phaseOddResidualFace D F x).toLp 2‖ ^ 2 ≤
      ‖phaseOmittedIncrementLp D E hradius hβ N F p hgradient‖ ^ 2 := by
  apply phaseOdd_moment_two_le D
  filter_upwards [ae_phaseZero_of_ae D
      (coeFn_phaseOmittedIncrementLp D E hradius hβ N F p hgradient),
    ae_phaseOne_of_ae D
      (coeFn_phaseOmittedIncrementLp D E hradius hβ N F p hgradient),
    (phaseOddResidualFace D F x).coeFn_toLp 2] with ω hzero hone hodd
  rw [hodd, phaseOddResidualFace_complex, oddChannelIncrement_eq_half_sub,
    hzero, hone]

/-- The corresponding fourth-moment residual bound. -/
theorem phaseOddResidual_four_moment_le (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    ‖(phaseOddResidualFace D F x).toLp 4‖ ^ 4 ≤
      ‖phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient‖ ^ 4 := by
  apply phaseOdd_moment_four_le D
  filter_upwards [ae_phaseZero_of_ae D
      (coeFn_phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient),
    ae_phaseOne_of_ae D
      (coeFn_phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient),
    (phaseOddResidualFace D F x).coeFn_toLp 4] with ω hzero hone hodd
  rw [hodd, phaseOddResidualFace_complex, oddChannelIncrement_eq_half_sub,
    hzero, hone]

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery


namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

noncomputable section

/-- The sharp norm form of the direct second-moment sector comparison. -/
theorem phaseZeroDirect_two_le_sqrt_two (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p)
    (χ : StreamBoundedFace D)
    (hχ : ∀ ω, χ.complex ω = phaseOmittedIncrement F x (ω, 0)) :
    ‖χ.toLp 2‖ ≤ Real.sqrt 2 *
      ‖phaseOmittedIncrementLp D E hradius hβ N F p hgradient‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact phaseZeroDirect_two_moment_le D E hradius hβ N F p hgradient χ hχ

/-- All three literal direct phase-zero observables have the sharp sector
`L²` comparison, without a scalar promoter. -/
theorem phaseZeroDirect_threeFace_two_le_sqrt_two (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    ‖(phaseZeroDirectNegYFace D F).toLp 2‖ ≤
        Real.sqrt 2 * ‖phaseOmittedNegYLp D E hradius hβ N F C‖ ∧
    ‖(phaseZeroDirectNegXFace D F).toLp 2‖ ≤
        Real.sqrt 2 * ‖phaseOmittedNegXLp D E hradius hβ N F C‖ ∧
    ‖(phaseZeroDirectNegDiagonalFace D F).toLp 2‖ ≤
        Real.sqrt 2 * ‖phaseOmittedNegDiagonalLp D E hradius hβ N F C‖ := by
  exact ⟨phaseZeroDirect_two_le_sqrt_two D E hradius hβ N F C.negYPath
      C.negY_gradient (phaseZeroDirectNegYFace D F)
      (phaseZeroDirectNegYFace_complex D F),
    phaseZeroDirect_two_le_sqrt_two D E hradius hβ N F C.negXPath
      C.negX_gradient (phaseZeroDirectNegXFace D F)
      (phaseZeroDirectNegXFace_complex D F),
    phaseZeroDirect_two_le_sqrt_two D E hradius hβ N F C.negDiagonalPath
      C.negDiagonal_gradient (phaseZeroDirectNegDiagonalFace D F)
      (phaseZeroDirectNegDiagonalFace_complex D F)⟩

/-- The three direct fourth moments are bounded by twice their augmented
counterparts, again with no face-agreement premise. -/
theorem phaseZeroDirect_threeFace_four_moment_le (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    ‖(phaseZeroDirectNegYFace D F).toLp 4‖ ^ 4 ≤
        2 * ‖phaseOmittedNegYLp4 D E hradius hβ N F C‖ ^ 4 ∧
    ‖(phaseZeroDirectNegXFace D F).toLp 4‖ ^ 4 ≤
        2 * ‖phaseOmittedNegXLp4 D E hradius hβ N F C‖ ^ 4 ∧
    ‖(phaseZeroDirectNegDiagonalFace D F).toLp 4‖ ^ 4 ≤
        2 * ‖phaseOmittedNegDiagonalLp4 D E hradius hβ N F C‖ ^ 4 := by
  exact ⟨phaseZeroDirect_four_moment_le D E hradius hβ N F C.negYPath
      C.negY_gradient (phaseZeroDirectNegYFace D F)
      (phaseZeroDirectNegYFace_complex D F),
    phaseZeroDirect_four_moment_le D E hradius hβ N F C.negXPath
      C.negX_gradient (phaseZeroDirectNegXFace D F)
      (phaseZeroDirectNegXFace_complex D F),
    phaseZeroDirect_four_moment_le D E hradius hβ N F C.negDiagonalPath
      C.negDiagonal_gradient (phaseZeroDirectNegDiagonalFace D F)
      (phaseZeroDirectNegDiagonalFace_complex D F)⟩

/-- The direct south observable is literally the full height minus the
original unphased cumulative increment. -/
theorem cumulative_phaseZeroDirectNegY_eq_unphased (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) :
    (phaseZeroDirectNegYFace D (cumulativeNormalizedPhaseField D hfinite N)).complex ω =
      (((normalizedHeight ω (-step 1) - normalizedHeight ω 0 : ℤ) : ℝ) : ℂ) -
        (((cumulativeUnphasedFaceField D hfinite N).toFun ω (-step 1) -
          (cumulativeUnphasedFaceField D hfinite N).toFun ω 0 : ℝ) : ℂ) := by
  rw [phaseZeroDirectNegYFace_complex]
  simp only [phaseOmittedIncrement, cumulativeNormalizedPhaseField_zero_eq_unphased]

/-- The direct west observable is likewise the original unphased physical
increment, not the scalar mean or the parity-selected representative. -/
theorem cumulative_phaseZeroDirectNegX_eq_unphased (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) :
    (phaseZeroDirectNegXFace D (cumulativeNormalizedPhaseField D hfinite N)).complex ω =
      (((normalizedHeight ω (-step 0) - normalizedHeight ω 0 : ℤ) : ℝ) : ℂ) -
        (((cumulativeUnphasedFaceField D hfinite N).toFun ω (-step 0) -
          (cumulativeUnphasedFaceField D hfinite N).toFun ω 0 : ℝ) : ℂ) := by
  rw [phaseZeroDirectNegXFace_complex]
  simp only [phaseOmittedIncrement, cumulativeNormalizedPhaseField_zero_eq_unphased]

/-- The direct diagonal observable retains exactly the same unphased gauge at
both endpoints. -/
theorem cumulative_phaseZeroDirectNegDiagonal_eq_unphased (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (ω : Environment) :
    (phaseZeroDirectNegDiagonalFace D
      (cumulativeNormalizedPhaseField D hfinite N)).complex ω =
      (((normalizedHeight ω (-(step 0 + step 1)) - normalizedHeight ω 0 : ℤ) : ℝ) : ℂ) -
        (((cumulativeUnphasedFaceField D hfinite N).toFun ω (-(step 0 + step 1)) -
          (cumulativeUnphasedFaceField D hfinite N).toFun ω 0 : ℝ) : ℂ) := by
  rw [phaseZeroDirectNegDiagonalFace_complex]
  simp only [phaseOmittedIncrement, cumulativeNormalizedPhaseField_zero_eq_unphased]

/-- Canonical native cumulative specialization of the three direct `L²`
bounds. The dictionary and all radius hypotheses are the existing ones. -/
theorem cumulative_phaseZeroDirect_threeFace_two_le_sqrt_two
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    ‖(phaseZeroDirectNegYFace D (cumulativeNormalizedPhaseField D hfinite N)).toLp 2‖ ≤
        Real.sqrt 2 * ‖phaseOmittedNegYLp D E hradius hβ N
          (cumulativeNormalizedPhaseField D hfinite N)
          (nativePhaseCumulativeCutoffDictionary D hfinite N)‖ ∧
    ‖(phaseZeroDirectNegXFace D (cumulativeNormalizedPhaseField D hfinite N)).toLp 2‖ ≤
        Real.sqrt 2 * ‖phaseOmittedNegXLp D E hradius hβ N
          (cumulativeNormalizedPhaseField D hfinite N)
          (nativePhaseCumulativeCutoffDictionary D hfinite N)‖ ∧
    ‖(phaseZeroDirectNegDiagonalFace D
        (cumulativeNormalizedPhaseField D hfinite N)).toLp 2‖ ≤
        Real.sqrt 2 * ‖phaseOmittedNegDiagonalLp D E hradius hβ N
          (cumulativeNormalizedPhaseField D hfinite N)
          (nativePhaseCumulativeCutoffDictionary D hfinite N)‖ := by
  exact phaseZeroDirect_threeFace_two_le_sqrt_two D E hradius hβ N
    (cumulativeNormalizedPhaseField D hfinite N)
    (nativePhaseCumulativeCutoffDictionary D hfinite N)

/-- Canonical native cumulative specialization in fourth moment. -/
theorem cumulative_phaseZeroDirect_threeFace_four_moment_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    ‖(phaseZeroDirectNegYFace D (cumulativeNormalizedPhaseField D hfinite N)).toLp 4‖ ^ 4 ≤
        2 * ‖phaseOmittedNegYLp4 D E hradius hβ N
          (cumulativeNormalizedPhaseField D hfinite N)
          (nativePhaseCumulativeCutoffDictionary D hfinite N)‖ ^ 4 ∧
    ‖(phaseZeroDirectNegXFace D (cumulativeNormalizedPhaseField D hfinite N)).toLp 4‖ ^ 4 ≤
        2 * ‖phaseOmittedNegXLp4 D E hradius hβ N
          (cumulativeNormalizedPhaseField D hfinite N)
          (nativePhaseCumulativeCutoffDictionary D hfinite N)‖ ^ 4 ∧
    ‖(phaseZeroDirectNegDiagonalFace D
        (cumulativeNormalizedPhaseField D hfinite N)).toLp 4‖ ^ 4 ≤
        2 * ‖phaseOmittedNegDiagonalLp4 D E hradius hβ N
          (cumulativeNormalizedPhaseField D hfinite N)
          (nativePhaseCumulativeCutoffDictionary D hfinite N)‖ ^ 4 := by
  exact phaseZeroDirect_threeFace_four_moment_le D E hradius hβ N
    (cumulativeNormalizedPhaseField D hfinite N)
    (nativePhaseCumulativeCutoffDictionary D hfinite N)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery


namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

noncomputable section

/-- The same weighted three-face amplitude as `phaseCelmass2N2xi`, but formed
from the direct physical phase-zero observables. This is deliberately not
named or identified as the covariance-dependent `celmass2N2xi`. -/
noncomputable def phaseZeroDirectN2xi (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (P : Datum2) : ℝ :=
  let xi := fun i => (WithLp.fst P).ofLp i
  |xi 0 + xi 1| *
      (‖(phaseZeroDirectNegYFace D F).toLp 2‖ +
        ‖(phaseZeroDirectNegXFace D F).toLp 2‖) +
    |xi 0 - xi 1| * ‖(phaseZeroDirectNegDiagonalFace D F).toLp 2‖

lemma phaseZeroDirectN2xi_nonneg (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) (P : Datum2) :
    0 ≤ phaseZeroDirectN2xi D F P := by
  unfold phaseZeroDirectN2xi
  dsimp only
  positivity

/-- Direct phase-zero three-face fourth amplitude. -/
noncomputable def phaseZeroDirectN4 (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) : ℝ :=
  ‖(phaseZeroDirectNegYFace D F).toLp 4‖ +
    ‖(phaseZeroDirectNegXFace D F).toLp 4‖ +
    ‖(phaseZeroDirectNegDiagonalFace D F).toLp 4‖

lemma phaseZeroDirectN4_nonneg (D : StationaryModel)
    (F : BoundedCovariantPhaseFaceField) : 0 ≤ phaseZeroDirectN4 D F := by
  unfold phaseZeroDirectN4
  apply add_nonneg
  · apply add_nonneg
    · exact norm_nonneg ((phaseZeroDirectNegYFace D F).toLp 4)
    · exact norm_nonneg ((phaseZeroDirectNegXFace D F).toLp 4)
  · exact norm_nonneg ((phaseZeroDirectNegDiagonalFace D F).toLp 4)

/-- The direct weighted three-face amplitude is bounded by `sqrt 2` times the
actual augmented coefficient. -/
theorem phaseZeroDirectN2xi_le_sqrt_two_phase (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) (P : Datum2) :
    phaseZeroDirectN2xi D F P ≤
      Real.sqrt 2 * phaseCelmass2N2xi D E hradius hβ N F C P := by
  obtain ⟨hy, hx, hd⟩ := phaseZeroDirect_threeFace_two_le_sqrt_two
    D E hradius hβ N F C
  unfold phaseZeroDirectN2xi phaseCelmass2N2xi
  dsimp only
  calc
    _ ≤ |(WithLp.fst P).ofLp 0 + (WithLp.fst P).ofLp 1| *
          (Real.sqrt 2 * ‖phaseOmittedNegYLp D E hradius hβ N F C‖ +
            Real.sqrt 2 * ‖phaseOmittedNegXLp D E hradius hβ N F C‖) +
        |(WithLp.fst P).ofLp 0 - (WithLp.fst P).ofLp 1| *
          (Real.sqrt 2 * ‖phaseOmittedNegDiagonalLp D E hradius hβ N F C‖) := by
      gcongr
    _ = _ := by ring

/-- The direct fourth amplitude has the conservative factor-two norm
comparison obtained from the exact fourth-moment sector bounds. -/
theorem phaseZeroDirectN4_le_two_phase (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseZeroDirectN4 D F ≤ 2 * phaseCelmass2N4 D E hradius hβ N F C := by
  obtain ⟨hy, hx, hd⟩ := phaseZeroDirect_threeFace_four_moment_le
    D E hradius hβ N F C
  have hy' : ‖(phaseZeroDirectNegYFace D F).toLp 4‖ ≤
      2 * ‖phaseOmittedNegYLp4 D E hradius hβ N F C‖ :=
    le_two_mul_of_pow_four_le_two_mul_pow_four
      (norm_nonneg ((phaseZeroDirectNegYFace D F).toLp 4))
      (norm_nonneg (phaseOmittedNegYLp4 D E hradius hβ N F C)) hy
  have hx' : ‖(phaseZeroDirectNegXFace D F).toLp 4‖ ≤
      2 * ‖phaseOmittedNegXLp4 D E hradius hβ N F C‖ :=
    le_two_mul_of_pow_four_le_two_mul_pow_four
      (norm_nonneg ((phaseZeroDirectNegXFace D F).toLp 4))
      (norm_nonneg (phaseOmittedNegXLp4 D E hradius hβ N F C)) hx
  have hd' : ‖(phaseZeroDirectNegDiagonalFace D F).toLp 4‖ ≤
      2 * ‖phaseOmittedNegDiagonalLp4 D E hradius hβ N F C‖ :=
    le_two_mul_of_pow_four_le_two_mul_pow_four
      (norm_nonneg ((phaseZeroDirectNegDiagonalFace D F).toLp 4))
      (norm_nonneg (phaseOmittedNegDiagonalLp4 D E hradius hβ N F C)) hd
  unfold phaseZeroDirectN4 phaseCelmass2N4
  linarith

/-- Transport any augmented `N2` budget to the direct physical amplitude with
exact factor two in the squared budget. -/
theorem phaseZeroDirect_hN2_of_phase_hN2 (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) (P : Datum2)
    {r s C2 T : ℝ}
    (hphase : 4 * (r * s * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2 ≤ C2 * T) :
    4 * (r * s * phaseZeroDirectN2xi D F P) ^ 2 ≤ 2 * (C2 * T) := by
  have hN := phaseZeroDirectN2xi_le_sqrt_two_phase D E hradius hβ N F C P
  have hP0 : 0 ≤ Real.sqrt 2 * phaseCelmass2N2xi D E hradius hβ N F C P :=
    mul_nonneg (Real.sqrt_nonneg _) (phaseCelmass2N2xi_nonneg D E hradius hβ N F C P)
  have hsquare : (phaseZeroDirectN2xi D F P) ^ 2 ≤
      (Real.sqrt 2 * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2 :=
    (sq_le_sq₀ (phaseZeroDirectN2xi_nonneg D F P) hP0).mpr hN
  calc
    4 * (r * s * phaseZeroDirectN2xi D F P) ^ 2 =
        4 * (r * s) ^ 2 * (phaseZeroDirectN2xi D F P) ^ 2 := by ring
    _ ≤ 4 * (r * s) ^ 2 *
        (Real.sqrt 2 * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsquare (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = 2 * (4 * (r * s * phaseCelmass2N2xi D E hradius hβ N F C P) ^ 2) := by
      have hs : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    _ ≤ 2 * (C2 * T) := mul_le_mul_of_nonneg_left hphase (by norm_num)

/-- Transport any augmented `N4` budget to the direct physical amplitude with
factor four in the squared budget. -/
theorem phaseZeroDirect_hN4_of_phase_hN4 (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    {ν r s B4 T : ℝ} (hν : 0 < ν)
    (hphase : (256 / ν) *
      (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 ≤ B4 * T) :
    (256 / ν) * (r * s * phaseZeroDirectN4 D F) ^ 2 ≤ 4 * (B4 * T) := by
  have hN := phaseZeroDirectN4_le_two_phase D E hradius hβ N F C
  have hP0 : 0 ≤ 2 * phaseCelmass2N4 D E hradius hβ N F C :=
    mul_nonneg (by norm_num) (phaseCelmass2N4_nonneg D E hradius hβ N F C)
  have hsquare : (phaseZeroDirectN4 D F) ^ 2 ≤
      (2 * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 :=
    (sq_le_sq₀ (phaseZeroDirectN4_nonneg D F) hP0).mpr hN
  have hc : 0 ≤ 256 / ν := div_nonneg (by norm_num) hν.le
  calc
    (256 / ν) * (r * s * phaseZeroDirectN4 D F) ^ 2 =
        (256 / ν) * (r * s) ^ 2 * (phaseZeroDirectN4 D F) ^ 2 := by ring
    _ ≤ (256 / ν) * (r * s) ^ 2 *
        (2 * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsquare
        (mul_nonneg hc (sq_nonneg _))
    _ = 4 * ((256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2) := by
      ring
    _ ≤ 4 * (B4 * T) := mul_le_mul_of_nonneg_left hphase (by norm_num)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery


namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge

noncomputable section

/-- In the old scalar-agreement regime the direct south observable is exactly
the legacy omitted south observable in every finite `Lᵖ`. -/
theorem phaseZeroDirectNegY_toLp_eq_legacy_of_agreement
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField)
    (A : PhaseZeroScalarFaceAgreement D G F) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (phaseZeroDirectNegYFace D F).toLp p =
      (omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp p := by
  apply Lp.ext
  filter_upwards [(phaseZeroDirectNegYFace D F).coeFn_toLp p,
    (omittedNegYFace D (StationaryModel.cutoffFace D G)).coeFn_toLp p,
    phaseOmittedIncrement_zero_eq_omittedNegY D G F A] with ω hdirect hlegacy hagree
  rw [hdirect, hlegacy, phaseZeroDirectNegYFace_complex, hagree]

/-- The same exact legacy compatibility at the west face. -/
theorem phaseZeroDirectNegX_toLp_eq_legacy_of_agreement
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField)
    (A : PhaseZeroScalarFaceAgreement D G F) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (phaseZeroDirectNegXFace D F).toLp p =
      (omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp p := by
  apply Lp.ext
  filter_upwards [(phaseZeroDirectNegXFace D F).coeFn_toLp p,
    (omittedNegXFace D (StationaryModel.cutoffFace D G)).coeFn_toLp p,
    phaseOmittedIncrement_zero_eq_omittedNegX D G F A] with ω hdirect hlegacy hagree
  rw [hdirect, hlegacy, phaseZeroDirectNegXFace_complex, hagree]

/-- The direct diagonal also reduces exactly to the old scalar observable
when the full agreement interface is supplied. -/
theorem phaseZeroDirectNegDiagonal_toLp_eq_legacy_of_agreement
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField)
    (A : PhaseZeroScalarFaceAgreement D G F) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (phaseZeroDirectNegDiagonalFace D F).toLp p =
      (omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp p := by
  apply Lp.ext
  filter_upwards [(phaseZeroDirectNegDiagonalFace D F).coeFn_toLp p,
    (omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).coeFn_toLp p,
    phaseOmittedIncrement_zero_eq_omittedNegDiagonal D G F A] with ω hdirect hlegacy hagree
  rw [hdirect, hlegacy, phaseZeroDirectNegDiagonalFace_complex, hagree]

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery
