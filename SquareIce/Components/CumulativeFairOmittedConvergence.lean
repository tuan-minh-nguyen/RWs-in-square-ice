/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairOmittedDual
import SquareIce.InfiniteVolume.NativePhaseAugmentedBoundedBridge
import SquareIce.InfiniteVolume.NativePhaseCumulativeN4Bridge
import SquareIce.InfiniteVolume.PhaseZeroScalarCoefficientBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Fair phase-mean omitted coefficients converge to zero

The base cutoff in `CumulativeFairOmittedDual` is itself a fair phase mean.
Its three full-minus-cutoff increments are consequently phase averages of the
literal augmented omitted increments.  This module proves those identities and
uses Jensen on the two-phase fibre to transfer the genuine native `L²` and `L⁴`
tail estimates.  No unphased fully covariant representative is manufactured.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.ComponentBandBridge.CumulativeFairOmittedConvergence

open SquareIce SquareIce.Environment Components InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryModel InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.ComponentBandBridge.CumulativeFairOmittedDual
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N4

noncomputable section

local instance fairConvergenceFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Jensen for an even power of the norm of a probability-fibre average. -/
theorem integral_norm_average_pow_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℂ) {n : ℕ}
    (hn : Even n) (hf : Integrable f μ)
    (hfn : Integrable (fun x => ‖f x‖ ^ n) μ) :
    ‖∫ x, f x ∂μ‖ ^ n ≤ ∫ x, ‖f x‖ ^ n ∂μ := by
  have hj : (∫ x, ‖f x‖ ∂μ) ^ n ≤ ∫ x, ‖f x‖ ^ n ∂μ :=
    hn.convexOn_pow.map_integral_le (continuousOn_pow n) isClosed_univ
      (ae_of_all _ fun x => Set.mem_univ ‖f x‖) hf.norm hfn
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_le_integral_norm f) n).trans hj

/-- Conditional phase averaging contracts the second moment. -/
theorem phaseAverage_norm_sq_le {D : StationaryModel}
    (v : Lp ℂ 2 D.π) (V : Lp ℂ 2 (law D))
    (havg : ∀ᵐ ω ∂D.π, v ω = ∫ σ, V (ω, σ) ∂phaseLaw) :
    ‖v‖ ^ 2 ≤ ‖V‖ ^ 2 := by
  rw [norm_Lp_two v, norm_Lp_two V]
  let f : Ω → ℝ := fun a => ‖V a‖ ^ 2
  have hf : Integrable f (law D) :=
    (Lp.memLp V).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hv : Integrable (fun ω => ‖v ω‖ ^ 2) D.π :=
    (Lp.memLp v).integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hpoint : (fun ω => ‖v ω‖ ^ 2) ≤ᵐ[D.π]
      fun ω => ∫ σ, f (ω, σ) ∂phaseLaw := by
    filter_upwards [havg, (Lp.memLp V).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) |>.prod_right_ae,
      hf.prod_right_ae] with ω hω hVω hfω
    rw [hω]
    exact integral_norm_average_pow_le phaseLaw (fun σ => V (ω, σ))
      ⟨1, by norm_num⟩ hVω hfω
  calc
    (∫ ω, ‖v ω‖ ^ 2 ∂D.π) ≤ ∫ ω, ∫ σ, f (ω, σ) ∂phaseLaw ∂D.π :=
      integral_mono_ae hv hf.integral_prod_left hpoint
    _ = ∫ a, f a ∂law D := (integral_prod f hf).symm

/-- Conditional phase averaging contracts the fourth moment. -/
theorem phaseAverage_norm_pow_four_le {D : StationaryModel}
    (v : Lp ℂ 4 D.π) (V : Lp ℂ 4 (law D))
    (havg : ∀ᵐ ω ∂D.π, v ω = ∫ σ, V (ω, σ) ∂phaseLaw) :
    ‖v‖ ^ 4 ≤ ‖V‖ ^ 4 := by
  rw [norm_Lp_four v, norm_Lp_four V]
  let f : Ω → ℝ := fun a => ‖V a‖ ^ 4
  have hf : Integrable f (law D) :=
    (Lp.memLp V).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hv : Integrable (fun ω => ‖v ω‖ ^ 4) D.π :=
    (Lp.memLp v).integrable_norm_pow (by norm_num : 4 ≠ 0)
  have hpoint : (fun ω => ‖v ω‖ ^ 4) ≤ᵐ[D.π]
      fun ω => ∫ σ, f (ω, σ) ∂phaseLaw := by
    filter_upwards [havg, (Lp.memLp V).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 4) |>.prod_right_ae,
      hf.prod_right_ae] with ω hω hVω hfω
    rw [hω]
    exact integral_norm_average_pow_le phaseLaw (fun σ => V (ω, σ))
      ⟨2, by norm_num⟩ hVω hfω
  calc
    (∫ ω, ‖v ω‖ ^ 4 ∂D.π) ≤ ∫ ω, ∫ σ, f (ω, σ) ∂phaseLaw ∂D.π :=
      integral_mono_ae hv hf.integral_prod_left hpoint
    _ = ∫ a, f a ∂law D := (integral_prod f hf).symm

/-- The fair negative-`y` omitted coefficient is the phase mean of the literal
augmented omitted increment. -/
theorem omittedNegYFace_fairCutoffFace_complex
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel)
    (ω : Environment) :
    (D.omittedNegYFace (fairCutoffFace G D)).complex ω =
      ∫ σ, augmentedOmittedIncrement G (-step 1) (ω, σ) ∂phaseLaw := by
  simp only [omittedNegYFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment]
  rw [fullHeightNegYFace_eq_height D ω]
  change (normalizedHeight ω (-step 1) : ℂ) -
    ((fairCutoffFaceValue G (translate (-step 1) ω) : ℂ) -
      (fairCutoffFaceValue G ω : ℂ)) = _
  rw [fairCutoffFaceValue_translate]
  simp only [fairCutoffFaceValue, augmentedOmittedIncrement,
    phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset Phase) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, normalizedHeight_zero]
  ring
/-- The fair negative-`x` omitted coefficient is the phase mean of the literal
augmented omitted increment. -/
theorem omittedNegXFace_fairCutoffFace_complex
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel)
    (ω : Environment) :
    (D.omittedNegXFace (fairCutoffFace G D)).complex ω =
      ∫ σ, augmentedOmittedIncrement G (-step 0) (ω, σ) ∂phaseLaw := by
  simp only [omittedNegXFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment]
  rw [fullHeightNegXFace_eq_height D ω]
  change (normalizedHeight ω (-step 0) : ℂ) -
    ((fairCutoffFaceValue G (translate (-step 0) ω) : ℂ) -
      (fairCutoffFaceValue G ω : ℂ)) = _
  rw [fairCutoffFaceValue_translate]
  simp only [fairCutoffFaceValue, augmentedOmittedIncrement,
    phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset Phase) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, normalizedHeight_zero]
  ring


/-- The fair negative-diagonal omitted coefficient is the phase mean of the literal
augmented omitted increment. -/
theorem omittedNegDiagonalFace_fairCutoffFace_complex
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel)
    (ω : Environment) :
    (D.omittedNegDiagonalFace (fairCutoffFace G D)).complex ω =
      ∫ σ, augmentedOmittedIncrement G (-(step 0 + step 1)) (ω, σ) ∂phaseLaw := by
  simp only [omittedNegDiagonalFace, streamFaceSub_complex,
    StreamBoundedFace.complex_increment]
  rw [fullHeightNegDiagonalFace_eq_height D ω]
  change (normalizedHeight ω (-(step 0 + step 1)) : ℂ) -
    ((fairCutoffFaceValue G (translate (-(step 0 + step 1)) ω) : ℂ) -
      (fairCutoffFaceValue G ω : ℂ)) = _
  rw [fairCutoffFaceValue_translate]
  simp only [fairCutoffFaceValue, augmentedOmittedIncrement,
    phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset Phase) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, normalizedHeight_zero]
  ring


/-- Almost-everywhere equality on a product gives equality of almost every
phase-fibre integral. -/
theorem phaseAverage_congr_ae {D : StationaryModel} {p : ℝ≥0∞}
    (V : Lp ℂ p (law D)) (f : Ω → ℂ) (hV : V =ᵐ[law D] f) :
    ∀ᵐ ω ∂D.π, (∫ σ, V (ω, σ) ∂phaseLaw) = ∫ σ, f (ω, σ) ∂phaseLaw := by
  filter_upwards [Measure.ae_ae_of_ae_prod hV] with ω hω
  exact integral_congr_ae hω

/-- The fair negative-`y` `L²` coefficient is bounded by its genuine native
phase-augmented shifted tail. -/
theorem norm_omittedNegYFace_fairCutoffFace_two_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    ‖(D.omittedNegYFace (fairCutoffFace G D)).toLp 2‖ ≤
      2 * nativeShiftedTailBound E.beta N := by
  let v := (D.omittedNegYFace (fairCutoffFace G D)).toLp 2
  let V := nativePhaseComplexTail D E hradius N (-step 1)
  have hV : V =ᵐ[law D] augmentedOmittedIncrement G (-step 1) :=
    (coeFn_nativePhaseComplexTail D E hradius hβ N C.negYPath).trans
      (nativePhaseResidual_eq_augmentedOmittedIncrement D N G C.negYPath C.negY_gradient)
  have havg : ∀ᵐ ω ∂D.π, v ω = ∫ σ, V (ω, σ) ∂phaseLaw := by
    filter_upwards [(D.omittedNegYFace (fairCutoffFace G D)).coeFn_toLp 2,
      phaseAverage_congr_ae V _ hV] with ω hv havg
    rw [hv, omittedNegYFace_fairCutoffFace_complex, havg]
  have hsecond := (phaseAverage_norm_sq_le v V havg).trans
    ((sq_le_sq₀ (norm_nonneg V)
      (mul_nonneg (by norm_num) (nativeShiftedTailBound_nonneg hβ N))).mpr
      (norm_nativePhaseComplexTail_le D E hradius hβ N (-step 1)))
  exact (sq_le_sq₀ (norm_nonneg v)
    (mul_nonneg (by norm_num) (nativeShiftedTailBound_nonneg hβ N))).mp hsecond

/-- The fair negative-`x` `L²` coefficient has the same native-tail bound. -/
theorem norm_omittedNegXFace_fairCutoffFace_two_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    ‖(D.omittedNegXFace (fairCutoffFace G D)).toLp 2‖ ≤
      2 * nativeShiftedTailBound E.beta N := by
  let v := (D.omittedNegXFace (fairCutoffFace G D)).toLp 2
  let V := nativePhaseComplexTail D E hradius N (-step 0)
  have hV : V =ᵐ[law D] augmentedOmittedIncrement G (-step 0) :=
    (coeFn_nativePhaseComplexTail D E hradius hβ N C.negXPath).trans
      (nativePhaseResidual_eq_augmentedOmittedIncrement D N G C.negXPath C.negX_gradient)
  have havg : ∀ᵐ ω ∂D.π, v ω = ∫ σ, V (ω, σ) ∂phaseLaw := by
    filter_upwards [(D.omittedNegXFace (fairCutoffFace G D)).coeFn_toLp 2,
      phaseAverage_congr_ae V _ hV] with ω hv havg
    rw [hv, omittedNegXFace_fairCutoffFace_complex, havg]
  have hsecond := (phaseAverage_norm_sq_le v V havg).trans
    ((sq_le_sq₀ (norm_nonneg V)
      (mul_nonneg (by norm_num) (nativeShiftedTailBound_nonneg hβ N))).mpr
      (norm_nativePhaseComplexTail_le D E hradius hβ N (-step 0)))
  exact (sq_le_sq₀ (norm_nonneg v)
    (mul_nonneg (by norm_num) (nativeShiftedTailBound_nonneg hβ N))).mp hsecond

/-- The fair negative-diagonal `L²` coefficient has the same native-tail bound. -/
theorem norm_omittedNegDiagonalFace_fairCutoffFace_two_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    ‖(D.omittedNegDiagonalFace (fairCutoffFace G D)).toLp 2‖ ≤
      2 * nativeShiftedTailBound E.beta N := by
  let v := (D.omittedNegDiagonalFace (fairCutoffFace G D)).toLp 2
  let V := nativePhaseComplexTail D E hradius N (-(step 0 + step 1))
  have hV : V =ᵐ[law D] augmentedOmittedIncrement G (-(step 0 + step 1)) :=
    (coeFn_nativePhaseComplexTail D E hradius hβ N C.negDiagonalPath).trans
      (nativePhaseResidual_eq_augmentedOmittedIncrement D N G C.negDiagonalPath
        C.negDiagonal_gradient)
  have havg : ∀ᵐ ω ∂D.π, v ω = ∫ σ, V (ω, σ) ∂phaseLaw := by
    filter_upwards [(D.omittedNegDiagonalFace (fairCutoffFace G D)).coeFn_toLp 2,
      phaseAverage_congr_ae V _ hV] with ω hv havg
    rw [hv, omittedNegDiagonalFace_fairCutoffFace_complex, havg]
  have hsecond := (phaseAverage_norm_sq_le v V havg).trans
    ((sq_le_sq₀ (norm_nonneg V)
      (mul_nonneg (by norm_num) (nativeShiftedTailBound_nonneg hβ N))).mpr
      (norm_nativePhaseComplexTail_le D E hradius hβ N (-(step 0 + step 1))))
  exact (sq_le_sq₀ (norm_nonneg v)
    (mul_nonneg (by norm_num) (nativeShiftedTailBound_nonneg hβ N))).mp hsecond


/-- The fair negative-`y` `L⁴` coefficient is bounded by the native phase
fourth-moment tail. -/
theorem norm_omittedNegYFace_fairCutoffFace_four_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    ‖(D.omittedNegYFace (fairCutoffFace G D)).toLp 4‖ ≤
      2 * nativeShiftedTailBound4 E.beta N := by
  let v := (D.omittedNegYFace (fairCutoffFace G D)).toLp 4
  let V := nativePhaseComplexTail4 D E hradius N (-step 1)
  have hV : V =ᵐ[law D] augmentedOmittedIncrement G (-step 1) :=
    (coeFn_nativePhaseComplexTail4 D E hradius hβ N C.negYPath).trans
      (nativePhaseResidual_eq_augmentedOmittedIncrement D N G C.negYPath C.negY_gradient)
  have havg : ∀ᵐ ω ∂D.π, v ω = ∫ σ, V (ω, σ) ∂phaseLaw := by
    filter_upwards [(D.omittedNegYFace (fairCutoffFace G D)).coeFn_toLp 4,
      phaseAverage_congr_ae V _ hV] with ω hv havg
    rw [hv, omittedNegYFace_fairCutoffFace_complex, havg]
  have hA : 0 ≤ 2 * nativeShiftedTailBound4 E.beta N :=
    mul_nonneg (by norm_num) (nativeShiftedTailBound4_nonneg hβ N)
  have hfour := (phaseAverage_norm_pow_four_le v V havg).trans
    (pow_le_pow_left₀ (norm_nonneg V)
      (norm_nativePhaseComplexTail4_le D E hradius hβ N (-step 1)) 4)
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hA hfour

/-- The fair negative-`x` `L⁴` coefficient has the same native-tail bound. -/
theorem norm_omittedNegXFace_fairCutoffFace_four_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    ‖(D.omittedNegXFace (fairCutoffFace G D)).toLp 4‖ ≤
      2 * nativeShiftedTailBound4 E.beta N := by
  let v := (D.omittedNegXFace (fairCutoffFace G D)).toLp 4
  let V := nativePhaseComplexTail4 D E hradius N (-step 0)
  have hV : V =ᵐ[law D] augmentedOmittedIncrement G (-step 0) :=
    (coeFn_nativePhaseComplexTail4 D E hradius hβ N C.negXPath).trans
      (nativePhaseResidual_eq_augmentedOmittedIncrement D N G C.negXPath C.negX_gradient)
  have havg : ∀ᵐ ω ∂D.π, v ω = ∫ σ, V (ω, σ) ∂phaseLaw := by
    filter_upwards [(D.omittedNegXFace (fairCutoffFace G D)).coeFn_toLp 4,
      phaseAverage_congr_ae V _ hV] with ω hv havg
    rw [hv, omittedNegXFace_fairCutoffFace_complex, havg]
  have hA : 0 ≤ 2 * nativeShiftedTailBound4 E.beta N :=
    mul_nonneg (by norm_num) (nativeShiftedTailBound4_nonneg hβ N)
  have hfour := (phaseAverage_norm_pow_four_le v V havg).trans
    (pow_le_pow_left₀ (norm_nonneg V)
      (norm_nativePhaseComplexTail4_le D E hradius hβ N (-step 0)) 4)
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hA hfour

/-- The fair negative-diagonal `L⁴` coefficient has the same native-tail bound. -/
theorem norm_omittedNegDiagonalFace_fairCutoffFace_four_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    ‖(D.omittedNegDiagonalFace (fairCutoffFace G D)).toLp 4‖ ≤
      2 * nativeShiftedTailBound4 E.beta N := by
  let v := (D.omittedNegDiagonalFace (fairCutoffFace G D)).toLp 4
  let V := nativePhaseComplexTail4 D E hradius N (-(step 0 + step 1))
  have hV : V =ᵐ[law D] augmentedOmittedIncrement G (-(step 0 + step 1)) :=
    (coeFn_nativePhaseComplexTail4 D E hradius hβ N C.negDiagonalPath).trans
      (nativePhaseResidual_eq_augmentedOmittedIncrement D N G C.negDiagonalPath
        C.negDiagonal_gradient)
  have havg : ∀ᵐ ω ∂D.π, v ω = ∫ σ, V (ω, σ) ∂phaseLaw := by
    filter_upwards [(D.omittedNegDiagonalFace (fairCutoffFace G D)).coeFn_toLp 4,
      phaseAverage_congr_ae V _ hV] with ω hv havg
    rw [hv, omittedNegDiagonalFace_fairCutoffFace_complex, havg]
  have hA : 0 ≤ 2 * nativeShiftedTailBound4 E.beta N :=
    mul_nonneg (by norm_num) (nativeShiftedTailBound4_nonneg hβ N)
  have hfour := (phaseAverage_norm_pow_four_le v V havg).trans
    (pow_le_pow_left₀ (norm_nonneg V)
      (norm_nativePhaseComplexTail4_le D E hradius hβ N (-(step 0 + step 1))) 4)
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hA hfour


/-- The literal fair datum-forcing amplitude is nonnegative. -/
theorem fairOmittedN2_nonneg (G : AugmentedBoundedCovariantFaceField)
    (D : StationaryModel) (xi : Axis → ℝ) : 0 ≤ fairOmittedN2 G D xi := by
  unfold fairOmittedN2
  positivity

/-- Quantitative fair `N2` estimate, preserving both axis channels and the
native two-endpoint factor. -/
theorem fairOmittedN2_le_native_weight_mul_tailBound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) (xi : Axis → ℝ) :
    fairOmittedN2 G D xi ≤
      (2 * |xi 0 + xi 1| + |xi 0 - xi 1|) *
        (2 * nativeShiftedTailBound E.beta N) := by
  have hy := norm_omittedNegYFace_fairCutoffFace_two_le
    D E hradius hβ N G C
  have hx := norm_omittedNegXFace_fairCutoffFace_two_le
    D E hradius hβ N G C
  have hd := norm_omittedNegDiagonalFace_fairCutoffFace_two_le
    D E hradius hβ N G C
  have hA : 0 ≤ 2 * nativeShiftedTailBound E.beta N :=
    mul_nonneg (by norm_num) (nativeShiftedTailBound_nonneg hβ N)
  unfold fairOmittedN2
  calc
    _ ≤ |xi 0 + xi 1| *
          (2 * nativeShiftedTailBound E.beta N +
            2 * nativeShiftedTailBound E.beta N) +
        |xi 0 - xi 1| * (2 * nativeShiftedTailBound E.beta N) := by
      gcongr
    _ = _ := by ring

/-- Quantitative fair `N4` estimate from the three literal phase-mean
coefficients. -/
theorem fairOmittedN4_le_six_nativeShiftedTailBound4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    fairOmittedN4 G D ≤ 3 * (2 * nativeShiftedTailBound4 E.beta N) := by
  have hy := norm_omittedNegYFace_fairCutoffFace_four_le
    D E hradius hβ N G C
  have hx := norm_omittedNegXFace_fairCutoffFace_four_le
    D E hradius hβ N G C
  have hd := norm_omittedNegDiagonalFace_fairCutoffFace_four_le
    D E hradius hβ N G C
  change ‖(D.omittedNegYFace (fairCutoffFace G D)).toLp 4‖ +
      ‖(D.omittedNegXFace (fairCutoffFace G D)).toLp 4‖ +
      ‖(D.omittedNegDiagonalFace (fairCutoffFace G D)).toLp 4‖ ≤ _
  linarith

/-- The shifted geometric majorant tends to zero. -/
theorem tendsto_geometric_shifted_tail (A q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ => (A * q ^ (N + 1)) / (1 - q)) atTop (𝓝 0) := by
  have hp : Tendsto (fun N : ℕ => q ^ (N + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const q
    simpa only [pow_succ, zero_mul] using h
  have hlim := hp.const_mul A |>.div_const (1 - q)
  simpa only [mul_zero, zero_div] using hlim

/-- The genuine native `L²` shifted-tail amplitude vanishes. -/
theorem tendsto_nativeShiftedTailBound {β : ℝ} (hβ : 10 < β) :
    Tendsto (nativeShiftedTailBound β) atTop (𝓝 0) := by
  change Tendsto (fun N : ℕ =>
    (Real.sqrt (dyadicIncrementSecondFactor β) *
      (Real.sqrt (dyadicIncrementSecondRate β)) ^ (N + 1)) /
      (1 - Real.sqrt (dyadicIncrementSecondRate β))) atTop (𝓝 0)
  exact
    (tendsto_geometric_shifted_tail
      (Real.sqrt (dyadicIncrementSecondFactor β))
      (Real.sqrt (dyadicIncrementSecondRate β)) (Real.sqrt_nonneg _)
      (sqrt_dyadicIncrementSecondRate_lt_one hβ))

/-- The genuine native `L⁴` shifted-tail amplitude vanishes. -/
theorem tendsto_nativeShiftedTailBound4 {β : ℝ} (hβ : 18 < β) :
    Tendsto (nativeShiftedTailBound4 β) atTop (𝓝 0) := by
  change Tendsto (fun N : ℕ =>
    (dyadicIncrementFourthFactor β * (dyadicIncrementFourthRate β) ^ (N + 1)) /
      (1 - dyadicIncrementFourthRate β)) atTop (𝓝 0)
  exact
    (tendsto_geometric_shifted_tail (dyadicIncrementFourthFactor β)
      (dyadicIncrementFourthRate β) (dyadicIncrementFourthRate_nonneg β)
      (dyadicIncrementFourthRate_lt_one hβ))


/-- The actual cumulative fair datum amplitude converges to zero under the
native crossing-arm hypotheses. -/
theorem tendsto_fairOmittedN2_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (xi : Axis → ℝ) :
    Tendsto (fun N => fairOmittedN2
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) D xi)
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hlim : Tendsto (fun N =>
      (2 * |xi 0 + xi 1| + |xi 0 - xi 1|) *
        (2 * nativeShiftedTailBound E.beta N)) atTop (𝓝 0) := by
    have h := (tendsto_nativeShiftedTailBound hβ).const_mul 2 |>.const_mul
      (2 * |xi 0 + xi 1| + |xi 0 - xi 1|)
    simpa only [mul_zero] using h
  apply squeeze_zero (fun N => fairOmittedN2_nonneg (G N) D xi) (fun N => ?_)
    hlim
  exact fairOmittedN2_le_native_weight_mul_tailBound
    D E hradius hβ N (G N) (C N) xi

/-- The actual cumulative fair three-face `L⁴` amplitude converges to zero. -/
theorem tendsto_fairOmittedN4_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta) :
    Tendsto (fun N => fairOmittedN4
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) D)
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hlim : Tendsto (fun N => 3 * (2 * nativeShiftedTailBound4 E.beta N))
      atTop (𝓝 0) := by
    have h := (tendsto_nativeShiftedTailBound4 hβ).const_mul 2 |>.const_mul 3
    simpa only [mul_zero] using h
  apply squeeze_zero (fun N => fairOmittedN4_nonneg (G N) D) (fun N => ?_)
    hlim
  exact fairOmittedN4_le_six_nativeShiftedTailBound4
    D E hradius hβ N (G N) (C N)

/-- **Base `L²` convergence of the retained datum forcing.**  The actual
full-minus-cutoff forcing tends to the zero vector in `D.H`; it is not
identified with or absorbed into the corrector-stream term. -/
theorem tendsto_omittedForcing_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (xi : Axis → ℝ) :
    Tendsto (fun N => D.omittedForcing
      (fairCutoffFace (cumulativeAugmentedFaceField D
        (actualOddFiniteField D E hradius) N) D) xi) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
    (tendsto_fairOmittedN2_cumulative D E hradius hβ xi)
  let G := cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  change ‖D.omittedForcing (fairCutoffFace G D) xi‖ ≤ fairOmittedN2 G D xi
  exact D.norm_omittedForcing_le (fairCutoffFace G D) xi

/-- For any fixed trial and mass, the omitted corrector stream has vanishing
scaled dual energy along the actual cumulative cutoffs. -/
theorem tendsto_scaledStreamDualEnergy_omittedStream_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (u : Lp ℂ 4 D.π) {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m) :
    Tendsto (fun N => D.scaledStreamDualEnergy hnu.le hm
      (D.omittedStreamOperator
        (fairCutoffFace (cumulativeAugmentedFaceField D
          (actualOddFiniteField D E hradius) N) D) (fourToTwo D u)))
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hN4 := tendsto_fairOmittedN4_cumulative D E hradius hβ
  have hlim : Tendsto (fun N =>
      ((4 * Real.sqrt 2 * fairOmittedN4 (G N) D * ‖u‖) ^ 2) / nu)
      atTop (𝓝 0) := by
    have h := ((hN4.const_mul (4 * Real.sqrt 2)).mul_const ‖u‖).pow 2 |>.div_const nu
    simpa only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] using h
  apply squeeze_zero
    (fun N => D.scaledStreamDualEnergy_nonneg hnu.le hm _)
    (fun N => D.scaledStreamDualEnergy_omittedStream_le
      (fairCutoffFace (G N) D) hnu hm u) hlim


/-- Norm majoration by a zero majorant gives convergence in any normed
additive group. -/
theorem tendsto_zero_of_norm_le {X : Type*} [NormedAddCommGroup X]
    (v : ℕ → X) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hva : ∀ N, ‖v N‖ ≤ a N) : Tendsto v atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun N => norm_nonneg _) hva ha

/-- The negative-`y` fair omitted coefficient converges to zero in the actual
base complex `L²` space. -/
theorem tendsto_omittedNegYFace_fairCutoffFace_two_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta) :
    Tendsto (fun N => (D.omittedNegYFace (fairCutoffFace
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) D)).toLp 2)
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hlim : Tendsto (fun N => 2 * nativeShiftedTailBound E.beta N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nativeShiftedTailBound hβ).const_mul 2
  exact tendsto_zero_of_norm_le _ _ hlim (fun N =>
    norm_omittedNegYFace_fairCutoffFace_two_le D E hradius hβ N (G N) (C N))

/-- The negative-`x` fair omitted coefficient converges to zero in base `L²`. -/
theorem tendsto_omittedNegXFace_fairCutoffFace_two_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta) :
    Tendsto (fun N => (D.omittedNegXFace (fairCutoffFace
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) D)).toLp 2)
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hlim : Tendsto (fun N => 2 * nativeShiftedTailBound E.beta N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nativeShiftedTailBound hβ).const_mul 2
  exact tendsto_zero_of_norm_le _ _ hlim (fun N =>
    norm_omittedNegXFace_fairCutoffFace_two_le D E hradius hβ N (G N) (C N))

/-- The negative-diagonal fair omitted coefficient converges to zero in base `L²`. -/
theorem tendsto_omittedNegDiagonalFace_fairCutoffFace_two_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta) :
    Tendsto (fun N => (D.omittedNegDiagonalFace (fairCutoffFace
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) D)).toLp 2)
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hlim : Tendsto (fun N => 2 * nativeShiftedTailBound E.beta N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nativeShiftedTailBound hβ).const_mul 2
  exact tendsto_zero_of_norm_le _ _ hlim (fun N =>
    norm_omittedNegDiagonalFace_fairCutoffFace_two_le D E hradius hβ N (G N) (C N))

/-- The negative-`y` fair omitted coefficient converges to zero in base `L⁴`. -/
theorem tendsto_omittedNegYFace_fairCutoffFace_four_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta) :
    Tendsto (fun N => (D.omittedNegYFace (fairCutoffFace
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) D)).toLp 4)
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hlim : Tendsto (fun N => 2 * nativeShiftedTailBound4 E.beta N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nativeShiftedTailBound4 hβ).const_mul 2
  exact tendsto_zero_of_norm_le _ _ hlim (fun N =>
    norm_omittedNegYFace_fairCutoffFace_four_le D E hradius hβ N (G N) (C N))

/-- The negative-`x` fair omitted coefficient converges to zero in base `L⁴`. -/
theorem tendsto_omittedNegXFace_fairCutoffFace_four_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta) :
    Tendsto (fun N => (D.omittedNegXFace (fairCutoffFace
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) D)).toLp 4)
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hlim : Tendsto (fun N => 2 * nativeShiftedTailBound4 E.beta N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nativeShiftedTailBound4 hβ).const_mul 2
  exact tendsto_zero_of_norm_le _ _ hlim (fun N =>
    norm_omittedNegXFace_fairCutoffFace_four_le D E hradius hβ N (G N) (C N))

/-- The negative-diagonal fair omitted coefficient converges to zero in base `L⁴`. -/
theorem tendsto_omittedNegDiagonalFace_fairCutoffFace_four_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta) :
    Tendsto (fun N => (D.omittedNegDiagonalFace (fairCutoffFace
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) D)).toLp 4)
      atTop (𝓝 0) := by
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let C := fun N => nativeAugmentedCumulativeCutoffDictionary D
    (actualOddFiniteField D E hradius) N
  have hlim : Tendsto (fun N => 2 * nativeShiftedTailBound4 E.beta N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nativeShiftedTailBound4 hβ).const_mul 2
  exact tendsto_zero_of_norm_le _ _ hlim (fun N =>
    norm_omittedNegDiagonalFace_fairCutoffFace_four_le D E hradius hβ N (G N) (C N))


/-- The complete omitted residual has vanishing scaled dual energy for a fixed
`trial`, with the `L⁴` stream estimate and the separately weighted `L²`
datum-forcing estimate both retained in the majorant. -/
theorem tendsto_scaledStreamDualEnergy_omittedResidual_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (u : Lp ℂ 4 D.π) (xi : Axis → ℝ) {nu m : ℝ} (hnu : 0 < nu) (hm : 0 < m) :
    Tendsto (fun N => D.scaledStreamDualEnergy hnu.le hm
      (D.omittedResidual
        (fairCutoffFace (cumulativeAugmentedFaceField D
          (actualOddFiniteField D E hradius) N) D) xi u)) atTop (𝓝 0) := by
  have hβ10 : 10 < E.beta := by linarith
  let G := fun N => cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  have hN4 := tendsto_fairOmittedN4_cumulative D E hradius hβ
  have hN2 := tendsto_fairOmittedN2_cumulative D E hradius hβ10 xi
  have hstream : Tendsto (fun N =>
      2 * (((4 * Real.sqrt 2 * fairOmittedN4 (G N) D * ‖u‖) ^ 2) / nu))
      atTop (𝓝 0) := by
    have h := ((hN4.const_mul (4 * Real.sqrt 2)).mul_const ‖u‖).pow 2 |>.div_const nu |>.const_mul 2
    simpa only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] using h
  have hforcing : Tendsto (fun N => 2 * (m⁻¹ * fairOmittedN2 (G N) D xi ^ 2))
      atTop (𝓝 0) := by
    have h := (hN2.pow 2).const_mul m⁻¹ |>.const_mul 2
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] using h
  have hlim := hstream.add hforcing
  simp only [add_zero] at hlim
  apply squeeze_zero
    (fun N => D.scaledStreamDualEnergy_nonneg hnu.le hm _) (fun N => ?_) hlim
  simpa only [fairOmittedN2, fairOmittedN4, G] using
    D.scaledStreamDualEnergy_omittedResidual_le
      (fairCutoffFace (G N) D) xi hnu hm u

/-- Equivalently, the finite-cutoff datum forcing converges to the actual full
forcing in base `L²`. -/
theorem tendsto_streamForcing_cumulative
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (xi : Axis → ℝ) :
    Tendsto (fun N => streamForcing D
      (fairCutoffFace (cumulativeAugmentedFaceField D
        (actualOddFiniteField D E hradius) N) D) xi)
      atTop (𝓝 (D.fullForcing xi)) := by
  have h : Tendsto (fun N : ℕ => D.fullForcing xi - D.omittedForcing
      (fairCutoffFace (cumulativeAugmentedFaceField D
        (actualOddFiniteField D E hradius) N) D) xi)
      atTop (𝓝 (D.fullForcing xi - 0)) := tendsto_const_nhds.sub
    (tendsto_omittedForcing_cumulative D E hradius hβ xi)
  simpa only [omittedForcing, sub_sub_cancel, sub_zero] using h

end
end SquareIce.ComponentBandBridge.CumulativeFairOmittedConvergence
