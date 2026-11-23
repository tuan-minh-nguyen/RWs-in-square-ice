import SquareIce.Analysis.ZeroModelSpatialAssembly

/-!
# Two-sided CZ packaging for the literal zero low model

The spatial estimates from `ZeroModelSpatialAssembly` have exactly the shape
required by Carleson's `IsTwoSidedKernel 4`. This file performs the packaging,
including the ENNReal left-variable field, while exposing the two numerical
comparisons with the fixed constant `C_K 4` explicitly.

No larger `a`, modified kernel, cubic-Lipschitz replacement, or global instance
is used. The final theorem also records that valid majorants of the scalar
transition derivative have no universal numerical upper bound; this is why the
chosen-majorant API alone cannot discharge the two comparisons.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The fixed real Carleson numerator at the required exponent four. -/
lemma cK_four_real_value :
    (C_K 4 : ℝ) = 18446744073709551616 := by
  norm_num [C_K]

/-- The WAVE36 size bound gives Carleson's size field after one numerical cap. -/
theorem norm_convolutionCZKernel_zeroModel_le_cK_of_cap
    {μ : ℝ} (hμ : 0 < μ)
    (hcap : 27 * (b1A2ZeroModelOuterThirdConstant + 2) ≤ (C_K 4 : ℝ))
    (x y : TwoIndex) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y‖ ≤
      C_K 4 / Real.vol x y := by
  calc
    _ ≤ (27 * (b1A2ZeroModelOuterThirdConstant + 2)) / Real.vol x y :=
      norm_convolutionCZKernel_zeroModel_le hμ x y
    _ ≤ (C_K 4 : ℝ) / Real.vol x y :=
      div_le_div_of_nonneg_right hcap measureReal_nonneg
    _ = _ := rfl

/-- The quarter-Hölder right estimate with the true fixed `C_K 4` numerator. -/
theorem norm_convolutionCZKernel_zeroModel_sub_le_cK_of_cap
    {μ : ℝ} (hμ : 0 < μ)
    (hcap : 9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) ≤
      (C_K 4 : ℝ))
    {x y y' : TwoIndex} (hsep : 2 * dist y y' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y -
      convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y'‖ ≤
      (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  have hfactor : 0 ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) := by positivity
  calc
    _ ≤ (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) / Real.vol x y :=
      norm_convolutionCZKernel_zeroModel_sub_le hμ hsep
    _ = (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) *
        ((9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) /
          Real.vol x y) := by ring
    _ ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * ((C_K 4 : ℝ) / Real.vol x y) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hcap measureReal_nonneg) hfactor
    _ = _ := rfl

/-- The quarter-Hölder left estimate with the true fixed `C_K 4` numerator. -/
theorem norm_convolutionCZKernel_zeroModel_left_sub_le_cK_of_cap
    {μ : ℝ} (hμ : 0 < μ)
    (hcap : 9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) ≤
      (C_K 4 : ℝ))
    {x x' y : TwoIndex} (hsep : 2 * dist x x' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y -
      convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x' y‖ ≤
      (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  have hfactor : 0 ≤ (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) := by positivity
  calc
    _ ≤ (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) / Real.vol x y :=
      norm_convolutionCZKernel_zeroModel_left_sub_le hμ hsep
    _ = (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
        ((9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) /
          Real.vol x y) := by ring
    _ ≤ (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) * ((C_K 4 : ℝ) / Real.vol x y) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hcap measureReal_nonneg) hfactor
    _ = _ := rfl

/-- The spatial cap is stronger than the size cap; the nonnegative
third-oscillation constant and `pi > 3` give the comparison directly. -/
theorem b1A2ZeroModelSizeCap_of_spatialCap
    (hspatialCap : 9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) ≤
      (C_K 4 : ℝ)) :
    27 * (b1A2ZeroModelOuterThirdConstant + 2) ≤ (C_K 4 : ℝ) := by
  have hC := b1A2ZeroModelOuterThirdConstant_nonneg
  have hp := Real.pi_gt_three
  calc
    27 * (b1A2ZeroModelOuterThirdConstant + 2) ≤
        9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) := by
      nlinarith
    _ ≤ _ := hspatialCap

/-- Exact two-sided CZ packaging of the literal zero model. The two arguments
are precisely the numerical comparisons not present in WAVE36. -/
theorem isTwoSidedKernel_b1A2LowModelZero_of_numeric_caps
    {μ : ℝ} (hμ : 0 < μ)
    (hsizeCap : 27 * (b1A2ZeroModelOuterThirdConstant + 2) ≤ (C_K 4 : ℝ))
    (hspatialCap : 9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) ≤
      (C_K 4 : ℝ)) :
    IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZero μ))) where
  measurable_K := measurable_of_countable _
  norm_K_le_vol_inv := norm_convolutionCZKernel_zeroModel_le_cK_of_cap hμ hsizeCap
  norm_K_sub_le := norm_convolutionCZKernel_zeroModel_sub_le_cK_of_cap hμ hspatialCap
  enorm_K_sub_le' {x x' y} hsep := by
    simp_rw [← ofReal_norm, ← ofReal_vol, ← ENNReal.ofReal_coe_nnreal, edist_dist]
    calc
      _ ≤ ENNReal.ofReal ((dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
          (C_K 4 / Real.vol x y)) := by
        gcongr
        exact norm_convolutionCZKernel_zeroModel_left_sub_le_cK_of_cap
          hμ hspatialCap hsep
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul']
        swap
        · exact div_nonneg NNReal.zero_le_coe measureReal_nonneg
        gcongr
        · rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_div_le (by positivity)) (by norm_num)
        · exact ENNReal.ofReal_div_le measureReal_nonneg

/-- The exact two-sided kernel construction needs only the spatial numerical
cap; the size cap is the preceding theorem. -/
theorem isTwoSidedKernel_b1A2LowModelZero_of_spatial_cap
    {μ : ℝ} (hμ : 0 < μ)
    (hspatialCap : 9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) ≤
      (C_K 4 : ℝ)) :
    IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZero μ))) :=
  isTwoSidedKernel_b1A2LowModelZero_of_numeric_caps hμ
    (b1A2ZeroModelSizeCap_of_spatialCap hspatialCap) hspatialCap

/-- The literal outer-third constant dominates the first chosen transition
majorant; already its `30 * (16 * D) * (2*pi)^2` summand is at least `D`. -/
lemma b1A2SmoothTransitionDerivBound_le_outerThirdConstant :
    b1A2SmoothTransitionDerivBound ≤ b1A2ZeroModelOuterThirdConstant := by
  have hB0 := b1A2SmoothTransitionDerivBound_nonneg
  have hB2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have hB3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  have hfac : 1 ≤ 30 * 16 * (2 * Real.pi) ^ 2 := by
    nlinarith [Real.pi_gt_three]
  have hmul : b1A2SmoothTransitionDerivBound ≤
      (30 * 16 * (2 * Real.pi) ^ 2) * b1A2SmoothTransitionDerivBound := by
    calc
      _ = 1 * b1A2SmoothTransitionDerivBound := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfac hB0
  have hrest : 0 ≤ 30 * 48 * b1A2SmoothTransitionSecondDerivBound *
      (2 * Real.pi) ^ 2 := by positivity
  have hmain : b1A2SmoothTransitionDerivBound ≤
      30 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 := by
    have heq : 30 * (48 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 =
        (30 * 16 * (2 * Real.pi) ^ 2) * b1A2SmoothTransitionDerivBound +
          30 * 48 * b1A2SmoothTransitionSecondDerivBound * (2 * Real.pi) ^ 2 := by
      ring
    rw [heq]
    linarith
  have hr0 : 0 ≤ 3328 * (2 * Real.pi) ^ 3 := by positivity
  have hr1 : 0 ≤ 1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 *
      b1A2SmoothTransitionDerivBound := by positivity
  have hr3 : 0 ≤ (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
      192 * b1A2SmoothTransitionSecondDerivBound +
      16 * b1A2SmoothTransitionDerivBound) * Real.sqrt 3 := by positivity
  unfold b1A2ZeroModelOuterThirdConstant
  nlinarith

/-- Consequently the numerical size cap would force a new upper bound on the
chosen first majorant. Its existing specification supplies only the reverse
kind of information (a bound on derivatives, not on the majorant itself). -/
theorem b1A2SmoothTransitionDerivBound_le_cK_of_sizeCap
    (hsizeCap : 27 * (b1A2ZeroModelOuterThirdConstant + 2) ≤ (C_K 4 : ℝ)) :
    b1A2SmoothTransitionDerivBound ≤ (C_K 4 : ℝ) := by
  have hle := b1A2SmoothTransitionDerivBound_le_outerThirdConstant
  have hC0 : 0 ≤ (C_K 4 : ℝ) := by positivity
  nlinarith

/-- No real number bounds every valid global majorant of the first scalar
transition derivative. The witness enlarges the campaign's existing majorant;
it is not an assertion about the value returned by `Classical.choose`. -/
theorem exists_valid_first_derivative_majorant_gt (M : ℝ) :
    ∃ D : ℝ, (0 ≤ D ∧ ∀ x, |deriv Real.smoothTransition x| ≤ D) ∧ M < D := by
  let D := b1A2SmoothTransitionDerivBound + |M| + 1
  have hB := b1A2SmoothTransitionDerivBound_nonneg
  have hM : 0 ≤ |M| := abs_nonneg M
  refine ⟨D, ⟨by dsimp [D]; positivity, fun x => ?_⟩, ?_⟩
  · exact (abs_deriv_b1A2SmoothTransition_le x).trans (by dsimp [D]; linarith)
  · dsimp [D]
    linarith [le_abs_self M]

/-- In particular, having the exact specification of the chosen first
majorant does not imply that such a majorant is at most `C_K 4`. -/
theorem not_all_valid_first_derivative_majorants_le_cK :
    ¬ ∀ D : ℝ, (0 ≤ D ∧ ∀ x, |deriv Real.smoothTransition x| ≤ D) →
      D ≤ (C_K 4 : ℝ) := by
  intro h
  obtain ⟨D, hD, hM⟩ := exists_valid_first_derivative_majorant_gt (C_K 4 : ℝ)
  exact (not_le_of_gt hM) (h D hD)

end
end SquareIce.MassiveMultiplier
