import SquareIce.Analysis.Multipliers.LowFrequency.B2A2LowSpatial
import SquareIce.Analysis.Multipliers.LowFrequency.LowModelScaledEndpoint

/-!
# Mass-uniform raw weak-(1,1) endpoint for literal low B2A2

The preceding spatial estimates are converted to Carleson's normalization.
A fixed positive scale meets the exact `C_K 4` fields; the estimate is then
scaled back to the literal low symbol and assembled with the proved high part.
Everything is raw on `TwoIndex` with counting measure.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Size constant after comparison with the Carleson ball volume. -/
noncomputable def b2A2LowSizeCZConstant : ℝ :=
  27 * (b2A2LowSpatialShellConstant + 2)

/-- Spatial-difference constant after comparison with ball volume. -/
noncomputable def b2A2LowSpatialCZConstant : ℝ :=
  9 * (32 * b2A2LowSpatialShellConstant + 32 * Real.pi)

lemma b2A2LowSizeCZConstant_nonneg : 0 ≤ b2A2LowSizeCZConstant := by
  unfold b2A2LowSizeCZConstant
  have h := b2A2LowSpatialShellConstant_nonneg
  positivity

lemma b2A2LowSpatialCZConstant_nonneg : 0 ≤ b2A2LowSpatialCZConstant := by
  unfold b2A2LowSpatialCZConstant
  have h := b2A2LowSpatialShellConstant_nonneg
  positivity

/-- Literal low-B2A2 off-diagonal size in Carleson normalization. -/
theorem norm_convolutionCZKernel_b2A2Low_le {μ : ℝ} (hμ : 0 < μ)
    (x y : TwoIndex) :
    ‖convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y‖ ≤
      b2A2LowSizeCZConstant / Real.vol x y := by
  by_cases hxy : x = y
  · subst y
    rw [convolutionCZKernel_eq_zero_of_eq, norm_zero]
    exact div_nonneg b2A2LowSizeCZConstant_nonneg measureReal_nonneg
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  rw [convolutionCZKernel_of_ne _ hxy]
  have hsize := norm_periodicKernel2_b2A2LowSymbol_ne_zero_le hμ hn
  rw [hr] at hsize
  have hv := one_div_dist_sq_le_nine_div_realVol (x := x) (y := y) hxy
  have hC : 0 ≤ 3 * (b2A2LowSpatialShellConstant + 2) := by
    have h := b2A2LowSpatialShellConstant_nonneg
    positivity
  calc
    _ ≤ 3 * (b2A2LowSpatialShellConstant + 2) / (dist x y) ^ 2 := hsize
    _ = (3 * (b2A2LowSpatialShellConstant + 2)) * (1 / (dist x y) ^ 2) := by ring
    _ ≤ (3 * (b2A2LowSpatialShellConstant + 2)) * (9 / Real.vol x y) :=
      mul_le_mul_of_nonneg_left hv hC
    _ = b2A2LowSizeCZConstant / Real.vol x y := by
      unfold b2A2LowSizeCZConstant
      ring

/-- Literal low-B2A2 right-variable spatial estimate in Carleson normalization. -/
theorem norm_convolutionCZKernel_b2A2Low_sub_le {μ : ℝ} (hμ : 0 < μ)
    {x y y' : TwoIndex} (hsep : 2 * dist y y' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y -
      convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y'‖ ≤
      (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) *
        (b2A2LowSpatialCZConstant / Real.vol x y) := by
  by_cases hxy : x = y
  · subst x
    have hyy' : y = y' := by
      apply dist_eq_zero.mp
      have hd : dist y y' = 0 := by
        have hn := dist_nonneg (x := y) (y := y')
        simp only [dist_self] at hsep
        nlinarith
      exact hd
    subst y'
    simp only [sub_self, norm_zero, dist_self, zero_div,
      Real.zero_rpow (by norm_num : ((4 : ℝ)⁻¹) ≠ 0), zero_mul]
    exact le_rfl
  have hxy' : x ≠ y' := by
    intro h
    subst y'
    have hd : dist x y = 0 := by
      have hn := dist_nonneg (x := x) (y := y)
      rw [dist_comm y x] at hsep
      nlinarith
    exact hxy (dist_eq_zero.mp hd)
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  have hdn : dist (x - y) (x - y') = dist y y' := dist_sub_left x y y'
  have hcoef : 2 * dist (x - y) (x - y') ≤ dist (x - y) 0 := by
    rw [hdn, hnr]
    exact hsep
  have h := norm_periodicKernel2_b2A2LowSymbol_sub_nonStraddling hμ hn hcoef
  rw [hdn, hnr] at h
  rw [convolutionCZKernel_of_ne _ hxy, convolutionCZKernel_of_ne _ hxy']
  have hv := one_div_dist_sq_le_nine_div_realVol (x := x) (y := y) hxy
  have hfactor : 0 ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) := by positivity
  have hC : 0 ≤ 32 * b2A2LowSpatialShellConstant + 32 * Real.pi := by
    have hC := b2A2LowSpatialShellConstant_nonneg
    positivity
  calc
    _ ≤ (32 * b2A2LowSpatialShellConstant + 32 * Real.pi) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) / (dist x y) ^ 2 := h
    _ = ((32 * b2A2LowSpatialShellConstant + 32 * Real.pi) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹)) * (1 / (dist x y) ^ 2) := by ring
    _ ≤ ((32 * b2A2LowSpatialShellConstant + 32 * Real.pi) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹)) * (9 / Real.vol x y) := by
      apply mul_le_mul_of_nonneg_left hv
      exact mul_nonneg hC hfactor
    _ = (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) *
        (b2A2LowSpatialCZConstant / Real.vol x y) := by
      unfold b2A2LowSpatialCZConstant
      ring

/-- Literal low-B2A2 left-variable spatial estimate in Carleson normalization. -/
theorem norm_convolutionCZKernel_b2A2Low_left_sub_le {μ : ℝ} (hμ : 0 < μ)
    {x x' y : TwoIndex} (hsep : 2 * dist x x' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y -
      convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x' y‖ ≤
      (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
        (b2A2LowSpatialCZConstant / Real.vol x y) := by
  by_cases hxy : x = y
  · subst y
    have hxx' : x = x' := by
      apply dist_eq_zero.mp
      have hd : dist x x' = 0 := by
        have hn := dist_nonneg (x := x) (y := x')
        simp only [dist_self] at hsep
        nlinarith
      exact hd
    subst x'
    simp only [sub_self, norm_zero, dist_self, zero_div,
      Real.zero_rpow (by norm_num : ((4 : ℝ)⁻¹) ≠ 0), zero_mul]
    exact le_rfl
  have hx'y : x' ≠ y := by
    intro h
    subst x'
    have hd : dist x y = 0 := by
      have hn := dist_nonneg (x := x) (y := y)
      nlinarith
    exact hxy (dist_eq_zero.mp hd)
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hn' : x' - y ≠ 0 := sub_ne_zero.mpr hx'y
  have hnr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  have hdn : dist (x - y) (x' - y) = dist x x' := dist_sub_right x x' y
  have hcoef : 2 * dist (x - y) (x' - y) ≤ dist (x - y) 0 := by
    rw [hdn, hnr]
    exact hsep
  have h := norm_periodicKernel2_b2A2LowSymbol_sub_nonStraddling hμ hn hcoef
  rw [hdn, hnr] at h
  rw [convolutionCZKernel_of_ne _ hxy, convolutionCZKernel_of_ne _ hx'y]
  have hv := one_div_dist_sq_le_nine_div_realVol (x := x) (y := y) hxy
  have hC : 0 ≤ 32 * b2A2LowSpatialShellConstant + 32 * Real.pi := by
    have hC := b2A2LowSpatialShellConstant_nonneg
    positivity
  have hprod : 0 ≤ (32 * b2A2LowSpatialShellConstant + 32 * Real.pi) *
      (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) := mul_nonneg hC (by positivity)
  calc
    _ ≤ (32 * b2A2LowSpatialShellConstant + 32 * Real.pi) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) / (dist x y) ^ 2 := h
    _ = ((32 * b2A2LowSpatialShellConstant + 32 * Real.pi) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹)) * (1 / (dist x y) ^ 2) := by ring
    _ ≤ ((32 * b2A2LowSpatialShellConstant + 32 * Real.pi) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹)) * (9 / Real.vol x y) :=
      mul_le_mul_of_nonneg_left hv hprod
    _ = (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
        (b2A2LowSpatialCZConstant / Real.vol x y) := by
      unfold b2A2LowSpatialCZConstant
      ring

/-- Fixed denominator of the rescaling used to meet `C_K 4`. -/
noncomputable def b2A2LowCZScaleDenominator : ℝ :=
  (C_K 4 : ℝ) + b2A2LowSizeCZConstant + b2A2LowSpatialCZConstant + 1

/-- A fixed positive, mass-independent scale no larger than one. -/
noncomputable def b2A2LowCZScale : ℝ :=
  (C_K 4 : ℝ) / b2A2LowCZScaleDenominator

lemma b2A2LowCZScaleDenominator_pos : 0 < b2A2LowCZScaleDenominator := by
  have hK : 0 < (C_K 4 : ℝ) := by norm_num [C_K]
  have hS := b2A2LowSizeCZConstant_nonneg
  have hH := b2A2LowSpatialCZConstant_nonneg
  unfold b2A2LowCZScaleDenominator
  linarith

lemma b2A2LowCZScale_pos : 0 < b2A2LowCZScale :=
  div_pos (by norm_num [C_K]) b2A2LowCZScaleDenominator_pos

lemma b2A2LowCZScale_nonneg : 0 ≤ b2A2LowCZScale := b2A2LowCZScale_pos.le

lemma b2A2LowCZScale_le_one : b2A2LowCZScale ≤ 1 := by
  rw [b2A2LowCZScale, div_le_one b2A2LowCZScaleDenominator_pos]
  have hS := b2A2LowSizeCZConstant_nonneg
  have hH := b2A2LowSpatialCZConstant_nonneg
  have hK : 0 < (C_K 4 : ℝ) := by norm_num [C_K]
  unfold b2A2LowCZScaleDenominator
  linarith

lemma b2A2LowCZScale_mul_size_le_cK :
    b2A2LowCZScale * b2A2LowSizeCZConstant ≤ (C_K 4 : ℝ) := by
  have hA : b2A2LowSizeCZConstant ≤ b2A2LowCZScaleDenominator := by
    have hS := b2A2LowSpatialCZConstant_nonneg
    have hK : 0 < (C_K 4 : ℝ) := by norm_num [C_K]
    unfold b2A2LowCZScaleDenominator
    linarith
  rw [b2A2LowCZScale]
  calc
    (C_K 4 : ℝ) / b2A2LowCZScaleDenominator * b2A2LowSizeCZConstant ≤
        (C_K 4 : ℝ) / b2A2LowCZScaleDenominator * b2A2LowCZScaleDenominator :=
      mul_le_mul_of_nonneg_left hA
        (div_nonneg (show (0 : ℝ) ≤ (C_K 4 : ℝ) by positivity)
          b2A2LowCZScaleDenominator_pos.le)
    _ = (C_K 4 : ℝ) := by field_simp [b2A2LowCZScaleDenominator_pos.ne']

lemma b2A2LowCZScale_mul_spatial_le_cK :
    b2A2LowCZScale * b2A2LowSpatialCZConstant ≤ (C_K 4 : ℝ) := by
  have hA : b2A2LowSpatialCZConstant ≤ b2A2LowCZScaleDenominator := by
    have hS := b2A2LowSizeCZConstant_nonneg
    have hK : 0 < (C_K 4 : ℝ) := by norm_num [C_K]
    unfold b2A2LowCZScaleDenominator
    linarith
  rw [b2A2LowCZScale]
  calc
    (C_K 4 : ℝ) / b2A2LowCZScaleDenominator * b2A2LowSpatialCZConstant ≤
        (C_K 4 : ℝ) / b2A2LowCZScaleDenominator * b2A2LowCZScaleDenominator :=
      mul_le_mul_of_nonneg_left hA
        (div_nonneg (show (0 : ℝ) ≤ (C_K 4 : ℝ) by positivity)
          b2A2LowCZScaleDenominator_pos.le)
    _ = (C_K 4 : ℝ) := by field_simp [b2A2LowCZScaleDenominator_pos.ne']

/-- The scaled literal low B2A2 symbol. -/
def b2A2LowScaledSymbol (μ : ℝ) (x y : ℝ) : ℂ :=
  (b2A2LowCZScale : ℂ) * b2A2LowSymbol μ x y

lemma periodicKernel2_b2A2LowScaledSymbol (μ : ℝ) (n : TwoIndex) :
    periodicKernel2 (b2A2LowScaledSymbol μ) n =
      (b2A2LowCZScale : ℂ) * periodicKernel2 (b2A2LowSymbol μ) n := by
  exact periodicKernel2_const_mul (b2A2LowCZScale : ℂ) (b2A2LowSymbol μ) n

lemma convolutionCZKernel_b2A2LowScaledSymbol (μ : ℝ) (x y : TwoIndex) :
    convolutionCZKernel (periodicKernel2 (b2A2LowScaledSymbol μ)) x y =
      (b2A2LowCZScale : ℂ) *
        convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y := by
  rw [show periodicKernel2 (b2A2LowScaledSymbol μ) = fun n =>
    (b2A2LowCZScale : ℂ) * periodicKernel2 (b2A2LowSymbol μ) n by
      funext n
      exact periodicKernel2_b2A2LowScaledSymbol μ n]
  exact convolutionCZKernel_const_mul _ _ _ _

/-- The scaled literal low B2A2 kernel satisfies Carleson's size field. -/
theorem norm_convolutionCZKernel_b2A2LowScaledSymbol_le_cK {μ : ℝ}
    (hμ : 0 < μ) (x y : TwoIndex) :
    ‖convolutionCZKernel (periodicKernel2 (b2A2LowScaledSymbol μ)) x y‖ ≤
      C_K 4 / Real.vol x y := by
  rw [convolutionCZKernel_b2A2LowScaledSymbol, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos b2A2LowCZScale_pos]
  calc
    b2A2LowCZScale * ‖convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y‖ ≤
        b2A2LowCZScale * (b2A2LowSizeCZConstant / Real.vol x y) :=
      mul_le_mul_of_nonneg_left (norm_convolutionCZKernel_b2A2Low_le hμ x y)
        b2A2LowCZScale_nonneg
    _ = (b2A2LowCZScale * b2A2LowSizeCZConstant) / Real.vol x y := by ring
    _ ≤ (C_K 4 : ℝ) / Real.vol x y :=
      div_le_div_of_nonneg_right b2A2LowCZScale_mul_size_le_cK measureReal_nonneg

/-- Right-variable quarter-Hölder field for the scaled literal low B2A2 kernel. -/
theorem norm_convolutionCZKernel_b2A2LowScaledSymbol_sub_le_cK {μ : ℝ}
    (hμ : 0 < μ) {x y y' : TwoIndex} (hsep : 2 * dist y y' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b2A2LowScaledSymbol μ)) x y -
      convolutionCZKernel (periodicKernel2 (b2A2LowScaledSymbol μ)) x y'‖ ≤
      (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  rw [convolutionCZKernel_b2A2LowScaledSymbol,
    convolutionCZKernel_b2A2LowScaledSymbol, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos b2A2LowCZScale_pos]
  have hfactor : 0 ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) := by positivity
  calc
    b2A2LowCZScale * ‖convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y -
        convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y'‖ ≤
      b2A2LowCZScale * ((dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) *
        (b2A2LowSpatialCZConstant / Real.vol x y)) :=
      mul_le_mul_of_nonneg_left (norm_convolutionCZKernel_b2A2Low_sub_le hμ hsep)
        b2A2LowCZScale_nonneg
    _ = (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) *
        ((b2A2LowCZScale * b2A2LowSpatialCZConstant) / Real.vol x y) := by ring
    _ ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * ((C_K 4 : ℝ) / Real.vol x y) :=

      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right b2A2LowCZScale_mul_spatial_le_cK measureReal_nonneg)
        hfactor

/-- Left-variable quarter-Hölder field for the scaled literal low B2A2 kernel. -/
theorem norm_convolutionCZKernel_b2A2LowScaledSymbol_left_sub_le_cK {μ : ℝ}
    (hμ : 0 < μ) {x x' y : TwoIndex} (hsep : 2 * dist x x' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b2A2LowScaledSymbol μ)) x y -
      convolutionCZKernel (periodicKernel2 (b2A2LowScaledSymbol μ)) x' y‖ ≤
      (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  rw [convolutionCZKernel_b2A2LowScaledSymbol,
    convolutionCZKernel_b2A2LowScaledSymbol, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos b2A2LowCZScale_pos]
  have hfactor : 0 ≤ (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) := by positivity
  calc
    b2A2LowCZScale * ‖convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x y -
        convolutionCZKernel (periodicKernel2 (b2A2LowSymbol μ)) x' y‖ ≤
      b2A2LowCZScale * ((dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
        (b2A2LowSpatialCZConstant / Real.vol x y)) :=
      mul_le_mul_of_nonneg_left (norm_convolutionCZKernel_b2A2Low_left_sub_le hμ hsep)
        b2A2LowCZScale_nonneg
    _ = (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
        ((b2A2LowCZScale * b2A2LowSpatialCZConstant) / Real.vol x y) := by ring
    _ ≤ (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) * ((C_K 4 : ℝ) / Real.vol x y) :=

      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right b2A2LowCZScale_mul_spatial_le_cK measureReal_nonneg)
        hfactor

/-- Actual two-sided CZ instance for the scaled literal low B2A2 kernel. -/
theorem isTwoSidedKernel_b2A2LowScaledSymbol {μ : ℝ} (hμ : 0 < μ) :
    IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b2A2LowScaledSymbol μ))) where
  measurable_K := measurable_of_countable _
  norm_K_le_vol_inv := norm_convolutionCZKernel_b2A2LowScaledSymbol_le_cK hμ
  norm_K_sub_le := norm_convolutionCZKernel_b2A2LowScaledSymbol_sub_le_cK hμ
  enorm_K_sub_le' {x x' y} hsep := by
    simp_rw [← ofReal_norm, ← ofReal_vol, ← ENNReal.ofReal_coe_nnreal, edist_dist]
    calc
      _ ≤ ENNReal.ofReal ((dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
          (C_K 4 / Real.vol x y)) := by
        gcongr
        exact norm_convolutionCZKernel_b2A2LowScaledSymbol_left_sub_le_cK hμ hsep
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul']
        swap
        · exact div_nonneg NNReal.zero_le_coe measureReal_nonneg
        gcongr
        · rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_div_le (by positivity)) (by norm_num)
        · exact ENNReal.ofReal_div_le measureReal_nonneg

lemma continuous_b2A2LowScaledSymbol {μ : ℝ} (hμ : 0 < μ) :
    Continuous (Function.uncurry (b2A2LowScaledSymbol μ)) := by
  exact continuous_const.mul (smoothPeriodicLow_b2A2LowSymbol hμ).smooth.continuous

lemma norm_b2A2LowSymbol_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b2A2LowSymbol μ x y‖ ≤ 1 := by
  rw [b2A2LowSymbol, norm_mul]
  calc
    _ ≤ 1 * 1 := mul_le_mul (norm_b1A2LowCutoff_le_one x y)
      (norm_periodicB2A2Coefficient_le_one hμ x y) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Nonnegative real bound for the scaled literal low symbol. -/
noncomputable def b2A2LowScaledSymbolBound : ℝ≥0 :=
  ⟨b2A2LowCZScale, b2A2LowCZScale_nonneg⟩

lemma norm_b2A2LowScaledSymbol_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b2A2LowScaledSymbol μ x y‖ ≤ b2A2LowScaledSymbolBound := by
  change ‖(b2A2LowCZScale : ℂ) * b2A2LowSymbol μ x y‖ ≤ b2A2LowCZScale
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b2A2LowCZScale_pos]
  calc
    b2A2LowCZScale * ‖b2A2LowSymbol μ x y‖ ≤ b2A2LowCZScale * 1 :=
      mul_le_mul_of_nonneg_left (norm_b2A2LowSymbol_le_one hμ x y)
        b2A2LowCZScale_nonneg
    _ = b2A2LowCZScale := mul_one _

lemma summable_periodicKernel2_b2A2LowScaledSymbol {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b2A2LowScaledSymbol μ)) := by
  rw [show periodicKernel2 (b2A2LowScaledSymbol μ) = fun n =>
    (b2A2LowCZScale : ℂ) * periodicKernel2 (b2A2LowSymbol μ) n by
      funext n
      exact periodicKernel2_b2A2LowScaledSymbol μ n]
  exact (summable_periodicKernel2_b2A2LowSymbol hμ).mul_left _

/-- Exact scalar action of the scaled low Fourier kernel on raw convolution. -/
theorem kernelConvolution_b2A2LowScaledSymbol (μ : ℝ)
    (f : TwoIndex → ℂ) (x : TwoIndex) :
    kernelConvolution (periodicKernel2 (b2A2LowScaledSymbol μ)) f x =
      (b2A2LowCZScale : ℂ) *
        kernelConvolution (periodicKernel2 (b2A2LowSymbol μ)) f x := by
  unfold kernelConvolution
  calc
    (∑' y, periodicKernel2 (b2A2LowScaledSymbol μ) (x - y) * f y) =
        ∑' y, (b2A2LowCZScale : ℂ) *
          (periodicKernel2 (b2A2LowSymbol μ) (x - y) * f y) := by
      apply tsum_congr
      intro y
      rw [periodicKernel2_b2A2LowScaledSymbol]
      ring
    _ = (b2A2LowCZScale : ℂ) *
        ∑' y, periodicKernel2 (b2A2LowSymbol μ) (x - y) * f y := tsum_mul_left

/-- Weak-(1,1) estimate for the scaled low B2A2 kernel, including the diagonal. -/
theorem hasWeakType_one_one_b2A2LowScaledSymbol {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (periodicKernel2 (b2A2LowScaledSymbol μ))) 1 1
      Measure.count Measure.count
      (2 * ((C10_0_3 4 : ℝ≥0∞) + b2A2LowScaledSymbolBound)) := by
  letI : Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4) :=
    twoIndexCountIsDoubling
  letI : IsTwoSidedKernel 4 (convolutionCZKernel
    (periodicKernel2 (b2A2LowScaledSymbol μ))) :=
    isTwoSidedKernel_b2A2LowScaledSymbol hμ
  apply hasWeakType_one_one_periodicKernel2_of_cz _
    (continuous_b2A2LowScaledSymbol hμ)
    (summable_periodicKernel2_b2A2LowScaledSymbol hμ)
    b2A2LowScaledSymbolBound
    (fun x _ y _ => norm_b2A2LowScaledSymbol_le hμ x y)
  have hscale : b2A2LowCZScale ≤ 1 := b2A2LowCZScale_le_one
  have hB : b2A2LowScaledSymbolBound ≤ (1 : ℝ≥0) := by
    apply Subtype.coe_le_coe.mp
    exact hscale
  calc
    (b2A2LowScaledSymbolBound : ℝ≥0∞) +
        (b2A2LowScaledSymbolBound : ℝ≥0∞) ≤ 1 + 1 :=
      add_le_add (by exact_mod_cast hB) (by exact_mod_cast hB)
    _ ≤ (C_Ts 4 : ℝ≥0∞) := by norm_num [C_Ts]

/-- Finite mass-independent weak constant after unscaling the low endpoint. -/
noncomputable def b2A2LowWeakConstant : ℝ≥0∞ :=
  2 * ((C10_0_3 4 : ℝ≥0∞) / ENNReal.ofReal b2A2LowCZScale + 1)

lemma b2A2LowWeakConstant_ne_top : b2A2LowWeakConstant ≠ (∞ : ℝ≥0∞) := by
  have hε0 : ENNReal.ofReal b2A2LowCZScale ≠ 0 :=
    (ENNReal.ofReal_pos.mpr b2A2LowCZScale_pos).ne'
  have hC : (C10_0_3 4 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by finiteness
  have hdiv : (C10_0_3 4 : ℝ≥0∞) / ENNReal.ofReal b2A2LowCZScale ≠ (∞ : ℝ≥0∞) :=
    ENNReal.div_ne_top hC hε0
  unfold b2A2LowWeakConstant
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hdiv, by norm_num⟩)

lemma enorm_inv_b2A2LowCZScale_mul_scaledWeakConstant :
    ‖((b2A2LowCZScale : ℂ)⁻¹)‖ₑ *
      (2 * ((C10_0_3 4 : ℝ≥0∞) + b2A2LowScaledSymbolBound)) =
    b2A2LowWeakConstant := by
  have hnorm : ‖((b2A2LowCZScale : ℂ)⁻¹)‖ₑ =
      (ENNReal.ofReal b2A2LowCZScale)⁻¹ := by
    simp only [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos b2A2LowCZScale_pos,
      ENNReal.ofReal_inv_of_pos b2A2LowCZScale_pos]
  have hB : (b2A2LowScaledSymbolBound : ℝ≥0∞) =
      ENNReal.ofReal b2A2LowCZScale := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hE0 : ENNReal.ofReal b2A2LowCZScale ≠ 0 :=
    (ENNReal.ofReal_pos.mpr b2A2LowCZScale_pos).ne'
  have hEtop : ENNReal.ofReal b2A2LowCZScale ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  rw [hnorm, hB, b2A2LowWeakConstant]
  calc
    (ENNReal.ofReal b2A2LowCZScale)⁻¹ *
        (2 * ((C10_0_3 4 : ℝ≥0∞) + ENNReal.ofReal b2A2LowCZScale)) =
      2 * ((C10_0_3 4 : ℝ≥0∞) / ENNReal.ofReal b2A2LowCZScale +
        (ENNReal.ofReal b2A2LowCZScale)⁻¹ * ENNReal.ofReal b2A2LowCZScale) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hE0 hEtop]

/-- Scalar inversion restores the literal unscaled low B2A2 convolution. -/
theorem invScale_smul_kernelConvolution_b2A2LowScaledSymbol (μ : ℝ) :
    ((b2A2LowCZScale : ℂ)⁻¹) •
      kernelConvolution (periodicKernel2 (b2A2LowScaledSymbol μ)) =
    kernelConvolution (periodicKernel2 (b2A2LowSymbol μ)) := by
  have hs : (b2A2LowCZScale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr b2A2LowCZScale_pos.ne'
  funext f x
  simp only [Pi.smul_apply, smul_eq_mul, kernelConvolution_b2A2LowScaledSymbol,
    ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- **Mass-uniform raw weak-(1,1) endpoint for the literal low B2A2 kernel. -/
theorem hasWeakType_one_one_b2A2LowSymbol_actual {μ : ℝ} (hμ : 0 < μ) :
    IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b2A2LowScaledSymbol μ))) ∧
    HasWeakType (kernelConvolution (periodicKernel2 (b2A2LowSymbol μ))) 1 1
      Measure.count Measure.count b2A2LowWeakConstant := by
  have hscaled := hasWeakType_one_one_b2A2LowScaledSymbol hμ
  have hback := hscaled.const_smul' (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    ((b2A2LowCZScale : ℂ)⁻¹)
  rw [invScale_smul_kernelConvolution_b2A2LowScaledSymbol,
    enorm_inv_b2A2LowCZScale_mul_scaledWeakConstant] at hback
  exact ⟨isTwoSidedKernel_b2A2LowScaledSymbol hμ, hback⟩

/-- **Mass-uniform raw weak-(1,1) endpoint for full untruncated B2A2.**
The high strong companion and the newly proved low endpoint are assembled
with their exact kernel decomposition. -/
theorem hasWeakType_one_one_periodicB2A2Kernel_mass_uniform {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (periodicB2A2Kernel μ)) 1 1
      Measure.count Measure.count
      (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)) :=
  hasWeakType_one_one_periodicB2A2Kernel_of_low hμ
    (hasWeakType_one_one_b2A2LowSymbol_actual hμ).2

/-- The full raw endpoint is nonvacuous: its mass-independent constant is finite. -/
lemma periodicB2A2WeakConstant_ne_top :
    2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant) ≠
      (∞ : ℝ≥0∞) := by
  apply ENNReal.mul_ne_top (by norm_num)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, b2A2LowWeakConstant_ne_top⟩

end
end SquareIce.MassiveMultiplier
