import SquareIce.Analysis.B1A2LowModelZeroCZ

/-!
# Mass-uniform angular bounds for the zero low-frequency model

The unweighted second derivatives of the local Riesz factor blow up at zero as
`μ → 0`. This file proves the correct angularly weighted bounds instead. No
Fourier or Calderón--Zygmund endpoint is asserted here.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

private lemma abs_mul_l1Radius_le_two_quadratic (x y : ℝ) :
    |x| * (|x| + |y|) ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
    sq_nonneg (|x| - |y|)]

/-- First angular bound for the exact local Riesz derivative. -/
lemma l1Radius_mul_norm_b1A2LocalRieszDx_le_of_denominator {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (|x| + |y|) * ‖b1A2LocalRieszDx μ x y‖ ≤ (2 * Real.pi) ^ 2 := by
  have hp := b1A2LocalDenominator_pos hμ x y
  have hxS := abs_mul_l1Radius_le_two_quadratic x y
  have hs : |Real.sin (2 * Real.pi * x)| ≤ (2 * Real.pi) * |x| := by
    calc
      _ ≤ |2 * Real.pi * x| := Real.abs_sin_le_abs
      _ = (2 * Real.pi) * |x| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (|x| + |y|) *
        (2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * x)| /
          b1A2LocalDenominator μ x y) :=
      mul_le_mul_of_nonneg_left (norm_b1A2LocalRieszDx_le hμ x y) (by positivity)
    _ ≤ (|x| + |y|) *
        (2 * (2 * Real.pi) * ((2 * Real.pi) * |x|) /
          b1A2LocalDenominator μ x y) := by
      gcongr
    _ = 2 * (2 * Real.pi) ^ 2 *
        ((|x| * (|x| + |y|)) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 2 * (2 * Real.pi) ^ 2 *
        ((2 * (x ^ 2 + y ^ 2)) / b1A2LocalDenominator μ x y) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hxS hp.le) (by positivity)
    _ = 4 * (2 * Real.pi) ^ 2 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 4 * (2 * Real.pi) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (2 * Real.pi) ^ 2 := by ring

/-- The transverse first derivative has the same angular bound. -/
lemma l1Radius_mul_norm_b1A2LocalRieszDy_le_of_denominator {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (|x| + |y|) * ‖b1A2LocalRieszDy μ x y‖ ≤ (2 * Real.pi) ^ 2 := by
  have hp := b1A2LocalDenominator_pos hμ x y
  have hyS : |y| * (|x| + |y|) ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
      sq_nonneg (|x| - |y|)]
  have hs : |Real.sin (2 * Real.pi * y)| ≤ (2 * Real.pi) * |y| := by
    calc
      _ ≤ |2 * Real.pi * y| := Real.abs_sin_le_abs
      _ = (2 * Real.pi) * |y| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (|x| + |y|) *
        (2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * y)| /
          b1A2LocalDenominator μ x y) :=
      mul_le_mul_of_nonneg_left (norm_b1A2LocalRieszDy_le hμ x y) (by positivity)
    _ ≤ (|x| + |y|) *
        (2 * (2 * Real.pi) * ((2 * Real.pi) * |y|) /
          b1A2LocalDenominator μ x y) := by
      gcongr
    _ = 2 * (2 * Real.pi) ^ 2 *
        ((|y| * (|x| + |y|)) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 2 * (2 * Real.pi) ^ 2 *
        ((2 * (x ^ 2 + y ^ 2)) / b1A2LocalDenominator μ x y) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hyS hp.le) (by positivity)
    _ = 4 * (2 * Real.pi) ^ 2 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 4 * (2 * Real.pi) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (2 * Real.pi) ^ 2 := by ring

/-- Quadratically weighted second derivatives, uniform in mass. -/
lemma quadratic_mul_norm_b1A2LocalRieszDxx_le_of_denominator {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDxx μ x y‖ ≤
      (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 := by
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (x ^ 2 + y ^ 2) * (10 * (2 * Real.pi) ^ 2 /
        b1A2LocalDenominator μ x y) :=
      mul_le_mul_of_nonneg_left (norm_b1A2LocalRieszDxx_le hμ x y) (by positivity)
    _ = 10 * (2 * Real.pi) ^ 2 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 10 * (2 * Real.pi) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 := by ring

lemma quadratic_mul_norm_b1A2LocalRieszDyy_le_of_denominator {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDyy μ x y‖ ≤
      (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 := by
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (x ^ 2 + y ^ 2) * (10 * (2 * Real.pi) ^ 2 /
        b1A2LocalDenominator μ x y) :=
      mul_le_mul_of_nonneg_left (norm_b1A2LocalRieszDyy_le hμ x y) (by positivity)
    _ = 10 * (2 * Real.pi) ^ 2 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 10 * (2 * Real.pi) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 := by ring

lemma quadratic_mul_norm_b1A2LocalRieszDxy_le_of_denominator {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDxy μ x y‖ ≤
      3 * (2 * Real.pi) ^ 2 := by
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (x ^ 2 + y ^ 2) * (12 * (2 * Real.pi) ^ 2 /
        b1A2LocalDenominator μ x y) :=
      mul_le_mul_of_nonneg_left (norm_b1A2LocalRieszDxy_le hμ x y) (by positivity)
    _ = 12 * (2 * Real.pi) ^ 2 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 12 * (2 * Real.pi) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 3 * (2 * Real.pi) ^ 2 := by ring

/-- All five estimates on the literal tight-cutoff core. -/
theorem b1A2LocalRiesz_angular_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    (|x| + |y|) * ‖b1A2LocalRieszDx μ x y‖ ≤ (2 * Real.pi) ^ 2 ∧
    (|x| + |y|) * ‖b1A2LocalRieszDy μ x y‖ ≤ (2 * Real.pi) ^ 2 ∧
    (x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDxx μ x y‖ ≤
      (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 ∧
    (x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDyy μ x y‖ ≤
      (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 ∧
    (x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDxy μ x y‖ ≤
      3 * (2 * Real.pi) ^ 2 := by
  have hD := b1A2LocalDenominator_core_lower hμ hx hy hρ
  exact ⟨l1Radius_mul_norm_b1A2LocalRieszDx_le_of_denominator hμ hD,
    l1Radius_mul_norm_b1A2LocalRieszDy_le_of_denominator hμ hD,
    quadratic_mul_norm_b1A2LocalRieszDxx_le_of_denominator hμ hD,
    quadratic_mul_norm_b1A2LocalRieszDyy_le_of_denominator hμ hD,
    quadratic_mul_norm_b1A2LocalRieszDxy_le_of_denominator hμ hD⟩

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

private lemma partialX_const_mul_high (c : ℂ) (f : ℝ → ℝ → ℂ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    partialX (fun x y => c * f x y) = fun x y => c * partialX f x y := by
  have hc : partialX (fun _ _ : ℝ => c) = fun _ _ => 0 := by
    funext x y
    change (fderiv ℝ (fun _ : ℝ × ℝ => c) (x, y)) (1, 0) = 0
    simp
  rw [partialX_mul_high contDiff_const hf, hc]
  funext x y
  simp

private lemma partialY_const_mul_high (c : ℂ) (f : ℝ → ℝ → ℂ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    partialY (fun x y => c * f x y) = fun x y => c * partialY f x y := by
  have hc : partialY (fun _ _ : ℝ => c) = fun _ _ => 0 := by
    funext x y
    change (fderiv ℝ (fun _ : ℝ × ℝ => c) (x, y)) (0, 1) = 0
    simp
  rw [partialY_mul_high contDiff_const hf, hc]
  funext x y
  simp

private lemma partialX_two_b1A2LocalRiesz {μ : ℝ} (hμ : 0 < μ) :
    partialX (fun x y => 2 * b1A2LocalRiesz μ x y) =
      fun x y => 2 * b1A2LocalRieszDx μ x y := by
  rw [partialX_const_mul_high, partialX_b1A2LocalRiesz hμ]
  exact contDiff_b1A2LocalRiesz hμ

private lemma partialY_two_b1A2LocalRiesz {μ : ℝ} (hμ : 0 < μ) :
    partialY (fun x y => 2 * b1A2LocalRiesz μ x y) =
      fun x y => 2 * b1A2LocalRieszDy μ x y := by
  rw [partialY_const_mul_high, partialY_b1A2LocalRiesz hμ]
  exact contDiff_b1A2LocalRiesz hμ

private lemma contDiff_b1A2LocalRieszDx' {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
  rw [← partialX_b1A2LocalRiesz hμ]
  exact contDiff_partialX (contDiff_b1A2LocalRiesz hμ)

private lemma contDiff_b1A2LocalRieszDy' {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDy μ)) := by
  rw [← partialY_b1A2LocalRiesz hμ]
  exact contDiff_partialY (contDiff_b1A2LocalRiesz hμ)

private lemma partialX_two_b1A2LocalRieszDx {μ : ℝ} (hμ : 0 < μ) :
    partialX (fun x y => 2 * b1A2LocalRieszDx μ x y) =
      fun x y => 2 * b1A2LocalRieszDxx μ x y := by
  rw [partialX_const_mul_high _ _ (contDiff_b1A2LocalRieszDx' hμ),
    partialX_b1A2LocalRieszDx hμ]

private lemma partialY_two_b1A2LocalRieszDy {μ : ℝ} (hμ : 0 < μ) :
    partialY (fun x y => 2 * b1A2LocalRieszDy μ x y) =
      fun x y => 2 * b1A2LocalRieszDyy μ x y := by
  rw [partialY_const_mul_high _ _ (contDiff_b1A2LocalRieszDy' hμ),
    partialY_b1A2LocalRieszDy hμ]

private lemma partialY_two_b1A2LocalRieszDx {μ : ℝ} (hμ : 0 < μ) :
    partialY (fun x y => 2 * b1A2LocalRieszDx μ x y) =
      fun x y => 2 * b1A2LocalRieszDxy μ x y := by
  rw [partialY_const_mul_high _ _ (contDiff_b1A2LocalRieszDx' hμ),
    partialY_b1A2LocalRieszDx hμ]

/-- On the open cutoff core, the literal model and twice the Riesz factor have
identical derivative towers through order two. -/
lemma b1A2LowModelZero_derivatives_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    b1A2LowModelZero μ x y = 2 * b1A2LocalRiesz μ x y ∧
    partialX (b1A2LowModelZero μ) x y = 2 * b1A2LocalRieszDx μ x y ∧
    partialY (b1A2LowModelZero μ) x y = 2 * b1A2LocalRieszDy μ x y ∧
    partialX (partialX (b1A2LowModelZero μ)) x y =
      2 * b1A2LocalRieszDxx μ x y ∧
    partialY (partialY (b1A2LowModelZero μ)) x y =
      2 * b1A2LocalRieszDyy μ x y ∧
    partialY (partialX (b1A2LowModelZero μ)) x y =
      2 * b1A2LocalRieszDxy μ x y := by
  have hopen : IsOpen {p : ℝ × ℝ | b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt contDiff_b1A2LowCutoffRho.continuous continuous_const
  have heq (u v : ℝ) (hu : b1A2LowCutoffRho u v < (1 / 16 : ℝ)) :
      Function.uncurry (b1A2LowModelZero μ) =ᶠ[𝓝 (u, v)]
        Function.uncurry (fun x y => 2 * b1A2LocalRiesz μ x y) := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    change b1A2LowCutoff p.1 p.2 * (2 * b1A2LocalRiesz μ p.1 p.2) =
      2 * b1A2LocalRiesz μ p.1 p.2
    rw [b1A2LowCutoff, b1A2LowCutoffReal_eq_one hp.le]
    simp
  have hxev : Function.uncurry (partialX (b1A2LowModelZero μ)) =ᶠ[𝓝 (x, y)]
      Function.uncurry (partialX (fun x y => 2 * b1A2LocalRiesz μ x y)) := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialX_congr_phase (heq p.1 p.2 hp)
  have hyev : Function.uncurry (partialY (b1A2LowModelZero μ)) =ᶠ[𝓝 (x, y)]
      Function.uncurry (partialY (fun x y => 2 * b1A2LocalRiesz μ x y)) := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialY_congr_phase (heq p.1 p.2 hp)
  have h0 : b1A2LowModelZero μ x y = 2 * b1A2LocalRiesz μ x y := by
    exact heq x y hρ |>.eq_of_nhds
  have hx := partialX_congr_phase (heq x y hρ)
  have hy := partialY_congr_phase (heq x y hρ)
  rw [partialX_two_b1A2LocalRiesz hμ] at hx hxev
  rw [partialY_two_b1A2LocalRiesz hμ] at hy hyev
  have hxx := partialX_congr_phase hxev
  have hyy := partialY_congr_phase hyev
  have hxy := partialY_congr_phase hxev
  rw [partialX_two_b1A2LocalRieszDx hμ] at hxx
  rw [partialY_two_b1A2LocalRieszDy hμ] at hyy
  rw [partialY_two_b1A2LocalRieszDx hμ] at hxy
  exact ⟨h0, hx, hy, hxx, hyy, hxy⟩

/-- The actual zero low model satisfies explicit mass-uniform angular bounds of
orders zero, one and two on the cutoff core. -/
theorem b1A2LowModelZero_angular_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    ‖b1A2LowModelZero μ x y‖ ≤ 2 ∧
    (|x| + |y|) * ‖partialX (b1A2LowModelZero μ) x y‖ ≤
      2 * (2 * Real.pi) ^ 2 ∧
    (|x| + |y|) * ‖partialY (b1A2LowModelZero μ) x y‖ ≤
      2 * (2 * Real.pi) ^ 2 ∧
    (x ^ 2 + y ^ 2) * ‖partialX (partialX (b1A2LowModelZero μ)) x y‖ ≤
      5 * (2 * Real.pi) ^ 2 ∧
    (x ^ 2 + y ^ 2) * ‖partialY (partialY (b1A2LowModelZero μ)) x y‖ ≤
      5 * (2 * Real.pi) ^ 2 ∧
    (x ^ 2 + y ^ 2) * ‖partialY (partialX (b1A2LowModelZero μ)) x y‖ ≤
      6 * (2 * Real.pi) ^ 2 := by
  obtain ⟨hdx, hdy, hdxx, hdyy, hdxy⟩ := b1A2LocalRiesz_angular_core hμ hx hy hρ
  obtain ⟨h0, hxd, hyd, hxxd, hyyd, hxyd⟩ := b1A2LowModelZero_derivatives_core hμ hρ
  refine ⟨norm_b1A2LowModelZero_le_two hμ x y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxd]
    calc
      _ = 2 * ((|x| + |y|) * ‖b1A2LocalRieszDx μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * (2 * Real.pi) ^ 2 := mul_le_mul_of_nonneg_left hdx (by norm_num)
  · rw [hyd]
    calc
      _ = 2 * ((|x| + |y|) * ‖b1A2LocalRieszDy μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * (2 * Real.pi) ^ 2 := mul_le_mul_of_nonneg_left hdy (by norm_num)
  · rw [hxxd]
    calc
      _ = 2 * ((x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDxx μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * ((5 / 2 : ℝ) * (2 * Real.pi) ^ 2) :=
        mul_le_mul_of_nonneg_left hdxx (by norm_num)
      _ = 5 * (2 * Real.pi) ^ 2 := by ring
  · rw [hyyd]
    calc
      _ = 2 * ((x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDyy μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * ((5 / 2 : ℝ) * (2 * Real.pi) ^ 2) :=
        mul_le_mul_of_nonneg_left hdyy (by norm_num)
      _ = 5 * (2 * Real.pi) ^ 2 := by ring
  · rw [hxyd]
    calc
      _ = 2 * ((x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDxy μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * (3 * (2 * Real.pi) ^ 2) :=
        mul_le_mul_of_nonneg_left hdxy (by norm_num)
      _ = 6 * (2 * Real.pi) ^ 2 := by ring

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

/-- Fixed second-order data for the mass-independent cutoff. -/
lemma exists_b1A2LowCutoff_secondOrder_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x y, ‖b1A2LowCutoff x y‖ ≤ K) ∧
      (∀ x y, ‖partialX b1A2LowCutoff x y‖ ≤ K) ∧
      (∀ x y, ‖partialY b1A2LowCutoff x y‖ ≤ K) ∧
      (∀ x y, ‖partialX (partialX b1A2LowCutoff) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialY b1A2LowCutoff) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialX b1A2LowCutoff) x y‖ ≤ K) := by
  let A := b1A2LowCutoff
  have hc := contDiff_b1A2LowCutoff
  have hdata := periodicMixedSecondOrder_of_contDiff hc
    periodic_x_b1A2LowCutoff periodic_y_b1A2LowCutoff
  obtain ⟨C0, h00, h0⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hc.continuous hdata.periodic_x_m hdata.periodic_y_m
  obtain ⟨Cx, hx0, hx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialX hc).continuous hdata.periodic_x_mx hdata.periodic_y_mx
  obtain ⟨Cy, hy0, hy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY hc).continuous
    (periodicX_partialY (hc.differentiable (by simp)) hdata.periodic_x_m)
    hdata.periodic_y_my
  obtain ⟨Cxx, hxx0, hxx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialX (contDiff_partialX hc)).continuous hdata.periodic_x_mx2
    (periodicY_partialX ((contDiff_partialX hc).differentiable (by simp))
      hdata.periodic_y_mx)
  obtain ⟨Cyy, hyy0, hyy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY (contDiff_partialY hc)).continuous
    (periodicX_partialY ((contDiff_partialY hc).differentiable (by simp))
      (periodicX_partialY (hc.differentiable (by simp)) hdata.periodic_x_m))
    (periodicY_partialY ((contDiff_partialY hc).differentiable (by simp))
      hdata.periodic_y_my)
  obtain ⟨Cxy, hxy0, hxy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY (contDiff_partialX hc)).continuous
    (periodicX_partialY ((contDiff_partialX hc).differentiable (by simp))
      hdata.periodic_x_mx)
    (periodicY_partialY ((contDiff_partialX hc).differentiable (by simp))
      hdata.periodic_y_mx)
  refine ⟨C0 + Cx + Cy + Cxx + Cyy + Cxy, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x y => (h0 x y).trans (by linarith)
  · exact fun x y => (hx x y).trans (by linarith)
  · exact fun x y => (hy x y).trans (by linarith)
  · exact fun x y => (hxx x y).trans (by linarith)
  · exact fun x y => (hyy x y).trans (by linarith)
  · exact fun x y => (hxy x y).trans (by linarith)

noncomputable def b1A2LowCutoffAngularBound : ℝ :=
  Classical.choose exists_b1A2LowCutoff_secondOrder_bound

lemma b1A2LowCutoffAngularBound_nonneg : 0 ≤ b1A2LowCutoffAngularBound :=
  (Classical.choose_spec exists_b1A2LowCutoff_secondOrder_bound).1
lemma norm_b1A2LowCutoff_le_angularBound (x y : ℝ) :
    ‖b1A2LowCutoff x y‖ ≤ b1A2LowCutoffAngularBound :=
  (Classical.choose_spec exists_b1A2LowCutoff_secondOrder_bound).2.1 x y
lemma norm_partialX_b1A2LowCutoff_le_angularBound (x y : ℝ) :
    ‖partialX b1A2LowCutoff x y‖ ≤ b1A2LowCutoffAngularBound :=
  (Classical.choose_spec exists_b1A2LowCutoff_secondOrder_bound).2.2.1 x y
lemma norm_partialY_b1A2LowCutoff_le_angularBound (x y : ℝ) :
    ‖partialY b1A2LowCutoff x y‖ ≤ b1A2LowCutoffAngularBound :=
  (Classical.choose_spec exists_b1A2LowCutoff_secondOrder_bound).2.2.2.1 x y
lemma norm_partialXX_b1A2LowCutoff_le_angularBound (x y : ℝ) :
    ‖partialX (partialX b1A2LowCutoff) x y‖ ≤ b1A2LowCutoffAngularBound :=
  (Classical.choose_spec exists_b1A2LowCutoff_secondOrder_bound).2.2.2.2.1 x y
lemma norm_partialYY_b1A2LowCutoff_le_angularBound (x y : ℝ) :
    ‖partialY (partialY b1A2LowCutoff) x y‖ ≤ b1A2LowCutoffAngularBound :=
  (Classical.choose_spec exists_b1A2LowCutoff_secondOrder_bound).2.2.2.2.2.1 x y
lemma norm_partialXY_b1A2LowCutoff_le_angularBound (x y : ℝ) :
    ‖partialY (partialX b1A2LowCutoff) x y‖ ≤ b1A2LowCutoffAngularBound :=
  (Classical.choose_spec exists_b1A2LowCutoff_secondOrder_bound).2.2.2.2.2.2 x y

/-- Exact first and second product formulas for the actual zero model. -/
lemma partialX_b1A2LowModelZero_formula {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2LowModelZero μ) = fun x y =>
      partialX b1A2LowCutoff x y * (2 * b1A2LocalRiesz μ x y) +
        b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y) := by
  change partialX (fun x y => b1A2LowCutoff x y *
    (2 * b1A2LocalRiesz μ x y)) = _
  rw [partialX_mul_high contDiff_b1A2LowCutoff
    (contDiff_const.mul (contDiff_b1A2LocalRiesz hμ)),
    partialX_two_b1A2LocalRiesz hμ]

lemma partialY_b1A2LowModelZero_formula {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2LowModelZero μ) = fun x y =>
      partialY b1A2LowCutoff x y * (2 * b1A2LocalRiesz μ x y) +
        b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y) := by
  change partialY (fun x y => b1A2LowCutoff x y *
    (2 * b1A2LocalRiesz μ x y)) = _
  rw [partialY_mul_high contDiff_b1A2LowCutoff
    (contDiff_const.mul (contDiff_b1A2LocalRiesz hμ)),
    partialY_two_b1A2LocalRiesz hμ]

lemma partialXX_b1A2LowModelZero_formula {μ : ℝ} (hμ : 0 < μ) :
    partialX (partialX (b1A2LowModelZero μ)) = fun x y =>
      partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y) +
        2 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y) +
        b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y) := by
  change partialX (partialX (fun x y => b1A2LowCutoff x y *
    (2 * b1A2LocalRiesz μ x y))) = _
  rw [partialXX_mul_phase contDiff_b1A2LowCutoff
    (contDiff_const.mul (contDiff_b1A2LocalRiesz hμ)),
    partialX_two_b1A2LocalRiesz hμ, partialX_two_b1A2LocalRieszDx hμ]

lemma partialYY_b1A2LowModelZero_formula {μ : ℝ} (hμ : 0 < μ) :
    partialY (partialY (b1A2LowModelZero μ)) = fun x y =>
      partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y) +
        2 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y) +
        b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y) := by
  change partialY (partialY (fun x y => b1A2LowCutoff x y *
    (2 * b1A2LocalRiesz μ x y))) = _
  rw [partialYY_mul_phase contDiff_b1A2LowCutoff
    (contDiff_const.mul (contDiff_b1A2LocalRiesz hμ)),
    partialY_two_b1A2LocalRiesz hμ, partialY_two_b1A2LocalRieszDy hμ]

lemma partialYX_b1A2LowModelZero_formula {μ : ℝ} (hμ : 0 < μ) :
    partialY (partialX (b1A2LowModelZero μ)) = fun x y =>
      partialY (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y) +
        partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y) +
        partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y) +
        b1A2LowCutoff x y * (2 * b1A2LocalRieszDxy μ x y) := by
  change partialY (partialX (fun x y => b1A2LowCutoff x y *
    (2 * b1A2LocalRiesz μ x y))) = _
  rw [partialYX_mul_phase contDiff_b1A2LowCutoff
    (contDiff_const.mul (contDiff_b1A2LocalRiesz hμ)),
    partialX_two_b1A2LocalRiesz hμ, partialY_two_b1A2LocalRiesz hμ,
    partialY_two_b1A2LocalRieszDx hμ]

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

/-- Quantitative transition bounds, with all mass dependence removed by the
positive lower bound on the local denominator. -/
lemma norm_partialX_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialX (b1A2LowModelZero μ) x y‖ ≤
      2 * b1A2LowCutoffAngularBound + 64 * (2 * Real.pi) := by
  rw [partialX_b1A2LowModelZero_formula hμ]
  calc
    _ ≤ ‖partialX b1A2LowCutoff x y * (2 * b1A2LocalRiesz μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y)‖ := norm_add_le _ _
    _ ≤ b1A2LowCutoffAngularBound * (2 * 1) +
        1 * (2 * (32 * (2 * Real.pi))) := by
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialX_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDx_middle hμ hD
    _ = 2 * b1A2LowCutoffAngularBound + 64 * (2 * Real.pi) := by ring

lemma norm_partialY_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialY (b1A2LowModelZero μ) x y‖ ≤
      2 * b1A2LowCutoffAngularBound + 64 * (2 * Real.pi) := by
  rw [partialY_b1A2LowModelZero_formula hμ]
  calc
    _ ≤ ‖partialY b1A2LowCutoff x y * (2 * b1A2LocalRiesz μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y)‖ := norm_add_le _ _
    _ ≤ b1A2LowCutoffAngularBound * (2 * 1) +
        1 * (2 * (32 * (2 * Real.pi))) := by
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialY_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDy_middle hμ hD
    _ = 2 * b1A2LowCutoffAngularBound + 64 * (2 * Real.pi) := by ring

lemma norm_partialXX_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialX (partialX (b1A2LowModelZero μ)) x y‖ ≤
      2 * b1A2LowCutoffAngularBound +
        128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
        320 * (2 * Real.pi) ^ 2 := by
  rw [partialXX_b1A2LowModelZero_formula hμ]
  calc
    _ ≤ ‖partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y)‖ +
        ‖2 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y)‖ := by
      linarith [norm_add_le
        (partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y) +
          2 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y))
        (b1A2LowCutoff x y * (2 * b1A2LocalRieszDxx μ x y)),
        norm_add_le
        (partialX (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y))
        (2 * partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y))]
    _ ≤ b1A2LowCutoffAngularBound * (2 * 1) +
        (2 * b1A2LowCutoffAngularBound) * (2 * (32 * (2 * Real.pi))) +
        1 * (2 * (160 * (2 * Real.pi) ^ 2)) := by
      apply add_le_add
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialXX_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact mul_nonneg (by norm_num) b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialX_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRieszDx_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDxx_middle hμ hD
    _ = 2 * b1A2LowCutoffAngularBound +
        128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
        320 * (2 * Real.pi) ^ 2 := by ring

lemma norm_partialYY_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialY (partialY (b1A2LowModelZero μ)) x y‖ ≤
      2 * b1A2LowCutoffAngularBound +
        128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
        320 * (2 * Real.pi) ^ 2 := by
  rw [partialYY_b1A2LowModelZero_formula hμ]
  calc
    _ ≤ ‖partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y)‖ +
        ‖2 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y)‖ := by
      linarith [norm_add_le
        (partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y) +
          2 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y))
        (b1A2LowCutoff x y * (2 * b1A2LocalRieszDyy μ x y)),
        norm_add_le
        (partialY (partialY b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y))
        (2 * partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y))]
    _ ≤ b1A2LowCutoffAngularBound * (2 * 1) +
        (2 * b1A2LowCutoffAngularBound) * (2 * (32 * (2 * Real.pi))) +
        1 * (2 * (160 * (2 * Real.pi) ^ 2)) := by
      apply add_le_add
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialYY_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact mul_nonneg (by norm_num) b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialY_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRieszDy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDyy_middle hμ hD
    _ = 2 * b1A2LowCutoffAngularBound +
        128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
        320 * (2 * Real.pi) ^ 2 := by ring

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

lemma norm_partialYX_b1A2LowModelZero_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖partialY (partialX (b1A2LowModelZero μ)) x y‖ ≤
      2 * b1A2LowCutoffAngularBound +
        128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
        384 * (2 * Real.pi) ^ 2 := by
  rw [partialYX_b1A2LowModelZero_formula hμ]
  calc
    _ ≤ ‖partialY (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y)‖ +
        ‖partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y)‖ +
        ‖partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y)‖ +
        ‖b1A2LowCutoff x y * (2 * b1A2LocalRieszDxy μ x y)‖ := by
      linarith [norm_add_le
        (partialY (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y) +
          partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y) +
          partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y))
        (b1A2LowCutoff x y * (2 * b1A2LocalRieszDxy μ x y)),
        norm_add_le
        (partialY (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y) +
          partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y))
        (partialY b1A2LowCutoff x y * (2 * b1A2LocalRieszDx μ x y)),
        norm_add_le
        (partialY (partialX b1A2LowCutoff) x y * (2 * b1A2LocalRiesz μ x y))
        (partialX b1A2LowCutoff x y * (2 * b1A2LocalRieszDy μ x y))]
    _ ≤ b1A2LowCutoffAngularBound * (2 * 1) +
        b1A2LowCutoffAngularBound * (2 * (32 * (2 * Real.pi))) +
        b1A2LowCutoffAngularBound * (2 * (32 * (2 * Real.pi))) +
        1 * (2 * (192 * (2 * Real.pi) ^ 2)) := by
      apply add_le_add
      apply add_le_add
      apply add_le_add
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialXY_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRiesz_le_one hμ x y
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialX_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRieszDy_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact b1A2LowCutoffAngularBound_nonneg
        · exact norm_partialY_b1A2LowCutoff_le_angularBound x y
        · exact norm_b1A2LocalRieszDx_middle hμ hD
      · simp only [norm_mul, norm_ofNat]
        gcongr
        · exact norm_b1A2LowCutoff_le_one x y
        · exact norm_b1A2LocalRieszDxy_middle hμ hD
    _ = 2 * b1A2LowCutoffAngularBound +
        128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
        384 * (2 * Real.pi) ^ 2 := by ring

/-- Beyond the cutoff support, the whole derivative tower vanishes locally. -/
lemma b1A2LowModelZero_derivatives_exterior (μ : ℝ) {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    b1A2LowModelZero μ x y = 0 ∧
    partialX (b1A2LowModelZero μ) x y = 0 ∧
    partialY (b1A2LowModelZero μ) x y = 0 ∧
    partialX (partialX (b1A2LowModelZero μ)) x y = 0 ∧
    partialY (partialY (b1A2LowModelZero μ)) x y = 0 ∧
    partialY (partialX (b1A2LowModelZero μ)) x y = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  have heq (u v : ℝ) (hu : (3 / 16 : ℝ) < b1A2LowCutoffRho u v) :
      Function.uncurry (b1A2LowModelZero μ) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    change b1A2LowCutoff p.1 p.2 * (2 * b1A2LocalRiesz μ p.1 p.2) = 0
    rw [b1A2LowCutoff, b1A2LowCutoffReal_eq_zero hp.le]
    simp
  have hxev : Function.uncurry (partialX (b1A2LowModelZero μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialX_zero_congr_phase (heq p.1 p.2 hp)
  have hyev : Function.uncurry (partialY (b1A2LowModelZero μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialY_zero_congr_phase (heq p.1 p.2 hp)
  have h0 : b1A2LowModelZero μ x y = 0 := (heq x y hρ).eq_of_nhds
  have hx := partialX_zero_congr_phase (heq x y hρ)
  have hy := partialY_zero_congr_phase (heq x y hρ)
  have hxx := partialX_zero_congr_phase hxev
  have hyy := partialY_zero_congr_phase hyev
  have hxy := partialY_zero_congr_phase hxev
  exact ⟨h0, hx, hy, hxx, hyy, hxy⟩

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

/-- Explicit mass-independent angular constants on the fundamental cell. -/
noncomputable def b1A2LowModelZeroAngularC1 : ℝ :=
  2 * (2 * Real.pi) ^ 2 +
    (2 * b1A2LowCutoffAngularBound + 64 * (2 * Real.pi))
noncomputable def b1A2LowModelZeroAngularC2 : ℝ :=
  5 * (2 * Real.pi) ^ 2 +
    (2 * b1A2LowCutoffAngularBound +
      128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
      320 * (2 * Real.pi) ^ 2)
noncomputable def b1A2LowModelZeroAngularCxy : ℝ :=
  6 * (2 * Real.pi) ^ 2 +
    (2 * b1A2LowCutoffAngularBound +
      128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
      384 * (2 * Real.pi) ^ 2)

lemma b1A2LowModelZeroAngularC1_nonneg : 0 ≤ b1A2LowModelZeroAngularC1 := by
  have hK := b1A2LowCutoffAngularBound_nonneg
  unfold b1A2LowModelZeroAngularC1
  positivity
lemma b1A2LowModelZeroAngularC2_nonneg : 0 ≤ b1A2LowModelZeroAngularC2 := by
  have hK := b1A2LowCutoffAngularBound_nonneg
  unfold b1A2LowModelZeroAngularC2
  positivity
lemma b1A2LowModelZeroAngularCxy_nonneg : 0 ≤ b1A2LowModelZeroAngularCxy := by
  have hK := b1A2LowCutoffAngularBound_nonneg
  unfold b1A2LowModelZeroAngularCxy
  positivity

/-- **Mass-uniform angular estimates for the literal zero model on the whole
fundamental cell.**  The core bounds control the mass singularity; the middle
bounds use only the fixed positive denominator there; the exterior is zero. -/
theorem b1A2LowModelZero_angular_cell {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b1A2LowModelZero μ x y‖ ≤ 2 ∧
    (|x| + |y|) * ‖partialX (b1A2LowModelZero μ) x y‖ ≤
      b1A2LowModelZeroAngularC1 ∧
    (|x| + |y|) * ‖partialY (b1A2LowModelZero μ) x y‖ ≤
      b1A2LowModelZeroAngularC1 ∧
    (x ^ 2 + y ^ 2) * ‖partialX (partialX (b1A2LowModelZero μ)) x y‖ ≤
      b1A2LowModelZeroAngularC2 ∧
    (x ^ 2 + y ^ 2) * ‖partialY (partialY (b1A2LowModelZero μ)) x y‖ ≤
      b1A2LowModelZeroAngularC2 ∧
    (x ^ 2 + y ^ 2) * ‖partialY (partialX (b1A2LowModelZero μ)) x y‖ ≤
      b1A2LowModelZeroAngularCxy := by
  have hK := b1A2LowCutoffAngularBound_nonneg
  have hB1 : 0 ≤ 2 * b1A2LowCutoffAngularBound + 64 * (2 * Real.pi) := by
    positivity
  have hB2 : 0 ≤ 2 * b1A2LowCutoffAngularBound +
      128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
      320 * (2 * Real.pi) ^ 2 := by
    positivity
  have hBxy : 0 ≤ 2 * b1A2LowCutoffAngularBound +
      128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
      384 * (2 * Real.pi) ^ 2 := by
    positivity
  have hS : |x| + |y| ≤ 1 := by linarith
  have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by
    have hprod : 0 ≤ (1 / 2 - |x|) * (1 / 2 + |x|) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_abs x]
  have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) := by
    have hprod : 0 ≤ (1 / 2 - |y|) * (1 / 2 + |y|) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_abs y]
  have hq : x ^ 2 + y ^ 2 ≤ 1 := by linarith
  by_cases hc : b1A2LowCutoffRho x y < (1 / 16 : ℝ)
  · obtain ⟨h0, hxd, hyd, hxxd, hyyd, hxyd⟩ :=
      b1A2LowModelZero_angular_core hμ hx hy hc
    refine ⟨h0, hxd.trans ?_, hyd.trans ?_, hxxd.trans ?_, hyyd.trans ?_, hxyd.trans ?_⟩
    · unfold b1A2LowModelZeroAngularC1
      linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
    · unfold b1A2LowModelZeroAngularC1
      linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
    · unfold b1A2LowModelZeroAngularC2
      linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
    · unfold b1A2LowModelZeroAngularC2
      linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
    · unfold b1A2LowModelZeroAngularCxy
      linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
  by_cases he : (3 / 16 : ℝ) < b1A2LowCutoffRho x y
  · obtain ⟨h0, hx0, hy0, hxx0, hyy0, hxy0⟩ :=
      b1A2LowModelZero_derivatives_exterior μ he
    rw [h0, hx0, hy0, hxx0, hyy0, hxy0]
    simp only [norm_zero, mul_zero]
    exact ⟨by norm_num, b1A2LowModelZeroAngularC1_nonneg,
      b1A2LowModelZeroAngularC1_nonneg, b1A2LowModelZeroAngularC2_nonneg,
      b1A2LowModelZeroAngularC2_nonneg, b1A2LowModelZeroAngularCxy_nonneg⟩
  have hlo : (1 / 16 : ℝ) ≤ b1A2LowCutoffRho x y := le_of_not_gt hc
  have hhi : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := le_of_not_gt he
  have hD := b1A2LocalDenominator_middle_lower hμ hx hy hlo hhi
  refine ⟨norm_b1A2LowModelZero_le_two hμ x y, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ ‖partialX (b1A2LowModelZero μ) x y‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hS (norm_nonneg (partialX (b1A2LowModelZero μ) x y))
      _ ≤ 2 * b1A2LowCutoffAngularBound + 64 * (2 * Real.pi) :=
        norm_partialX_b1A2LowModelZero_middle hμ hD
      _ ≤ b1A2LowModelZeroAngularC1 := by
        unfold b1A2LowModelZeroAngularC1
        linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
  · calc
      _ ≤ ‖partialY (b1A2LowModelZero μ) x y‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hS (norm_nonneg (partialY (b1A2LowModelZero μ) x y))
      _ ≤ 2 * b1A2LowCutoffAngularBound + 64 * (2 * Real.pi) :=
        norm_partialY_b1A2LowModelZero_middle hμ hD
      _ ≤ b1A2LowModelZeroAngularC1 := by
        unfold b1A2LowModelZeroAngularC1
        linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
  · calc
      _ ≤ ‖partialX (partialX (b1A2LowModelZero μ)) x y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hq
          (norm_nonneg (partialX (partialX (b1A2LowModelZero μ)) x y))
      _ ≤ 2 * b1A2LowCutoffAngularBound +
          128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
          320 * (2 * Real.pi) ^ 2 := norm_partialXX_b1A2LowModelZero_middle hμ hD
      _ ≤ b1A2LowModelZeroAngularC2 := by
        unfold b1A2LowModelZeroAngularC2
        linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
  · calc
      _ ≤ ‖partialY (partialY (b1A2LowModelZero μ)) x y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hq
          (norm_nonneg (partialY (partialY (b1A2LowModelZero μ)) x y))
      _ ≤ 2 * b1A2LowCutoffAngularBound +
          128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
          320 * (2 * Real.pi) ^ 2 := norm_partialYY_b1A2LowModelZero_middle hμ hD
      _ ≤ b1A2LowModelZeroAngularC2 := by
        unfold b1A2LowModelZeroAngularC2
        linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]
  · calc
      _ ≤ ‖partialY (partialX (b1A2LowModelZero μ)) x y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hq
          (norm_nonneg (partialY (partialX (b1A2LowModelZero μ)) x y))
      _ ≤ 2 * b1A2LowCutoffAngularBound +
          128 * b1A2LowCutoffAngularBound * (2 * Real.pi) +
          384 * (2 * Real.pi) ^ 2 := norm_partialYX_b1A2LowModelZero_middle hμ hD
      _ ≤ b1A2LowModelZeroAngularCxy := by
        unfold b1A2LowModelZeroAngularCxy
        linarith [hB1, hB2, hBxy, sq_nonneg (2 * Real.pi)]

end
end SquareIce.MassiveMultiplier

#print axioms SquareIce.MassiveMultiplier.b1A2LocalRiesz_angular_core
#print axioms SquareIce.MassiveMultiplier.b1A2LowModelZero_derivatives_core
#print axioms SquareIce.MassiveMultiplier.b1A2LowModelZero_angular_core
#print axioms SquareIce.MassiveMultiplier.partialXX_b1A2LowModelZero_formula
#print axioms SquareIce.MassiveMultiplier.norm_partialXX_b1A2LowModelZero_middle
#print axioms SquareIce.MassiveMultiplier.b1A2LowModelZero_angular_cell
