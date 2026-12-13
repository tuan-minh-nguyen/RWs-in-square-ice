import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Positivity

/-!
# The square-ice transverse multiplier

This file proves the exact algebraic multiplier calculation and its pointwise
and finite-spectral-sum bounds. It does not construct a translation spectral
measure. A spectral measure, when supplied by another module, must therefore
only provide the integration/identification step at the end.
-/

open scoped BigOperators
open Finset

namespace SquareIce
namespace Transverse

/-- `4(1-2ab/(a+b))`, extended by zero in the zero mode. -/
noncomputable def harmonicMultiplier (a b : ℝ) : ℝ :=
  if a + b = 0 then 0 else 4 * (1 - 2 * a * b / (a + b))

/-- The gradient symbol in half-angle coordinates. -/
def gradientSymbol (a b : ℝ) : ℝ := 4 * (a + b)

/-- Numerator of the transverse symbol in half-angle coordinates. -/
def transverseNumerator (a b : ℝ) : ℝ := 16 * (a + b - 2 * a * b)

lemma two_mul_div_le_half_sum {a b : ℝ} (hs : 0 < a + b) :
    2 * a * b / (a + b) ≤ (a + b) / 2 := by
  apply (div_le_iff₀ hs).mpr
  nlinarith [sq_nonneg (a - b)]

lemma two_mul_div_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a + b) : 0 ≤ 2 * a * b / (a + b) := by
  positivity

lemma harmonicMultiplier_eq {a b : ℝ} (hs : a + b ≠ 0) :
    harmonicMultiplier a b = 4 * (1 - 2 * a * b / (a + b)) := by
  simp [harmonicMultiplier, hs]

lemma transverseNumerator_div_gradient {a b : ℝ} (hs : a + b ≠ 0) :
    transverseNumerator a b / gradientSymbol a b = harmonicMultiplier a b := by
  unfold transverseNumerator gradientSymbol harmonicMultiplier
  simp only [hs, if_false]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

/-- Exact pointwise multiplier bounds away from the zero mode. -/
theorem harmonicMultiplier_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a + b) :
    4 - (1 / 2 : ℝ) * gradientSymbol a b ≤ harmonicMultiplier a b ∧
      harmonicMultiplier a b ≤ 4 := by
  have hfrac0 := two_mul_div_nonneg ha hb hs
  have hfrac1 := two_mul_div_le_half_sum hs
  rw [harmonicMultiplier_eq hs.ne']
  unfold gradientSymbol
  constructor <;> nlinarith

/-- The multiplier is nonnegative in the physical range `0 ≤ a,b ≤ 1`. -/
lemma harmonicMultiplier_nonneg {a b : ℝ}
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hs : 0 < a + b) :
    0 ≤ harmonicMultiplier a b := by
  have hsum : (a + b) / 2 ≤ 1 := by linarith
  have hfrac := (two_mul_div_le_half_sum hs).trans hsum
  rw [harmonicMultiplier_eq hs.ne']
  nlinarith

/-- `exp(iθ)` on the unit circle. -/
noncomputable def unitExp (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- The two plaquette symbols from `eq:transverse.symbols`. -/
noncomputable def A1 (θ₁ θ₂ : ℝ) : ℂ :=
  (unitExp θ₂ - 1) * (unitExp θ₁ + 1)

noncomputable def A2 (θ₁ θ₂ : ℝ) : ℂ :=
  -(unitExp θ₁ - 1) * (unitExp θ₂ + 1)

lemma unitExp_eq_cos_add_sin (θ : ℝ) :
    unitExp θ = Real.cos θ + Real.sin θ * Complex.I := by
  unfold unitExp
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma cos_eq_one_sub_two_sin_sq (θ : ℝ) :
    Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  have harg : 2 * (θ / 2) = θ := by ring
  rw [harg, Real.cos_sq'] at h
  linarith

lemma cos_eq_two_cos_sq_sub_one (θ : ℝ) :
    Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
  simpa only [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)

/-- `|exp(iθ)-1|² = 4 sin²(θ/2)`. -/
theorem normSq_unitExp_sub_one (θ : ℝ) :
    Complex.normSq (unitExp θ - 1) = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [unitExp_eq_cos_add_sin]
  have hz : ((Real.cos θ : ℂ) + Real.sin θ * Complex.I - 1) =
      ((Real.cos θ - 1 : ℝ) : ℂ) + Real.sin θ * Complex.I := by
    push_cast
    ring
  rw [hz, Complex.normSq_add_mul_I]
  have hcircle := Real.sin_sq_add_cos_sq θ
  rw [cos_eq_one_sub_two_sin_sq] at hcircle ⊢
  nlinarith

/-- `|exp(iθ)+1|² = 4 cos²(θ/2)`. -/
theorem normSq_unitExp_add_one (θ : ℝ) :
    Complex.normSq (unitExp θ + 1) = 4 * Real.cos (θ / 2) ^ 2 := by
  rw [unitExp_eq_cos_add_sin]
  have hz : ((Real.cos θ : ℂ) + Real.sin θ * Complex.I + 1) =
      ((Real.cos θ + 1 : ℝ) : ℂ) + Real.sin θ * Complex.I := by
    push_cast
    ring
  rw [hz, Complex.normSq_add_mul_I]
  have hcircle := Real.sin_sq_add_cos_sq θ
  rw [cos_eq_two_cos_sq_sub_one] at hcircle ⊢
  nlinarith

/-- The complex gradient symbol `|e^{iθ₁}-1|²+|e^{iθ₂}-1|²`. -/
noncomputable def complexGradientSymbol (θ₁ θ₂ : ℝ) : ℝ :=
  Complex.normSq (unitExp θ₁ - 1) + Complex.normSq (unitExp θ₂ - 1)

/-- The numerator `|A₁|²+|A₂|²`. -/
noncomputable def complexTransverseNumerator (θ₁ θ₂ : ℝ) : ℝ :=
  Complex.normSq (A1 θ₁ θ₂) + Complex.normSq (A2 θ₁ θ₂)

theorem complexGradientSymbol_eq (θ₁ θ₂ : ℝ) :
    complexGradientSymbol θ₁ θ₂ =
      gradientSymbol (Real.sin (θ₁ / 2) ^ 2) (Real.sin (θ₂ / 2) ^ 2) := by
  unfold complexGradientSymbol gradientSymbol
  rw [normSq_unitExp_sub_one, normSq_unitExp_sub_one]
  ring

theorem complexTransverseNumerator_eq (θ₁ θ₂ : ℝ) :
    complexTransverseNumerator θ₁ θ₂ =
      transverseNumerator (Real.sin (θ₁ / 2) ^ 2) (Real.sin (θ₂ / 2) ^ 2) := by
  unfold complexTransverseNumerator transverseNumerator A1 A2
  rw [map_mul, map_mul, Complex.normSq_neg, normSq_unitExp_sub_one,
    normSq_unitExp_sub_one, normSq_unitExp_add_one, normSq_unitExp_add_one]
  rw [Real.cos_sq' (θ₁ / 2), Real.cos_sq' (θ₂ / 2)]
  ring

/-- The actual square-ice multiplier, with value zero at the zero mode. -/
noncomputable def multiplier (θ₁ θ₂ : ℝ) : ℝ :=
  harmonicMultiplier (Real.sin (θ₁ / 2) ^ 2) (Real.sin (θ₂ / 2) ^ 2)

/-- Exact ratio formula for the complex plaquette symbols. -/
theorem multiplier_eq_complex_ratio {θ₁ θ₂ : ℝ}
    (hs : Real.sin (θ₁ / 2) ^ 2 + Real.sin (θ₂ / 2) ^ 2 ≠ 0) :
    multiplier θ₁ θ₂ = complexTransverseNumerator θ₁ θ₂ / complexGradientSymbol θ₁ θ₂ := by
  rw [multiplier, complexTransverseNumerator_eq, complexGradientSymbol_eq]
  exact (transverseNumerator_div_gradient hs).symm

/-- The pointwise bounds in `eq:pointwise.multiplier.bounds`. -/
theorem multiplier_bounds {θ₁ θ₂ : ℝ}
    (hs : 0 < Real.sin (θ₁ / 2) ^ 2 + Real.sin (θ₂ / 2) ^ 2) :
    4 - (1 / 2 : ℝ) * complexGradientSymbol θ₁ θ₂ ≤ multiplier θ₁ θ₂ ∧
      multiplier θ₁ θ₂ ≤ 4 := by
  rw [multiplier, complexGradientSymbol_eq]
  exact harmonicMultiplier_bounds (sq_nonneg _) (sq_nonneg _) hs

/-- Finite spectral-sum implementation of the transverse energy. -/
noncomputable def energySum (T : Finset Θ) (a b : Θ → ℝ) (w : Θ → ℝ) : ℝ :=
  ∑ θ ∈ T, harmonicMultiplier (a θ) (b θ) * w θ

/-- Total spectral mass in a finite interface. -/
def massSum (T : Finset Θ) (w : Θ → ℝ) : ℝ := ∑ θ ∈ T, w θ

/-- First-difference spectral mass in a finite interface. -/
def gradientMassSum (T : Finset Θ) (a b : Θ → ℝ) (w : Θ → ℝ) : ℝ :=
  ∑ θ ∈ T, gradientSymbol (a θ) (b θ) * w θ

/-- Integrating the pointwise bounds over any finite nonnegative spectral
weight, with the zero mode explicitly excluded on the support. -/
theorem energySum_bounds (T : Finset Θ) (a b : Θ → ℝ) (w : Θ → ℝ)
    (hw : ∀ θ ∈ T, 0 ≤ w θ) (ha : ∀ θ ∈ T, 0 ≤ a θ)
    (hb : ∀ θ ∈ T, 0 ≤ b θ) (hs : ∀ θ ∈ T, 0 < a θ + b θ) :
    4 * massSum T w - (1 / 2 : ℝ) * gradientMassSum T a b w ≤ energySum T a b w ∧
      energySum T a b w ≤ 4 * massSum T w := by
  constructor
  · unfold massSum gradientMassSum energySum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro θ hθ
    have h := mul_le_mul_of_nonneg_right
      (harmonicMultiplier_bounds (ha θ hθ) (hb θ hθ) (hs θ hθ)).1 (hw θ hθ)
    nlinarith
  · unfold massSum energySum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro θ hθ
    exact mul_le_mul_of_nonneg_right
      (harmonicMultiplier_bounds (ha θ hθ) (hb θ hθ) (hs θ hθ)).2 (hw θ hθ)

end Transverse
end SquareIce


namespace SquareIce
namespace Transverse

/-- Finite spectral transverse energy using the actual square-ice multiplier. -/
noncomputable def physicalEnergySum (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) : ℝ :=
  ∑ θ ∈ T, multiplier θ.1 θ.2 * w θ

/-- Finite first-difference spectral mass using the actual complex symbol. -/
noncomputable def physicalGradientMassSum (T : Finset (ℝ × ℝ))
    (w : ℝ × ℝ → ℝ) : ℝ :=
  ∑ θ ∈ T, complexGradientSymbol θ.1 θ.2 * w θ

/-- Physical specialization of the finite integrated multiplier estimate. -/
theorem physicalEnergySum_bounds (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ)
    (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hs : ∀ θ ∈ T,
      0 < Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2) :
    4 * massSum T w - (1 / 2 : ℝ) * physicalGradientMassSum T w ≤
        physicalEnergySum T w ∧ physicalEnergySum T w ≤ 4 * massSum T w := by
  simpa only [physicalEnergySum, physicalGradientMassSum, energySum,
    gradientMassSum, multiplier, complexGradientSymbol_eq] using
    (energySum_bounds T
      (fun θ : ℝ × ℝ ↦ Real.sin (θ.1 / 2) ^ 2)
      (fun θ : ℝ × ℝ ↦ Real.sin (θ.2 / 2) ^ 2) w hw
      (fun θ hθ ↦ sq_nonneg _) (fun θ hθ ↦ sq_nonneg _) hs)

/-- Upper transverse energy from any bound on total second-moment mass.
The mass identification is a hypothesis for the caller, not a constructed
spectral theorem in this module. -/
theorem physicalEnergySum_le_four_mul {T : Finset (ℝ × ℝ)}
    {w : ℝ × ℝ → ℝ} {M : ℝ} (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hs : ∀ θ ∈ T,
      0 < Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2)
    (hM : massSum T w ≤ M) :
    physicalEnergySum T w ≤ 4 * M := by
  exact (physicalEnergySum_bounds T w hw hs).2.trans
    (mul_le_mul_of_nonneg_left hM (by norm_num))

end Transverse
end SquareIce
