import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity

set_option warningAsError true

/-!

# Quantitative scaling steps behind the DKKLM circuit constant

This file isolates only elementary quantitative steps in the cited proof of
DKKLM Theorem 16.4.  It does not state or prove the high-height circuit
estimate, its intermediate-level construction, or DKKLM (331).

The first two results are the scale-cancellation in DCKMO's proof of
Theorem 1.4.  The last two are the finite weighted-average and small/large
scale arguments used in DKKLM (299)--(300) and the definition
`c_circuit = eta^M ∧ c`.  The model parameter is deliberately absent: the
requested application is square ice, where it is fixed to one.

Sources (mathematics only, no code reused):
* DKKLM, arXiv:2603.06268v1, Section 16.2.
* Duminil-Copin--Karrila--Manolescu--Oulamara, JEMS 26 (2024),
  Theorem 1.4 and Section 4.3, DOI 10.4171/JEMS/1436, CC-BY-4.0.
-/

open scoped BigOperators ENNReal

namespace SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightScaling

/-- The explicit scale-independent positive constant at the end of the
multiple-of-six step in DCKMO Section 4.3. -/
noncomputable def dckmoScaleConstant (η a C C₀ k : ℝ) : ℝ :=
  a * Real.exp (-(C * C₀ * k ^ 2 / η ^ 2))

/-- The DCKMO constant is positive whenever its prefactor is positive. -/
theorem dckmoScaleConstant_pos (η C C₀ k : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < dckmoScaleConstant η a C C₀ k :=
  mul_pos ha (Real.exp_pos _)

/-- Cancellation of the radius in DCKMO's free-energy comparison.  The
hypothesis `hΔ` is exactly the quadratic lower bound on the free-energy
increment supplied by DCKMO (1.2); it is not a circuit-probability premise. -/
theorem dckmoScaleConstant_le_exp {η a C C₀ k r Δ : ℝ}
    (hη : η ≠ 0) (hr : r ≠ 0) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hΔ : -(C₀ * (k / (η * r)) ^ 2) ≤ Δ) :
    dckmoScaleConstant η a C C₀ k ≤ a * Real.exp (C * r ^ 2 * Δ) := by
  have hweight : 0 ≤ C * r ^ 2 := mul_nonneg hC (sq_nonneg r)
  have hmul := mul_le_mul_of_nonneg_left hΔ hweight
  have hid : C * r ^ 2 * (-(C₀ * (k / (η * r)) ^ 2)) =
      -(C * C₀ * k ^ 2 / η ^ 2) := by
    field_simp [hη, hr]
  have hexponent : -(C * C₀ * k ^ 2 / η ^ 2) ≤ C * r ^ 2 * Δ := by
    rw [← hid]
    exact hmul
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) ha

/-- The further factor `1/2` from the boundary-domain reduction in DCKMO
Section 4.3 remains positive and scale independent. -/
theorem dckmo_boundary_reduced_constant_pos (η C C₀ k : ℝ) {a : ℝ}
    (ha : 0 < a) : 0 < (2 : ℝ)⁻¹ * dckmoScaleConstant η a C C₀ k :=
  mul_pos (by norm_num) (dckmoScaleConstant_pos η C C₀ k ha)

/-- The minimum used for DKKLM's small-scale and large-scale circuit bounds. -/
noncomputable def dkklmCircuitConstant (η c : ℝ≥0∞) (M : ℕ) : ℝ≥0∞ := min (η ^ M) c

/-- DKKLM's `c_circuit = eta^M ∧ c` is positive when both inputs are. -/
theorem dkklmCircuitConstant_pos {η c : ℝ≥0∞} (M : ℕ)
    (hη : 0 < η) (hc : 0 < c) : 0 < dkklmCircuitConstant η c M :=
  lt_min (ENNReal.pow_pos hη _) hc

/-- Stitch the uniform small-scale and eventual large-scale bounds.  The
split is the same as in DKKLM Theorem 16.4; no geometric inclusion is hidden
in this purely quantitative consumer. -/
theorem dkklmCircuitConstant_le {ι : Sort*} {N : ι → Prop} [DecidablePred N]
    (p : ι → ℝ≥0∞) (η c : ℝ≥0∞) (M : ℕ)
    (hsmall : ∀ i, N i → η ^ M ≤ p i)
    (hlarge : ∀ i, ¬ N i → c ≤ p i) (i : ι) :
    dkklmCircuitConstant η c M ≤ p i := by
  by_cases hi : N i
  · exact (min_le_left _ _).trans (hsmall i hi)
  · exact (min_le_right _ _).trans (hlarge i hi)

/-- If every conditional probability is at most `Q` and the mixing weights
have total mass at most one, a lower bound on their weighted average is also
a lower bound on `Q`.  This is the algebraic content of DKKLM (299)--(300). -/
theorem le_of_weighted_average_le {ι : Type*} [Fintype ι]
    (w q : ι → ℝ≥0∞) (Q c : ℝ≥0∞)
    (hq : ∀ i, q i ≤ Q) (hw : ∑ i, w i ≤ 1)
    (hc : c ≤ ∑ i, w i * q i) : c ≤ Q := by
  calc
    c ≤ ∑ i, w i * q i := hc
    _ ≤ ∑ i, w i * Q := Finset.sum_le_sum fun i _ => mul_le_mul_right (hq i) _
    _ = (∑ i, w i) * Q := by rw [Finset.sum_mul]
    _ ≤ 1 * Q := mul_le_mul_left hw _
    _ = Q := one_mul _

end SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightScaling
