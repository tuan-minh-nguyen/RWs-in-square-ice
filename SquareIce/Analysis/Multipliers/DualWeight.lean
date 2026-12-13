import SquareIce.Analysis.Multipliers.FirstFamilyDualKernel
import Mathlib.Analysis.MeanInequalities

open scoped BigOperators ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- Unit-phase dual weight, without any special value at zero. -/
def phaseDualWeight (a : ℝ≥0) (z : ℂ) : ℂ :=
  (a : ℂ) * (z / (‖z‖ : ℂ))

@[simp] lemma norm_phaseDualWeight_le (a : ℝ≥0) (z : ℂ) :
    ‖phaseDualWeight a z‖ ≤ (a : ℝ) := by
  unfold phaseDualWeight
  by_cases hz : z = 0
  · simp [hz]
  have hunit : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)
  rw [norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_of_nonneg a.coe_nonneg]

lemma conj_mul_phaseDualWeight (a : ℝ≥0) (z : ℂ) :
    conj z * phaseDualWeight a z = ((‖z‖₊ * a : ℝ≥0) : ℂ) := by
  unfold phaseDualWeight
  by_cases hz : z = 0
  · simp [hz]
  have hr : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr hz)
  calc
    conj z * ((a : ℂ) * (z / (‖z‖ : ℂ))) =
        (a : ℂ) * ((conj z * z) / (‖z‖ : ℂ)) := by ring
    _ = (a : ℂ) * (((Complex.normSq z : ℝ) : ℂ) / (‖z‖ : ℂ)) := by
      rw [Complex.normSq_eq_conj_mul_self]
    _ = (a : ℂ) * (((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ)) := by
      rw [Complex.normSq_eq_norm_sq]
    _ = (a : ℂ) * (‖z‖ : ℂ) := by
      rw [Complex.ofReal_pow]
      field_simp
    _ = ((‖z‖₊ * a : ℝ≥0) : ℂ) := by
      simp [mul_comm]

end
end SquareIce.MassiveMultiplier
