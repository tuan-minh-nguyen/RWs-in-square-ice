import SquareIce.InfiniteVolume.SingularReciprocalAllWeak11

/-!
# The raw reciprocal kernel is not strong `(1,1)`

The all-input weak endpoint does not have a finite strong-`(1,1)` constant.
For the unit mass at zero, the literal raw convolution is exactly the complex
reciprocal kernel.  Restriction to the nonnegative integers recovers the
harmonic series, so the output is not in counting `L¹`.

This is an exact one-dimensional counting-measure counterexample.  It makes
no assertion about principal values, other exponents, interpolation, the
singular sheet, or augmented-action transference.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace DiscreteMikhlin

noncomputable section

/-- The complex unit mass at the integer origin. -/
def rawReciprocalDeltaZero (y : ℤ) : ℂ := if y = 0 then 1 else 0

/-- The unit mass at zero belongs to counting `L¹`. -/
theorem memLp_rawReciprocalDeltaZero :
    MemLp rawReciprocalDeltaZero 1 Measure.count := by
  classical
  rw [memLp_one_iff_integrable, integrable_count_iff]
  apply (hasSum_single (0 : ℤ) ?_).summable
  intro y hy
  simp [rawReciprocalDeltaZero, hy]

/-- On the unit mass at zero, raw reciprocal convolution is exactly the
complex reciprocal kernel, including its specified zero diagonal value. -/
theorem rawReciprocalConvolution_deltaZero (x : ℤ) :
    rawReciprocalConvolution rawReciprocalDeltaZero x = (reciprocalKernel x : ℂ) := by
  classical
  unfold rawReciprocalConvolution
  rw [tsum_eq_single 0]
  · simp [rawReciprocalDeltaZero]
  · intro y hy
    simp [rawReciprocalDeltaZero, hy]

private lemma not_summable_norm_reciprocalKernel_complex :
    ¬ Summable (fun x : ℤ => ‖(reciprocalKernel x : ℂ)‖) := by
  intro h
  have hn := h.comp_injective
    (Nat.cast_injective : Function.Injective ((↑) : ℕ → ℤ))
  apply Real.not_summable_natCast_inv
  apply hn.congr
  intro n
  by_cases hzero : n = 0
  · subst n
    simp [reciprocalKernel]
  · have hz : (n : ℤ) ≠ 0 := by exact_mod_cast hzero
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    change ‖(reciprocalKernel (n : ℤ) : ℂ)‖ = (n : ℝ)⁻¹
    rw [reciprocalKernel_of_ne_zero hz, Complex.norm_real, Real.norm_eq_abs,
      Int.cast_natCast, abs_of_pos (inv_pos.mpr hnpos)]

/-- The output on the unit mass has non-summable pointwise norm.  In
particular, the divergence is absolute, not a conditional-sum convention. -/
theorem not_summable_norm_rawReciprocalConvolution_deltaZero :
    ¬ Summable (fun x : ℤ => ‖rawReciprocalConvolution rawReciprocalDeltaZero x‖) := by
  simpa only [rawReciprocalConvolution_deltaZero] using
    not_summable_norm_reciprocalKernel_complex

/-- The raw reciprocal output on the counting-`L¹` unit mass is not in
counting `L¹`. -/
theorem not_memLp_rawReciprocalConvolution_deltaZero :
    ¬ MemLp (rawReciprocalConvolution rawReciprocalDeltaZero) 1 Measure.count := by
  rw [memLp_one_iff_integrable, integrable_count_iff]
  exact not_summable_norm_rawReciprocalConvolution_deltaZero

/-- No finite constant makes the literal raw reciprocal convolution strong
`(1,1)` on counting measure. -/
theorem rawReciprocalConvolution_not_hasStrongType (C : ℝ≥0) :
    ¬ HasStrongType rawReciprocalConvolution 1 1
      Measure.count Measure.count (C : ℝ≥0∞) := by
  intro h
  exact not_memLp_rawReciprocalConvolution_deltaZero
    (h.memLp memLp_rawReciprocalDeltaZero)

end
end DiscreteMikhlin
