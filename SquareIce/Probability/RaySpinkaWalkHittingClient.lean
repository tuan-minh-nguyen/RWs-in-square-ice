import SquareIce.Probability.RaySpinkaWalkHitting

/-!
# Nontrivial client of the sign-walk estimates

The final theorem bounds the probability of the actual first-inside zero-height
property, not just the probability of the larger return event.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

noncomputable section

/-- Conversion between the finite-vector walk and the list walk. -/
lemma essentialWalkPosition_zero_ofFn {n : ℕ} (x : Fin n → Bool) :
    essentialWalkPosition 0 (List.ofFn x) = walkEndpoint x := by
  simp [essentialWalkPosition, walkEndpoint, List.sum_ofFn, Function.comp_def]

/-- Sign paths at the corrected length for which the first strict inside
multiple-of-six height occurs at the corrected time and equals zero exactly. -/
def FirstInsideZeroHeightEvent (N' : ℕ) :
    Set (Fin (zeroHeightWalkLength N') → Bool) :=
  {x | FirstInsideZeroHeightAt N' (List.ofFn x)}

/-- Every corrected return lies in the first-inside exact-zero event. -/
theorem walkReturn_subset_firstInsideZeroHeightEvent (N' : ℕ) :
    {x : Fin (zeroHeightWalkLength N') → Bool | walkEndpoint x = 0} ⊆
      FirstInsideZeroHeightEvent N' := by
  intro x hx
  change walkEndpoint x = 0 at hx
  change FirstInsideZeroHeightAt N' (List.ofFn x)
  apply zeroHeightWalkLength_return_firstInside (by simp)
  have htake : (List.ofFn x).take (zeroHeightWalkLength N') = List.ofFn x := by
    apply List.take_of_length_le
    simp
  rw [htake, essentialWalkPosition_zero_ofFn]
  exact hx

private lemma uniformWalkLaw_outer_ne_top {n : ℕ} (s : Set (Fin n → Bool)) :
    (uniformWalkLaw n).toOuterMeasure s ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact PMF.tsum_coe_indicator_ne_top _ _

/-- Real probability of the first-inside exact-zero path event. -/
noncomputable def firstInsideZeroHeightProbability (N' : ℕ) : ℝ :=
  ((uniformWalkLaw (zeroHeightWalkLength N')).toOuterMeasure
    (FirstInsideZeroHeightEvent N')).toReal

/-- The source's positive endpoint probability bound applies to the actual
first-inside exact-zero event, not merely to an unspecified successful flag. -/
theorem firstInsideZeroHeightProbability_lower (N' : ℕ) :
    1 / (2 * Real.sqrt (zeroHeightWalkLength N')) ≤
      firstInsideZeroHeightProbability N' := by
  calc
    1 / (2 * Real.sqrt (zeroHeightWalkLength N')) ≤
        walkReturnProbability (zeroHeightReturnIndex N') :=
      zeroHeightReturnProbability_lower N'
    _ = ((uniformWalkLaw (zeroHeightWalkLength N')).toOuterMeasure
        {x : Fin (zeroHeightWalkLength N') → Bool | walkEndpoint x = 0}).toReal := by
      rw [walkReturnProbability, ← two_mul_zeroHeightReturnIndex N']
      rfl
    _ ≤ firstInsideZeroHeightProbability N' := by
      apply ENNReal.toReal_mono (uniformWalkLaw_outer_ne_top _)
      exact (uniformWalkLaw (zeroHeightWalkLength N')).toOuterMeasure.mono
        (walkReturn_subset_firstInsideZeroHeightEvent N')

/-- A nontrivial finite instance: with `N' = 2`, the corrected time is four,
and the strong first-inside exact-zero event has probability at least `1/4`. -/
theorem firstInsideZeroHeightProbability_two :
    (1 : ℝ) / 4 ≤ firstInsideZeroHeightProbability 2 := by
  have h := firstInsideZeroHeightProbability_lower 2
  norm_num [zeroHeightWalkLength] at h ⊢
  exact h

#print axioms firstInsideZeroHeightProbability_lower
#print axioms firstInsideZeroHeightProbability_two

end
end SquareIce.RaySpinka
