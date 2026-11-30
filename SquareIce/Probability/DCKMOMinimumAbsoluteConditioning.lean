import SquareIce.Probability.DCKMOLevelRaisedMinimum

set_option warningAsError true

/-!
# Minimal absolute heights for boundary pushing

We formalize the conditioning step of Duminil-Copin, Karrila, Manolescu
and Oulamara, JEMS 26 (2024), Proposition 2.6, DOI 10.4171/JEMS/1436,
at the zero reference level on the finite planar uniform square-ice law.
The enlarged boundary may be any set of vertices containing the old
boundary. The signed-fibre mixture and domain-change argument are not
established here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary

noncomputable section

variable {D : Set Lattice} [Fintype D]
variable (X : NonnegativeExactBoundary D) [Admissible X.data]

/-- The absolute value of the level-raised minimum is below the absolute
value of every compatible signed height. -/
theorem abs_levelRaisedMinimum_zero_le (hD : OddParityPropagating D)
    (h : SignedHom X.data) (v : D) :
    |(levelRaisedMinimum X 0 X.nonneg).1.1 v| ≤ |h.1.1 v| := by
  classical
  have hmin := signedHomMinimum_apply_le X.data h v
  rw [levelRaisedMinimum_apply]
  have hupper : levelFloorValue (D := D) (0 - 1) v ≤ (0 : ℤ) := by
    have h := levelFloorValue_le_add_one (0 - 1) v
    omega
  apply abs_le.mpr
  refine ⟨?_, max_le (hmin.trans (le_abs_self _))
    (hupper.trans (abs_nonneg _))⟩
  by_cases hv : EvenVertex v.1
  · have hf : levelFloorValue (D := D) (0 - 1) v = 0 := by
      norm_num [levelFloorValue, hv]
    exact (neg_nonpos.mpr (abs_nonneg _)).trans
      (hf.symm ▸ le_max_right _ _)
  · have ho := odd_height_value_of_oddParityPropagating hD h.1 v hv
    have hn : h.1.1 v ≠ 0 := by
      intro hz
      rw [hz] at ho
      norm_num at ho
    have ha : 1 ≤ |h.1.1 v| := by
      rcases abs_cases (h.1.1 v) with ⟨he, hs⟩ | ⟨he, hs⟩ <;> omega
    have hf := le_levelFloorValue (0 - 1) v
    exact (show -|h.1.1 v| ≤ levelFloorValue (0 - 1) v by omega).trans
      (le_max_right _ _)

/-- On a vertex where the absolute value agrees with the minimum absolute
height, the signed height is bounded below by the raised minimum. -/
theorem levelRaisedMinimum_zero_le_of_abs_eq (h : SignedHom X.data)
    (v : D) (he : |h.1.1 v| = |(levelRaisedMinimum X 0 X.nonneg).1.1 v|) :
    (levelRaisedMinimum X 0 X.nonneg).1.1 v ≤ h.1.1 v := by
  rw [levelRaisedMinimum_apply] at he ⊢
  have hmin := signedHomMinimum_apply_le X.data h v
  have hf : levelFloorValue (D := D) (0 - 1) v ≤ (0 : ℤ) := by
    have h := levelFloorValue_le_add_one (0 - 1) v
    omega
  by_cases hle : (signedHomMinimum X.data).1.1 v ≤ levelFloorValue (0 - 1) v
  · rw [max_eq_right hle] at he ⊢
    rw [abs_of_nonpos hf] at he
    have hn := neg_le_abs (h.1.1 v)
    omega
  · rw [max_eq_left (le_of_not_ge hle)]
    exact hmin

/-- The least absolute values prescribed on an enlarged boundary. -/
def minimumAbsoluteEvent (B' : Set D) : Set (AbsoluteHom X.data) :=
  {x | ∀ v ∈ B', x.1.1 v ≤ |(levelRaisedMinimum X 0 X.nonneg).1.1 v|}

/-- The decreasing conditioning event is exactly equality of the absolute
heights on the enlarged boundary, not merely a one-sided constraint. -/
theorem mem_minimumAbsoluteEvent_iff (hD : OddParityPropagating D)
    (B' : Set D) (x : AbsoluteHom X.data) :
    x ∈ minimumAbsoluteEvent X B' ↔
      ∀ v ∈ B', x.1.1 v = |(levelRaisedMinimum X 0 X.nonneg).1.1 v| := by
  obtain ⟨h, rfl⟩ := absoluteOfSignedHom_surjective X.data x
  constructor
  · intro hx v hv
    exact le_antisymm (hx v hv) (abs_levelRaisedMinimum_zero_le X hD h v)
  · intro hx v hv
    exact (hx v hv).le

/-- The conditioning event has a genuine compatible signed witness. -/
theorem minimumAbsoluteEvent_nonempty (B' : Set D) :
    (minimumAbsoluteEvent X B').Nonempty := by
  refine ⟨absoluteOfSignedHom X.data (levelRaisedMinimum X 0 X.nonneg), ?_⟩
  intro v hv
  exact le_rfl

/-- The complement of the conditioning event is increasing. -/
theorem increasing_compl_minimumAbsoluteEvent (B' : Set D) :
    IncreasingEvent (minimumAbsoluteEvent X B')ᶜ := by
  intro x y hxy hx hy
  apply hx
  intro v hv
  exact (hxy v).trans (hy v hv)

/-- The normalization of the least-absolute-height event is strictly
positive, by a positive weight at the actual compatible witness. -/
theorem minimumAbsoluteEvent_probability_pos (B' : Set D) :
    0 < absoluteProbability X.data (minimumAbsoluteEvent X B') := by
  classical
  let _ : Fintype (AbsoluteHom X.data) := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := minimumAbsoluteEvent_nonempty X B'
  change 0 < weightedProbability (fun x : AbsoluteHom X.data =>
    profileWeight X.data x) (minimumAbsoluteEvent X B')
  unfold weightedProbability
  apply div_pos _ (profileWeight_sum_pos X.data)
  have hle : profileWeight X.data x *
      eventIndicator (minimumAbsoluteEvent X B') x ≤
      ∑ y : AbsoluteHom X.data, profileWeight X.data y *
        eventIndicator (minimumAbsoluteEvent X B') y := by
    apply Finset.single_le_sum _ (Finset.mem_univ x)
    intro y _
    apply mul_nonneg (profileWeight_pos X.data y).le
    by_cases hy : y ∈ minimumAbsoluteEvent X B' <;> simp [hy]
  rw [eventIndicator_of_mem hx, mul_one] at hle
  exact (profileWeight_pos X.data x).trans_le hle

/-- Conditioning on the least absolute values decreases the probability of
every increasing absolute-height event. This is the normalized FKG step,
including positivity of the denominator. -/
theorem minimumAbsoluteEvent_conditional_le (B' : Set D)
    (A : Set (AbsoluteHom X.data)) (hA : IncreasingEvent A) :
    absoluteProbability X.data (A ∩ minimumAbsoluteEvent X B') /
      absoluteProbability X.data (minimumAbsoluteEvent X B') ≤
        absoluteProbability X.data A := by
  classical
  let E := minimumAbsoluteEvent X B'
  let _ : Fintype (AbsoluteHom X.data) := Fintype.ofFinite _
  let w := fun x : AbsoluteHom X.data => profileWeight X.data x
  have hp : 0 < absoluteProbability X.data E := minimumAbsoluteEvent_probability_pos X B'
  have hF := absoluteProbability_fkg X.data hA
    (increasing_compl_minimumAbsoluteEvent X B')
  change absoluteProbability X.data A * absoluteProbability X.data Eᶜ ≤
    absoluteProbability X.data (A ∩ Eᶜ) at hF
  have hcomp : absoluteProbability X.data Eᶜ = 1 - absoluteProbability X.data E :=
    weightedProbability_compl w (profileWeight_sum_pos X.data) E
  have hU : (A ∩ E) ∪ (A ∩ Eᶜ) = A := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have hI : (A ∩ E) ∩ (A ∩ Eᶜ) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false]
    tauto
  have hpart := weightedProbability_union_add_inter w (A ∩ E) (A ∩ Eᶜ)
  rw [hU, hI, weightedProbability_empty, add_zero] at hpart
  change absoluteProbability X.data A =
    absoluteProbability X.data (A ∩ E) + absoluteProbability X.data (A ∩ Eᶜ) at hpart
  rw [hcomp] at hF
  change absoluteProbability X.data (A ∩ E) / absoluteProbability X.data E ≤ _
  apply (div_le_iff₀ hp).mpr
  nlinarith only [hF, hpart]

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary
