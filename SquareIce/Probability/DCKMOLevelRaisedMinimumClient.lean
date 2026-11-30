import SquareIce.Probability.DCKMOLevelRaisedMinimum
import SquareIce.Probability.DCKMOBoundaryPushingClient

set_option warningAsError true

/-!
# Concrete checks for the level-raised least extension

The frozen one-face model evaluates the ordinary minimum, the two-valued floor,
and the level-raised minimum exactly.  It also supplies a nonvacuous instance
of boundary-contact sign selection for the positive crossing probability.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.Client

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.DCKMOBoundaryPushing
open SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary

noncomputable section

/-- The isolated even domain has no odd faces, so the source parity condition
is immediate rather than a hidden input. -/
lemma evenPoint_parityPropagating : OddParityPropagating evenPoint := by
  intro v hv
  rw [all_eq_even v] at hv
  exfalso
  apply hv
  norm_num [even, EvenVertex]

/-- Admissibility is reconstructed locally because the base client's instance
is deliberately local to that module. -/
local instance exactTwoAdmissible_for_level_test : Admissible exactTwo.data where
  finite := Finite.of_injective (fun _ : SignedHom exactTwo.data => ())
    (fun _ _ _ => Subsingleton.elim _ _)
  nonempty := ⟨frozenTwo⟩

lemma two_le_exactTwo_boundary : ∀ v ∈ exactTwo.B, (2 : ℤ) ≤ exactTwo.ξ v := by
  intro v _
  norm_num [exactTwo]

/-- The two-valued floor at `1` is `2` on an even face. -/
lemma floor_one_at_even : levelFloorValue (D := evenPoint) 1 even = 2 := by
  norm_num [levelFloorValue, even, EvenVertex]

/-- The raised minimum has exactly the value predicted by
`max (signedHomMinimum) (levelFloor (m - 1))`. -/
lemma raised_two_value :
    (levelRaisedMinimum exactTwo 2 two_le_exactTwo_boundary).1.1 even = 2 := by
  rw [levelRaisedMinimum_apply, small_minimum_value]
  change max 2 (levelFloorValue (D := evenPoint) 1 even) = 2
  rw [floor_one_at_even]
  norm_num

/-- The join did not change the prescribed boundary. -/
lemma raised_two_boundary_value :
    (levelRaisedMinimum exactTwo 2 two_le_exactTwo_boundary).1.1 even = 2 := by
  exact levelRaisedMinimum_exact_boundary exactTwo 2 two_le_exactTwo_boundary even
    (Set.mem_univ _)

/-- In the singleton model, the explicit raised minimum is the unique frozen
configuration. -/
lemma raised_two_eq_frozenTwo :
    levelRaisedMinimum exactTwo 2 two_le_exactTwo_boundary = frozenTwo := by
  apply Subtype.ext
  apply Subtype.ext
  funext v
  rw [all_eq_even v, raised_two_value]
  rfl

/-- Unique leastness applies to this genuine raised configuration. -/
lemma raised_two_le_frozenTwo :
    levelRaisedMinimum exactTwo 2 two_le_exactTwo_boundary ≤ frozenTwo := by
  exact levelRaisedMinimum_le exactTwo 2 two_le_exactTwo_boundary
    evenPoint_parityPropagating frozenTwo (by
      intro v
      have hv := (exactTwo.signedCondition_data_iff frozenTwo.1).mp frozenTwo.2 v
        (Set.mem_univ _)
      change 1 ≤ frozenTwo.1.1 v
      rw [hv]
      norm_num [exactTwo])

/-- Every nonempty path in the singleton domain meets its universal boundary. -/
lemma singleton_path_contact (γ : List evenPoint) (hne : γ ≠ [])
    (_ : γ.IsChain pointRelation) (_ : ∀ z ∈ γ, z ∈ (Set.univ : Set evenPoint)) :
    ∃ b ∈ γ, b ∈ exactTwo.B := by
  cases γ with
  | nil => exact (hne rfl).elim
  | cons a l => exact ⟨a, by simp, Set.mem_univ _⟩

/-- The boundary-contact theorem specializes to a nonvacuous exact equality on
the actual frozen one-face probability law. -/
lemma small_contact_probability_equality :
    (planarSignedUniformMeasure exactTwo.data).real
      (absCrossingEvent Set.univ Set.univ Set.univ pointRelation
        (fun (h : SignedHom exactTwo.data) (v : evenPoint) => h.1.1 v) 1) =
    (planarSignedUniformMeasure exactTwo.data).real
      (posCrossingEvent Set.univ Set.univ Set.univ pointRelation
        (fun (h : SignedHom exactTwo.data) (v : evenPoint) => h.1.1 v) 1) := by
  exact signedAbsCrossing_measureReal_eq_pos_of_boundary_contact exactTwo
    Set.univ Set.univ Set.univ pointRelation 1 (by norm_num)
    (fun _ _ _ huv => False.elim huv) singleton_path_contact

/-- As a numerical check, both sides of the preceding equality are one. -/
lemma small_contact_probability_value :
    (planarSignedUniformMeasure exactTwo.data).real
      (absCrossingEvent Set.univ Set.univ Set.univ pointRelation
        (fun (h : SignedHom exactTwo.data) (v : evenPoint) => h.1.1 v) 1) = 1 := by
  rw [small_contact_probability_equality, small_positive_probability]

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing.Client
