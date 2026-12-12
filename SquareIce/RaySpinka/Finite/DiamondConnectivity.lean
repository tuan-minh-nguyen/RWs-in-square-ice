import SquareIce.RaySpinka.Estimates.RepeatedOuterLoss
import SquareIce.RaySpinka.FiniteAlternating

set_option warningAsError true

/-!
# Connectivity of finite diamonds

For every radius, we prove that both the diamond and its complement
are connected by nearest-neighbour paths.
-/

namespace SquareIce.RaySpinka.DiamondConnectivity

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating

/-- A nearest-neighbour step constrained to a prescribed vertex set. -/
def VertexStep (S : Set (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop :=
  ColoringAdjacent a b ∧ a ∈ S ∧ b ∈ S

lemma vertexStep_symm {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : VertexStep S a b) : VertexStep S b a :=
  ⟨coloringAdjacent_symm h.1, h.2.2, h.2.1⟩

lemma vertexReach_symm {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : Relation.ReflTransGen (VertexStep S) a b) :
    Relation.ReflTransGen (VertexStep S) b a := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih => exact Relation.ReflTransGen.head (vertexStep_symm hbc) ih

/-- Every point of a diamond reaches the origin by inward nearest-neighbour
steps which never leave the diamond. -/
lemma reach_origin_within_diamond {n : ℕ} {z : ℤ × ℤ} (hz : z ∈ diamond n) :
    Relation.ReflTransGen (VertexStep (diamond n : Set (ℤ × ℤ))) z 0 := by
  induction hr : latticeRadius z using Nat.strong_induction_on generalizing z with
  | h r ih =>
      by_cases hz0 : z = 0
      · subst z; exact Relation.ReflTransGen.refl
      obtain ⟨w, hzw, hrw⟩ := exists_adjacent_toOrigin_of_ne_zero hz0
      have hw : w ∈ diamond n := by
        rw [mem_diamond_iff_latticeRadius] at hz ⊢
        omega
      apply Relation.ReflTransGen.head ⟨hzw, hz, hw⟩
      exact ih (latticeRadius w) (by omega) hw rfl

lemma diamond_vertexConnected (n : ℕ) :
    VertexConnected (diamond n : Set (ℤ × ℤ)) := by
  refine ⟨⟨0, by simp [mem_diamond_iff_latticeRadius, latticeRadius]⟩, ?_⟩
  intro z hz w hw
  exact (reach_origin_within_diamond (n := n) hz).trans
    (vertexReach_symm (reach_origin_within_diamond (n := n) hw))

/-- A path which starts outside a diamond and avoids its complete boundary
cannot enter it. -/
lemma not_mem_diamond_of_avoiding_repeatedReach {n : ℕ} {z w : ℤ × ℤ}
    (hz : z ∉ diamond n)
    (h : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z w) :
    w ∉ diamond n := by
  induction h with
  | refl => exact hz
  | @tail x y hxy hyz ih =>
      intro hy
      exact hyz.2.2 (mem_repeatedCircuit_of_inside_outside hy ih
        (coloringAdjacent_symm hyz.1))

/-- Boundary-avoiding exterior paths are paths in the complement. -/
lemma complementReach_of_avoiding_repeatedReach {n : ℕ} {z w : ℤ × ℤ}
    (hz : z ∉ diamond n)
    (h : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z w) :
    Relation.ReflTransGen
      (VertexStep ((diamond n : Set (ℤ × ℤ))ᶜ)) z w := by
  induction h with
  | refl => exact .refl
  | @tail x y hxy hyz ih =>
      apply ih.tail
      exact ⟨hyz.1, not_mem_diamond_of_avoiding_repeatedReach hz hxy,
        not_mem_diamond_of_avoiding_repeatedReach hz (hxy.tail hyz)⟩

lemma diamond_complement_vertexConnected (n : ℕ) :
    VertexConnected ((diamond n : Set (ℤ × ℤ))ᶜ) := by
  let e : ℤ × ℤ := ((n : ℤ) + 1, (n : ℤ) + 1)
  have he : e ∉ diamond n := (repeatedGeometry n).exterior_not_mem
  refine ⟨⟨e, he⟩, ?_⟩
  intro z hz w hw
  have pz := complementReach_of_avoiding_repeatedReach hz
    (reach_repeated_exterior_of_not_mem_diamond hz)
  have pw := complementReach_of_avoiding_repeatedReach hw
    (reach_repeated_exterior_of_not_mem_diamond hw)
  exact pz.trans (vertexReach_symm pw)

/-- Symmetry of circuit-avoiding nearest-neighbour reachability. -/
lemma avoidingReach_symm_client {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
      exact (Relation.ReflTransGen.head
        ⟨coloringAdjacent_symm hbc.1, hbc.2.2, hbc.2.1⟩ ih)

end SquareIce.RaySpinka.DiamondConnectivity
