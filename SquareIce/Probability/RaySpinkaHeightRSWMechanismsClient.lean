import SquareIce.Probability.RaySpinkaHeightRSWMechanisms
import SquareIce.Probability.RaySpinkaRepeatedOuterLoss

/-! # A non-singleton zero-even diamond client

The radius-two diamond has even internal boundary.  Existing outward paths
avoid its complete Manhattan circuit; starting outside, such a path cannot
enter the diamond, since its entrance edge would end on that circuit.  This
upgrades the outward path to the exact `ExteriorConnected` relation used by
the finite uniform-height construction. -/

open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.HeightRSW.Client

open SquareIce.RaySpinka FiniteColoringModel

noncomputable section

private lemma outsideReach_symm {D : Finset (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen
      (fun z w => ColoringAdjacent z w ∧ z ∉ D ∧ w ∉ D) z w) :
    Relation.ReflTransGen
      (fun z w => ColoringAdjacent z w ∧ z ∉ D ∧ w ∉ D) w z := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
      exact Relation.ReflTransGen.head
        ⟨coloringAdjacent_symm hbc.1, hbc.2.2, hbc.2.1⟩ ih

private lemma outside_reach_of_circuit_avoiding {n : ℕ} {z w : ℤ × ℤ}
    (hz : z ∉ diamond n)
    (h : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z w) :
    w ∉ diamond n ∧
      Relation.ReflTransGen
        (fun z w => ColoringAdjacent z w ∧ z ∉ diamond n ∧ w ∉ diamond n) z w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hz, .refl⟩
  | @head a b hab hbw ih =>
      have hb : b ∉ diamond n := by
        intro hbD
        exact hab.2.2 (mem_repeatedCircuit_of_inside_outside hbD hz
          (coloringAdjacent_symm hab.1))
      obtain ⟨hw, hp⟩ := ih hb
      exact ⟨hw, Relation.ReflTransGen.head ⟨hab.1, hz, hb⟩ hp⟩

private lemma diamondExteriorConnected (n : ℕ) :
    FiniteHeight.ExteriorConnected (diamond n) := by
  intro x y hx hy
  have hxr := (outside_reach_of_circuit_avoiding hx
    (reach_repeated_exterior_of_not_mem_diamond hx)).2
  have hyr := (outside_reach_of_circuit_avoiding hy
    (reach_repeated_exterior_of_not_mem_diamond hy)).2
  exact hxr.trans (outsideReach_symm hyr)

private lemma radiusTwo_evenInternalBoundary :
    EvenInternalBoundary (diamond 2) := by
  intro v hv
  have hmem := v.2
  rw [mem_internalBoundary] at hv
  rw [mem_diamond] at hmem
  rcases v with ⟨⟨x, y⟩, hxyD⟩
  rcases hmem with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  dsimp at hv ⊢
  interval_cases x <;> interval_cases y <;>
    norm_num [mem_diamond, east, north, west, south, EvenVertex, parity_simps] at *

/-- The complete general sign estimate, instantiated on the non-singleton
radius-two diamond with the exterior anchor `(3,3)`. -/
theorem radiusTwoDiamond_diagonal_sign_estimate
    (A B : Set (diamond 2)) :
    (zeroEvenUniformMeasure (diamond 2) (diamondExteriorConnected 2) (3, 3)
        (by norm_num [mem_diamond])).real
        (zeroEvenDiagonalAbsCrossingEvent (diamond 2) A B 2) ≤
      2 * (zeroEvenUniformMeasure (diamond 2) (diamondExteriorConnected 2) (3, 3)
        (by norm_num [mem_diamond])).real
        (zeroEvenDiagonalPosCrossingEvent (diamond 2) A B 2) := by
  apply zeroEven_diagonalAbsCrossing_le_two_mul_pos (diamond 2)
    (diamondExteriorConnected 2) (3, 3) (by norm_num [mem_diamond])
      radiusTwo_evenInternalBoundary A B 2
  norm_num

/-- The same radius-two finite height law has total real mass one. -/
theorem radiusTwoDiamond_uniform_real_univ :
    (zeroEvenUniformMeasure (diamond 2) (diamondExteriorConnected 2) (3, 3)
      (by norm_num [mem_diamond])).real Set.univ = 1 := by
  let : IsProbabilityMeasure (zeroEvenUniformMeasure (diamond 2)
    (diamondExteriorConnected 2) (3, 3) (by norm_num [mem_diamond])) :=
    zeroEvenUniformMeasure_isProbability (diamond 2)
      (diamondExteriorConnected 2) (3, 3) (by norm_num [mem_diamond])
  simp [Measure.real]

end
end SquareIce.RaySpinka.HeightRSW.Client
