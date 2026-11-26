import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometry
import SquareIce.Probability.RaySpinkaSecondChildScale

/-!
# Concrete client for simple diagonal essential-child geometry

The radius-six Manhattan cone and its radius-four diagonal level loop give a
nonempty source instance.  The only change of representation is that the
common outer circuit is put in Ray--Spinka's closed-list convention.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.SimpleDiagonalGeometry.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open LoopGeometry

noncomputable section

private def closedOuterCircuit : List (ℤ × ℤ) :=
  outerDiamondCircuit ++ [(0, -4)]

@[simp] private lemma mem_closedOuterCircuit {z : ℤ × ℤ} :
    z ∈ closedOuterCircuit ↔ z ∈ outerDiamondCircuit := by
  simp only [closedOuterCircuit, List.mem_append, List.mem_singleton]
  constructor
  · rintro (hz | rfl)
    · exact hz
    · simp [outerDiamondCircuit]
  · intro hz
    exact Or.inl hz

private def closedOuterGeometry : LoopGeometry (0 : ℤ × ℤ) where
  circuit := closedOuterCircuit
  enclosed := diamond 4
  exterior := (6, 6)
  target_mem := outerDiamondGeometry.target_mem
  circuit_subset := by
    intro z hz
    exact mem_diamond_four_of_mem_outerDiamondCircuit (mem_closedOuterCircuit.mp hz)
  exterior_not_mem := outerDiamondGeometry.exterior_not_mem
  exterior_not_circuit := by norm_num [closedOuterCircuit, outerDiamondCircuit]
  separates := by
    intro z
    have hs := outerDiamondGeometry.separates z
    change z ∈ diamond 4 ↔ z ∈ outerDiamondCircuit ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z (6, 6) at hs
    have hrel : AvoidingColoringStep closedOuterCircuit =
        AvoidingColoringStep outerDiamondCircuit := by
      funext x y
      simp only [AvoidingColoringStep, mem_closedOuterCircuit]
    simp only [mem_closedOuterCircuit, hrel]
    exact hs
  level := by intro z hz; simp
  circuit_ne := by simp [closedOuterCircuit, outerDiamondCircuit]

private lemma closedOuter_height :
    circuitHeight closedOuterGeometry sixConeHeight = 2 := by
  norm_num [closedOuterGeometry, closedOuterCircuit, circuitHeight,
    outerDiamondCircuit, sixConeHeight, coneHeight]

private lemma closedOuter_eligible :
    EssentialChildGeometry closedOuterGeometry sixConeParent := by
  refine ⟨?_, ?_, ?_⟩
  · exact diamond_mono (by omega)
  · change |circuitHeight closedOuterGeometry sixConeHeight - 0| = 2
    rw [closedOuter_height]
    norm_num
  · intro z hz
    exact (sixConeHeight_on_outerDiamondCircuit (mem_closedOuterCircuit.mp hz)).trans
      closedOuter_height.symm

/-- A nonempty exact source-loop child on a genuine unit-step height. -/
theorem closedOuter_simpleDiagonalLoop : SimpleDiagonalLoop closedOuterGeometry := by
  refine { even := ?_, chain := ?_, closed := ?_, simple := ?_, nontrivial := ?_ }
  · norm_num [closedOuterGeometry, closedOuterCircuit, outerDiamondCircuit,
      EvenVertex, Int.even_iff]
  · norm_num [closedOuterGeometry, closedOuterCircuit, outerDiamondCircuit,
      DiagonalAdjacent, List.isChain_cons_cons]
  · decide
  · decide
  · decide

/-- The concrete child is simultaneously eligible and source-faithful. -/
theorem closedOuter_sourceChild :
    SimpleDiagonalChildGeometry closedOuterGeometry sixConeParent :=
  ⟨closedOuter_eligible, closedOuter_simpleDiagonalLoop⟩

/-- The integrated, unqualified root interfaces also hold for this concrete
parent; this uses its special forced-domain and forced-height facts. -/
theorem sixCone_unrestricted_interfaces :
    GenuineExplorationLawM2.EssentialChildEnvelope sixConeParent ∧
      GenuineExplorationLawM2.EssentialChildHeightUnique sixConeParent := by
  constructor
  · intro γ δ hγ hδ
    refine ⟨closedOuterGeometry, closedOuter_eligible, ?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hzγ | hzδ
    · exact firstSix_eligible_enclosed_subset hγ hzγ
    · exact firstSix_eligible_enclosed_subset hδ hzδ
  · intro γ δ hγ hδ _hdom
    have hγhead := sixConeHeight_on_outerDiamondCircuit
      (firstSix_eligible_circuit_mem_outer hγ (List.head_mem γ.circuit_ne))
    have hδhead := sixConeHeight_on_outerDiamondCircuit
      (firstSix_eligible_circuit_mem_outer hδ (List.head_mem δ.circuit_ne))
    exact hγhead.trans hδhead.symm

/-- Nonempty evaluation of the general source envelope theorem on the actual
radius-four child. -/
theorem sixCone_source_envelope_client :
    ∃ ε : LoopGeometry (0 : ℤ × ℤ), EssentialChildGeometry ε sixConeParent ∧
      closedOuterGeometry.enclosed ∪ closedOuterGeometry.enclosed ⊆ ε.enclosed :=
  simpleDiagonalChildEnvelope sixConeParent closedOuterGeometry closedOuterGeometry
    closedOuter_sourceChild closedOuter_sourceChild

/-- Nonempty evaluation of the general same-domain uniqueness theorem. -/
theorem sixCone_source_heightUnique_client :
    circuitHeight closedOuterGeometry sixConeHeight =
      circuitHeight closedOuterGeometry sixConeHeight :=
  simpleDiagonalChildHeightUnique sixConeParent closedOuterGeometry closedOuterGeometry
    closedOuter_sourceChild closedOuter_sourceChild rfl

end
end SquareIce.RaySpinka.SimpleDiagonalGeometry.Client
