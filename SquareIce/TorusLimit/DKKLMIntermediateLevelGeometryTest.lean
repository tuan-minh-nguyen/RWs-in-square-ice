import SquareIce.TorusLimit.DKKLMIntermediateLevelGeometry
import SquareIce.Components.FiniteParentExternalBoundaryTriple

set_option warningAsError true

open SquareIce
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking

namespace SquareIce.DKKLMIntermediateLevelGeometry

open NestedTent
open SquareIce.TorusLimit.DKKLMAuxiliary

example : dkklmIntermediateLevel 0 = 12 := by decide
example : dkklmIntermediateLevel 43 = 98 := by decide
example : dkklmIntermediateLevel 1 = 14 := by decide

lemma testInnerExact : ExactLevelAgreementCircuit NestedTent.height 4
    NestedTent.innerExternalCircuit := by
  obtain ⟨k, hk, C⟩ := exists_exactLevelAgreementCircuit
    NestedTent.height_zero NestedTent.height_oneLipschitz
    NestedTent.signedCircuit_innerExternalCircuit
  have hmem : (4, 0) ∈ NestedTent.innerExternalCircuit := by
    simp [NestedTent.innerExternalCircuit]
  have hval := C.2 (4, 0) hmem
  have hk4 : k = 4 := by
    norm_num [NestedTent.height, NestedTent.profile, NestedTent.radius] at hval
    omega
  subst k
  exact C

lemma testChildExact : ExactLevelAgreementCircuit NestedTent.height 2
    NestedTent.childExternalCircuit := by
  obtain ⟨k, hk, C⟩ := exists_exactLevelAgreementCircuit
    NestedTent.height_zero NestedTent.height_oneLipschitz
    NestedTent.signedCircuit_childExternalCircuit
  have hmem : (6, 0) ∈ NestedTent.childExternalCircuit := by
    simp [NestedTent.childExternalCircuit]
  have hval := C.2 (6, 0) hmem
  have hk2 : k = 2 := by
    norm_num [NestedTent.height, NestedTent.profile, NestedTent.radius] at hval
    omega
  subst k
  exact C

example : Disjoint (PathTrace NestedTent.innerExternalCircuit)
    (PathTrace NestedTent.childExternalCircuit) := by
  exact disjoint_pathTrace_exactLevelAgreementCircuit_of_ne (by norm_num)
    testInnerExact testChildExact

lemma testCommonInner : Pick.toReal FiniteParentExternalBoundary.innermostSeed ∈
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit) := by
  have h := FiniteParentExternalBoundary.tripleCommonFace_mem_interior 1
  simpa [FiniteParentExternalBoundary.tripleGeometry,
    FiniteParentExternalBoundary.innermostSeed, Components.integerToPlane, Pick.toReal] using h

lemma testCommonChild : Pick.toReal FiniteParentExternalBoundary.innermostSeed ∈
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit) := by
  have h := FiniteParentExternalBoundary.tripleCommonFace_mem_interior 2
  simpa [FiniteParentExternalBoundary.tripleGeometry,
    FiniteParentExternalBoundary.innermostSeed, Components.integerToPlane, Pick.toReal] using h

lemma testOuterNotInner : Pick.toReal (6, 0) ∉ boundedComplementInterior
    (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit) := by
  intro hmem
  have hne := ((mem_boundedComplementInterior_iff_winding
    (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit)
    (agreementCircuitPolygon_isSimple _) _).mp hmem).2
  apply hne
  apply Pick.winding_eq_zero_of_right
  let _ : NeZero NestedTent.innerExternalCircuit.dropLast.length :=
    ⟨by norm_num [NestedTent.innerExternalCircuit]⟩
  intro i
  have hi := agreementCircuitPolygon_vert_mem'
    NestedTent.signedCircuit_innerExternalCircuit i
  simp only [NestedTent.innerExternalCircuit, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  change (((agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit).vert i).1 : ℝ) < 6
  have hint : ((agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit).vert i).1 < 6 := by
    rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      have hx := congrArg Prod.fst h
      norm_num at hx
      exact lt_of_eq_of_lt hx (by norm_num)
  exact_mod_cast hint


example : boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_innerExternalCircuit) ⊆
    boundedComplementInterior
      (agreementCircuitPolygon NestedTent.signedCircuit_childExternalCircuit) := by
  apply boundedComplementInterior_subset_of_outer_vertex
    NestedTent.signedCircuit_innerExternalCircuit
    NestedTent.signedCircuit_childExternalCircuit
    (disjoint_pathTrace_exactLevelAgreementCircuit_of_ne (by norm_num)
      testInnerExact testChildExact)
    testCommonInner testCommonChild (z := (6, 0))
  · simp [NestedTent.childExternalCircuit]
  · exact testOuterNotInner

end SquareIce.DKKLMIntermediateLevelGeometry
