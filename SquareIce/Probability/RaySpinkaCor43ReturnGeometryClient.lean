import SquareIce.Probability.RaySpinkaCor43SignReturn
import SquareIce.Probability.RaySpinkaTwoStep

/-!
# A certified client of the Corollary 4.3 return geometry

On the outer/middle/origin diamond certificates we install an actual function
with successive levels `0, 2, 0`.  The two child domains lie in `diamond 4`, so
`N' = 0`, `N'' = 2`, and `N = 2`.  The return theorem selects list index one,
the origin loop, rather than merely a loop whose height is `0 mod 6`.
-/

namespace SquareIce.RaySpinka.Cor43.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinka.Cor43 LoopGeometry

noncomputable section

local instance clientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The outer level is zero, the middle-diamond level is two, and resetting
just the origin makes its level zero again. -/
def returnClientHeight (z : ℤ × ℤ) : ℤ :=
  if z = 0 then 0 else signedConeHeight 1 z

lemma returnClientHeight_of_mem_outer {z : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) : returnClientHeight z = 0 := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    norm_num [outerDiamondCircuit, Prod.ext_iff] at hz
  simp [returnClientHeight, hz0, signedConeHeight,
    coneHeight_on_outerDiamondCircuit hz]

lemma returnClientHeight_of_mem_middle {z : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) : returnClientHeight z = 2 := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    norm_num [diamondCircuit, Prod.ext_iff] at hz
  simp [returnClientHeight, hz0, signedConeHeight,
    coneHeight_on_diamondCircuit hz]

@[simp] lemma returnClientHeight_origin : returnClientHeight 0 = 0 := by
  simp [returnClientHeight]

/-- Outer certified level-zero parent. -/
noncomputable def returnClientParent : EssentialLoopDatum returnClientHeight 0 where
  certificate := outerDiamondGeometry.recertify returnClientHeight (by
    intro z hz
    rw [returnClientHeight_of_mem_outer hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact returnClientHeight_of_mem_outer hz

/-- Middle-diamond certified level-two child. -/
noncomputable def returnClientChild : EssentialLoopDatum returnClientHeight 0 where
  certificate := diamondParentGeometry.recertify returnClientHeight (by
    intro z hz
    rw [returnClientHeight_of_mem_middle hz]
    norm_num)
  height := 2
  exact_level := by
    intro z hz
    exact returnClientHeight_of_mem_middle hz

/-- Origin certified level-zero grandchild. -/
noncomputable def returnClientGrandchild : EssentialLoopDatum returnClientHeight 0 where
  certificate := diamondCentreGeometry.recertify returnClientHeight (by
    intro z hz
    change z ∈ [0] at hz
    simp only [List.mem_singleton] at hz
    subst z
    simp)
  height := 0
  exact_level := by
    intro z hz
    change z ∈ [0] at hz
    simp only [List.mem_singleton] at hz
    subst z
    exact returnClientHeight_origin

lemma returnClient_child_subset_parent :
    returnClientChild.certificate.enclosed ⊆ returnClientParent.certificate.enclosed := by
  change diamond 2 ⊆ diamond 4
  exact diamond_mono (by omega)

lemma returnClient_grandchild_subset_child :
    returnClientGrandchild.certificate.enclosed ⊆ returnClientChild.certificate.enclosed := by
  change ({0} : Finset (ℤ × ℤ)) ⊆ diamond 2
  intro z hz
  simp only [Finset.mem_singleton] at hz
  subst z
  norm_num [mem_diamond]

lemma returnClient_grandchild_subset_test :
    returnClientGrandchild.certificate.enclosed ⊆ diamond 4 := by
  exact returnClient_grandchild_subset_child.trans returnClient_child_subset_parent

/-- The certified levels really form the essential chain `0,2,0`. -/
theorem returnClient_isChain :
    List.IsChain EssentialLoopStep
      (returnClientParent :: [returnClientChild, returnClientGrandchild]) := by
  apply List.isChain_cons_cons.mpr
  refine ⟨?_, ?_⟩
  · refine ⟨?_, returnClient_child_subset_parent⟩
    change |(2 : ℤ) - 0| = 2
    norm_num
  · apply List.isChain_cons_cons.mpr
    refine ⟨?_, by simp⟩
    refine ⟨?_, returnClient_grandchild_subset_child⟩
    change |(0 : ℤ) - 2| = 2
    norm_num

lemma returnClient_nested :
    NestedDomainChain (essentialDomains [returnClientChild, returnClientGrandchild]) := by
  change NestedDomainChain [diamond 2, {0}]
  exact nestedDomainChain_pair returnClient_grandchild_subset_child

lemma returnClient_firstInsideIndex :
    firstInsideIndex? (diamond 4)
      (essentialDomains [returnClientChild, returnClientGrandchild]) = some 0 := by
  change firstInsideIndex? (diamond 4) [diamond 2, {0}] = some 0
  have hsub : diamond 2 ⊆ diamond 4 := diamond_mono (by omega)
  simp [firstInsideIndex?, hsub]

lemma returnClient_two_inside :
    2 ≤ insideCount (diamond 4)
      (essentialDomains [returnClientChild, returnClientGrandchild]) := by
  change 2 ≤ insideCount (diamond 4) [diamond 2, {0}]
  have hsub : diamond 2 ⊆ diamond 4 := diamond_mono (by omega)
  have htest1 : insideTest (diamond 4) (diamond 2) = true := by
    simp only [insideTest, decide_eq_true_eq]
    exact hsub
  have htest2 : insideTest (diamond 4) {0} = true := by
    simp only [insideTest, decide_eq_true_eq]
    exact returnClient_grandchild_subset_test
  norm_num [insideCount, htest1, htest2]

lemma returnClient_return :
    ((returnClientParent :: [returnClientChild, returnClientGrandchild])[2]?.map
      EssentialLoopDatum.height) = some 0 := rfl

/-- The two actual essential signs are `+1,-1`, hence their literal finite
walk endpoint is zero. -/
lemma returnClient_signEndpoint :
    walkEndpoint (essentialWalkChoices (essentialSignSequence returnClientParent
      [returnClientChild, returnClientGrandchild]) 2) = 0 := by
  have hup : essentialIncrementSign returnClientParent returnClientChild = true := by
    simp [essentialIncrementSign, returnClientParent, returnClientChild]
  have hdown : essentialIncrementSign returnClientChild returnClientGrandchild = false := by
    simp [essentialIncrementSign, returnClientChild, returnClientGrandchild]
  norm_num [walkEndpoint, Fin.sum_univ_two, essentialWalkChoices,
    essentialSignSequence, hup, hdown, List.getD, walkStep]

/-- The literal worked return calculation: `N'=0`, `N''=2`, and the first
inside zero-mod-6 loop is the second child (list index one). -/
theorem returnClient_firstInsideZeroModSixIndex :
    firstInsideZeroModSixIndex? (diamond 4)
      [returnClientChild, returnClientGrandchild] = some 1 := by
  have h := firstInsideZeroModSixIndex_of_walkReturn
    (parent := returnClientParent) (L := [returnClientChild, returnClientGrandchild])
    (B := diamond 4) (N' := 0) (n := 2)
    returnClient_nested returnClient_firstInsideIndex returnClient_isChain rfl
    returnClient_two_inside (by norm_num [zeroHeightWalkLength]) returnClient_signEndpoint
  exact h

/-- Audit the selected item as well as its index: it is exactly the certified
origin loop and its integer height is zero. -/
theorem returnClient_selected_origin :
    firstInsideZeroModSixIndex? (diamond 4)
        [returnClientChild, returnClientGrandchild] = some 1 ∧
      [returnClientChild, returnClientGrandchild][1]? = some returnClientGrandchild ∧
      returnClientGrandchild.height = 0 :=
  ⟨returnClient_firstInsideZeroModSixIndex, rfl, rfl⟩

end
end SquareIce.RaySpinka.Cor43.Client
