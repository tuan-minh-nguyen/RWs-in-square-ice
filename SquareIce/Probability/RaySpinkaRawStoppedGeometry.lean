import SquareIce.Probability.RaySpinkaSurvivingReturnFibres
import SquareIce.Probability.RaySpinkaStrictDiagonalNesting

set_option warningAsError true

/-!
# Raw stopped-history geometry that does not require simple representatives

The raw `LoopGeometry` catalogue allows disconnected and non-simple lists.
This module proves strict interior avoidance directly from separation and the
outward-neighbour property of the initial boundary.  No source-simple cover,
canonical representative, envelope hypothesis, or survival-length argument is
used for a nonfinal child.

The last theorem specializes the result to every surviving height on the
actual radius-ten Manhattan carrier, at every positive nonfinal stage.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.RawStoppedGeometry

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.StrictNesting
open LoopGeometry

noncomputable section

local instance rawStoppedGeometryPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Each vertex of a loop circuit has an outward cardinal neighbour. -/
def BoundaryHasOutwardNeighbours (γ : LoopGeometry v) : Prop :=
  ∀ z ∈ γ.circuit, ∃ w, w ∉ γ.enclosed ∧ ColoringAdjacent z w

private lemma exterior_reach_raw {h : ℤ × ℤ → ℤ} {q : ℤ}
    (γ : CertifiedLevelLoop h v q) {z : ℤ × ℤ} (hz : z ∉ γ.enclosed) :
    Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior := by
  by_contra hn
  exact hz ((γ.separates z).mpr (Or.inr hn))

/-- Strict nesting for every raw eligible child, including disconnected and
non-simple representatives.  Only the parent's outward boundary is needed. -/
theorem parent_circuit_not_mem_child_enclosed_of_outward
    {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v)
    (hout : ∀ z ∈ parent.certificate.circuit,
      ∃ w, w ∉ parent.certificate.enclosed ∧ ColoringAdjacent z w)
    (δ : LoopGeometry v) (hδ : EssentialChildGeometry δ parent) :
    ∀ z ∈ parent.certificate.circuit, z ∉ δ.enclosed := by
  intro z hzP hzδ
  have hdis := essentialChild_circuits_disjoint parent δ hδ
  have hzC : z ∉ δ.circuit := List.disjoint_left.mp hdis hzP
  obtain ⟨w, hwP, hzw⟩ := hout z hzP
  have hwδ : w ∉ δ.enclosed := fun hw => hwP (hδ.1 hw)
  have hwC : w ∉ δ.circuit := fun hw => hwδ (δ.circuit_subset w hw)
  have hstep : AvoidingColoringStep δ.circuit z w := ⟨hzw, hzC, hwC⟩
  have hp : Relation.ReflTransGen (AvoidingColoringStep δ.circuit) w δ.exterior :=
    exterior_reach_raw δ hwδ
  exact ((δ.separates z).mp hzδ).resolve_left hzC
    (Relation.ReflTransGen.head hstep hp)

private lemma getLastD_mem_raw {α : Type*} (L : List α) (a : α) (hL : L ≠ []) :
    L.getLastD a ∈ L := by
  induction L generalizing a with
  | nil => exact (hL rfl).elim
  | cons b L ih =>
      cases L with
      | nil => simp
      | cons c L =>
          rw [List.getLastD_cons]
          exact List.mem_cons_of_mem _ (ih b (by simp))

/-- At a positive stage with first selected geometry `δ`, the actual stage
parent is contained in `δ.enclosed`.  The representative used at the final
stage is irrelevant. -/
lemma stageParent_succ_enclosed_subset_of_first {h : ℤ × ℤ → ℤ}
    (root : EssentialLoopDatum h v) (r : ℕ) (δ : LoopGeometry v)
    (hnext : genuineOutermostEssentialGeometry? root = some δ) :
    (stageParent root (r + 1)).certificate.enclosed ⊆ δ.enclosed := by
  let child := EssentialLoopDatum.ofGeometry δ root
    (genuineOutermostEssentialGeometry?_eligible hnext)
  have htrace : genuineEssentialTrace (r + 1) root =
      child :: genuineEssentialTrace r child := by
    simpa [child] using genuineEssentialTrace_eq_cons (fuel := r) hnext
  have hmem : stageParent root (r + 1) ∈ genuineEssentialTrace (r + 1) root := by
    unfold stageParent
    rw [htrace]
    exact getLastD_mem_raw _ _ (by simp)
  rw [htrace] at hmem
  have hnested := (genuineEssentialTrace_spec (r + 1) root).1
  rw [htrace] at hnested
  simp only [essentialDomains, List.map_cons, NestedDomainChain] at hnested
  rcases List.mem_cons.mp hmem with heq | hmem
  · rw [heq]
    exact fun _ hz => hz
  · exact hnested.1 _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)

/-- Every nonfinal strict-interior certificate on the genuine survival fibre.
Stage zero is reflection about the root's own level.  At a later stage the
initial boundary avoids the first child, hence avoids the nested stage parent. -/
theorem strictStageInterior_of_outward (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (n k : ℕ) (hk : k < n) (hout : BoundaryHasOutwardNeighbours γ) :
    StrictStageInterior γ a H hH n k := by
  intro h z hz
  cases k with
  | zero =>
      exact strictStageInterior_zero γ a H hH n h z hz
  | succ r =>
      let root := interiorRoot γ a H hH h.1
      cases hnext : genuineOutermostEssentialGeometry? root with
      | none =>
          cases n with
          | zero => omega
          | succ m =>
              have hnil : genuineEssentialTrace (m + 1) root = [] :=
                genuineEssentialTrace_eq_nil_of_none hnext
              have hl := h.2
              change (genuineEssentialTrace (m + 1) root).length = m + 1 at hl
              rw [hnil] at hl
              simp at hl
      | some δ =>
          have hfirst : EssentialChildGeometry δ root :=
            genuineOutermostEssentialGeometry?_eligible hnext
          have hzδ : z ∉ δ.enclosed := by
            apply parent_circuit_not_mem_child_enclosed_of_outward root
              (δ := δ) (hδ := hfirst) (z := z)
            · intro w hw
              exact hout w hw
            · exact hz
          have hsub := stageParent_succ_enclosed_subset_of_first root r δ hnext
          have hzP : z ∉ (stageParent root (r + 1)).certificate.enclosed :=
            fun hzP => hzδ (hsub hzP)
          exact stageReflectedHeight_of_not_mem γ a H hH (r + 1) h.1 hzP

/-- The concrete radius-ten Manhattan boundary has outward neighbours with the
orientation required by `BoundaryHasOutwardNeighbours`. -/
theorem repeatedTen_outward : BoundaryHasOutwardNeighbours (repeatedGeometry 10) := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := exists_adjacent_outside_diamond_of_mem_repeatedCircuit hz
  exact ⟨w, hw, coloringAdjacent_symm hzw⟩

open SquareIce.RaySpinka.SurvivingReturnFibres

/-- Unconditional strict interior on the complete radius-ten survival fibre,
for every positive nonfinal stage and every admissible surviving height. -/
theorem repeatedTen_strictStageInterior (n k : ℕ) (hk : k < n) :
    StrictStageInterior (repeatedGeometry 10) repeatedTenAnchor 0
      repeatedTenZeroEven n k :=
  strictStageInterior_of_outward (repeatedGeometry 10) repeatedTenAnchor 0
    repeatedTenZeroEven n k hk repeatedTen_outward

end
end SquareIce.RaySpinka.RawStoppedGeometry
