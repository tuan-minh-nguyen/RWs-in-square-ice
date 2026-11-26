import SquareIce.Probability.RaySpinkaInitialLoopPosterior
import SquareIce.Probability.RaySpinkaAdaptiveShellSaturation

set_option maxHeartbeats 800000

/-!
# Raw-list obstruction for the source-only child catalogue

Ray--Spinka's essential loops are simple `×`-loops (Section 4.1 of the
supplied `3color_bernoulli.tex`, lines 556--565).  The integrated
`LoopGeometry` type, however, stores an arbitrary list.  Eligibility,
separation and circuit height do not require that list to be duplicate-free.
This file makes the resulting catalogue issue explicit.

Prepending the head of a circuit preserves its membership relation, head,
fill, exterior, separating paths and eligibility.  It destroys
`SimpleDiagonalLoop.simple` for every source simple loop.  Consequently the
existing `SimpleDiagonalChildrenOnly` predicate holds exactly at parents with
no eligible children, or equivalently exactly when the genuine outermost
selector returns `none`.

This is an encoding obstruction, not a counterexample to Ray--Spinka's paper.
No source definition or theorem is weakened here, and no general
`RevealedFiberStable` or posterior theorem is claimed.  The last two results
also record the precise old-outermost condition necessary for the existing
`RevealedFiberStable` predicate.
-/

namespace SquareIce.RaySpinka.SourceLoopCatalogueObstruction

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Prepending the circuit head does not change circuit membership. -/
lemma mem_duplicateHead (γ : LoopGeometry v) {z : ℤ × ℤ} :
    z ∈ γ.circuit.head γ.circuit_ne :: γ.circuit ↔ z ∈ γ.circuit := by
  constructor
  · intro hz
    simp only [List.mem_cons] at hz
    exact hz.elim (fun h => h ▸ List.head_mem γ.circuit_ne) id
  · exact fun hz => List.mem_cons_of_mem _ hz

/-- Duplicate the head of a certified circuit without changing its enclosed
fill, exterior, separation relation or zero-level proof. -/
def duplicateHeadGeometry (γ : LoopGeometry v) : LoopGeometry v where
  circuit := γ.circuit.head γ.circuit_ne :: γ.circuit
  enclosed := γ.enclosed
  exterior := γ.exterior
  target_mem := γ.target_mem
  circuit_subset := by
    intro z hz
    exact γ.circuit_subset z ((mem_duplicateHead γ).mp hz)
  exterior_not_mem := γ.exterior_not_mem
  exterior_not_circuit := by
    intro hz
    exact γ.exterior_not_circuit ((mem_duplicateHead γ).mp hz)
  separates := by
    intro z
    have hrel : AvoidingColoringStep
        (γ.circuit.head γ.circuit_ne :: γ.circuit) = AvoidingColoringStep γ.circuit := by
      funext x y
      apply propext
      simp only [AvoidingColoringStep, mem_duplicateHead]
    simpa only [mem_duplicateHead, hrel] using γ.separates z
  level := by
    intro z hz
    exact γ.level z ((mem_duplicateHead γ).mp hz)
  circuit_ne := by simp

/-- Duplicating the head preserves the height read at the circuit head. -/
lemma duplicateHeadGeometry_circuitHeight (γ : LoopGeometry v)
    (h : ℤ × ℤ → ℤ) :
    circuitHeight (duplicateHeadGeometry γ) h = circuitHeight γ h := by
  rfl

/-- Eligibility is invariant under duplicating the circuit head. -/
lemma duplicateHead_eligible {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) :
    EssentialChildGeometry (duplicateHeadGeometry γ) parent := by
  refine ⟨hγ.1, ?_, ?_⟩
  · rw [duplicateHeadGeometry_circuitHeight]
    exact hγ.2.1
  · intro z hz
    rw [duplicateHeadGeometry_circuitHeight]
    exact hγ.2.2 z ((mem_duplicateHead γ).mp hz)

private lemma head_mem_dropLast_of_two_le_length {α : Type*} (L : List α)
    (hne : L ≠ []) (hL : 2 ≤ L.length) : L.head hne ∈ L.dropLast := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a t =>
      have ht : t ≠ [] := by
        intro ht
        subst t
        simp at hL
      rw [List.head_cons, List.dropLast_cons_of_ne_nil ht]
      simp

/-- The duplicated representative is not a source simple diagonal loop when
the original representative is one. -/
lemma not_simpleDiagonalLoop_duplicateHead {γ : LoopGeometry v}
    (hγ : SimpleDiagonalLoop γ) :
    ¬ SimpleDiagonalLoop (duplicateHeadGeometry γ) := by
  intro hd
  have hn := hd.simple
  change (γ.circuit.head γ.circuit_ne :: γ.circuit).dropLast.Nodup at hn
  rw [List.dropLast_cons_of_ne_nil γ.circuit_ne] at hn
  have hnot : γ.circuit.head γ.circuit_ne ∉ γ.circuit.dropLast :=
    (List.nodup_cons.mp hn).1
  apply hnot
  have hlength := hγ.nontrivial
  exact head_mem_dropLast_of_two_le_length γ.circuit γ.circuit_ne
    (by omega : 2 ≤ γ.circuit.length)

/-- A raw-list catalogue with an eligible child cannot satisfy the existing
source-only predicate. -/
theorem not_simpleDiagonalChildrenOnly_of_eligible {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) :
    ¬ SimpleDiagonalChildrenOnly parent := by
  intro hS
  exact not_simpleDiagonalLoop_duplicateHead (hS γ hγ)
    (hS (duplicateHeadGeometry γ) (duplicateHead_eligible hγ))

/-- Exact scope of the existing source-only predicate on the raw-list
catalogue: it is equivalent to the absence of every eligible child. -/
theorem simpleDiagonalChildrenOnly_iff_no_eligible {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} :
    SimpleDiagonalChildrenOnly parent ↔
      ∀ γ : LoopGeometry v, ¬ EssentialChildGeometry γ parent := by
  constructor
  · intro hS γ hγ
    exact not_simpleDiagonalChildrenOnly_of_eligible hγ hS
  · intro hnone γ hγ
    exact (hnone γ hγ).elim

/-- Thus the existing source-only predicate is also exactly the stopping case
of the actual domain-complete outermost selector. -/
theorem simpleDiagonalChildrenOnly_iff_genuineOutermost_none {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} :
    SimpleDiagonalChildrenOnly parent ↔
      genuineOutermostEssentialGeometry? parent = none := by
  rw [simpleDiagonalChildrenOnly_iff_no_eligible,
    genuineOutermostEssentialGeometry?_none_iff]

/-- In particular no genuinely selected child can occur together with the
existing raw-list source-only predicate. -/
theorem not_selected_of_simpleDiagonalChildrenOnly {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {δ : LoopGeometry v}
    (hS : SimpleDiagonalChildrenOnly parent)
    (hselect : genuineOutermostEssentialGeometry? parent = some δ) : False := by
  have hnone := simpleDiagonalChildrenOnly_iff_genuineOutermost_none.mp hS
  rw [hnone] at hselect
  contradiction

/-- Fibre stability implies that the reference circuit is already an actual
source outermost child.  This uses its own shell fibre, not an extra event. -/
theorem sourceOutermostChild_of_revealedFiberStable
    (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (hγ : InitialBoundaryCircuit γ)
    (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (hstable : RevealedFiberStable γ δ a ha hγ h₀ hδ) :
    SourceOutermostChild δ (initialParent γ a ha hγ h₀) := by
  exact (hstable h₀ (remainingShell_self γ δ a ha hγ h₀ hδ)).1

/-- Old outermostness is therefore a necessary, not optional, input to any
general fibre-stability discharge. -/
theorem not_revealedFiberStable_of_not_sourceOutermostChild
    (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (hγ : InitialBoundaryCircuit γ)
    (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (hnot : ¬ SourceOutermostChild δ (initialParent γ a ha hγ h₀)) :
    ¬ RevealedFiberStable γ δ a ha hγ h₀ hδ := by
  intro hstable
  exact hnot (sourceOutermostChild_of_revealedFiberStable
    γ δ a ha hγ h₀ hδ hstable)

end
end SquareIce.RaySpinka.SourceLoopCatalogueObstruction
