import SquareIce.Probability.RaySpinkaEvenDomainPadding
import SquareIce.Probability.RaySpinkaAbsoluteBoundaryLawBridge
import SquareIce.RaySpinka.FiniteAlternating

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! The two current height laws are compared on the *same larger domain*.
The smaller law is padded as an exact observation fibre. The larger law
retains all the absolute observations made on that domain, including its
boundary. No assertion of an unwired interior absolute law is made. -/
open MeasureTheory ProbabilityTheory
open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D E : Finset Lattice}

/-- The two existing alternating boundary carriers have identical values
and constraints. -/
def toAlternating (h : Height01 D) : FiniteAlternating.Height01 D := by
  refine ⟨h.1,h.2.1,?_⟩
  intro v hv
  simpa only [FiniteAlternating.parityHeight, height01] using h.2.2 v hv

/-- Every true alternating-boundary height has the required planar parity. -/
def planarOfHeight01 (h : Height01 D) : PlanarHeight (D : Set Lattice) := by
  refine ⟨fun v => h.1 ⟨v.1,v.2⟩,?_,?_⟩
  · intro v w ha
    exact h.2.1 ⟨v.1,v.2⟩ ⟨w.1,w.2⟩ ha
  · intro v hv
    exact FiniteAlternating.height01_even D (toAlternating h) ⟨v.1,v.2⟩ hv

/-- Every actual absolute height is at least the alternating nonnegative
height, including odd vertices. -/
lemma alternating_le_abs (h : Height01 D) (v : D) : height01 v.1 ≤ |h.1 v| := by
  by_cases he : EvenVertex v.1
  · simpa [height01,he] using abs_nonneg (h.1 v)
  · have ho := FiniteAlternating.height01_odd D (toAlternating h) v he
    change Odd (h.1 v) at ho
    have hn : h.1 v ≠ 0 := by
      rcases ho with ⟨k,hk⟩
      omega
    have hp : 0 < |h.1 v| := abs_pos.mpr hn
    simp only [height01,if_neg he]
    omega

/-- The retained vertices for the smaller zero-boundary height law. -/
def retainedSet (D E : Finset Lattice) : Set (D : Set Lattice) :=
  {v | v.1 ∉ E ∨ ∃ hv : v.1 ∈ E, (⟨v.1,hv⟩ : E) ∈ internalBoundary E}

/-- A larger boundary vertex always belongs to the retained set. -/
lemma mem_retainedSet_of_boundary (hED : E ⊆ D) (v : D)
    (hv : v ∈ internalBoundary D) : (⟨v.1,v.2⟩ : (D : Set Lattice)) ∈ retainedSet D E := by
  by_cases he : v.1 ∈ E
  · exact Or.inr ⟨he,boundary_restrict hED v hv he⟩
  · exact Or.inl he

/-- Exact absolute observation law on the larger signed height carrier. -/
abbrev ObservedHeight01 (S : Set (D : Set Lattice)) (a : (D : Set Lattice) → ℤ) :=
  {h : Height01 D // ∀ v ∈ S, |h.1 ⟨v.1,v.2⟩| = a v}

/-- Identify the exact observed height fibre with the actual planar carrier
used by the comparison proof. -/
def observedEquiv (hD : EvenBoundary D)
    (S : Set (D : Set Lattice)) (a : (D : Set Lattice) → ℤ)
    (hS : ∀ v ∈ internalBoundary D, (⟨v.1,v.2⟩ : (D : Set Lattice)) ∈ S)
    (ha : ∀ v ∈ internalBoundary D, a ⟨v.1,v.2⟩ = 0) :
    ObservedHeight01 S a ≃ AbsoluteBoundaryHeight S a where
  toFun h := ⟨planarOfHeight01 h.1,h.2⟩
  invFun h := by
    refine ⟨⟨fun v => h.1.1 ⟨v.1,v.2⟩,?_,?_⟩,h.2⟩
    · intro v w hvw
      exact h.1.2.1 (v := ⟨v.1,v.2⟩) (w := ⟨w.1,w.2⟩) hvw
    · intro v hv
      have hh := h.2 ⟨v.1,v.2⟩ (hS v hv)
      rw [ha v hv] at hh
      rw [show height01 v.1 = 0 by simp [height01,hD v hv]]
      exact abs_eq_zero.mp hh
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- The exact padded smaller law is one of those planar observation fibres. -/
def paddedPlanarEquiv (hED : E ⊆ D) (hD : EvenBoundary D) :
    PaddedHeight D E ≃ AbsoluteBoundaryHeight (retainedSet D E) (fun v => height01 v.1) :=
  (Equiv.refl _).trans (observedEquiv hD (retainedSet D E) (fun v => height01 v.1)
    (mem_retainedSet_of_boundary hED) (fun v hv => by simp [height01,hD v hv]))

/-- The high exterior observations dominate the exact padded low observations
on every retained vertex. This is a pathwise assertion on the common domain. -/
theorem initial_observations_ordered (h : Height01 D) :
    ∀ v ∈ retainedSet D E, height01 v.1 ≤ |h.1 ⟨v.1,v.2⟩| := by
  intro v _hv
  exact alternating_le_abs h ⟨v.1,v.2⟩

end
end SquareIce.RaySpinka.CommonDomainObservation
