import SquareIce.RaySpinka.Exploration.ActualOrderedInitialState

set_option warningAsError true

/-! A terminal client of the actual adaptive ordered maximal-domain search.
The exploration is charged by the original finite-volume height laws, and
both terminal posterior configurations vanish on a successful exact-zero
boundary.  This is one finite history step, not the full two-search coupling. -/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.AdaptiveTerminalClient
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D : Set Lattice} [Fintype D] {M : ℕ}
variable [Admissible (boundedSignedData (D := D) M)]

/-- The cap-cardinality fuel always suffices, uniformly in the initial
history.  The support quantifier is over the actual ordered PMF recursion. -/
theorem explore_stopped_of_card {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteAlternating.FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (s : OrderedObservationState D M)
    {t : OrderedObservationState D M}
    (ht : t ∈ (explore (nextSite F hFD hF a root ha P p) (F.card + 1) s).support) :
    nextSite F hFD hF a root ha P p t = none := by
  apply explore_terminal hFD hF a root ha P p (F.card + 1) s _ ht
  have hcard : (F \ observedIn F s).card ≤ F.card := by
    apply Finset.card_le_card
    exact Finset.sdiff_subset
  omega

/-- Every history charged by the first adaptive search is terminal after the
specified finite fuel. -/
theorem firstSearch_stopped {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop)
    {t : OrderedObservationState (D : Set Lattice) M}
    (ht : t ∈ (firstSearch hM hED hD hE k F hFD hF a root ha P p).support) :
    nextSite F (fun _ hv => hFD hv) hF a root ha P p t = none := by
  rw [firstSearch] at ht
  obtain ⟨s, hs, hst⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨h, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  subst s
  exact explore_stopped_of_card (fun _ hv => hFD hv) hF a root ha P p
    (initialState hM hED hD hE h k) hst

/-- On a successful exact-zero outcome of the actual first search, the two
charged terminal posterior configurations are both literally zero on every
vertex of the selected internal boundary. -/
theorem firstSearch_common_zero_boundary {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop)
    {t : OrderedObservationState (D : Set Lattice) M}
    (ht : t ∈ (firstSearch hM hED hD hE k F hFD hF a root ha P
      (fun z => z = 0)).support)
    {G : Finset V}
    (hG : possible F hF a root ha P (fun z => z = 0) t = some G)
    {x y : AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (hx : x ∈ t.lowLaw.support) (hy : y ∈ t.highLaw.support) :
    ∀ v : ↥(D : Set Lattice), v.1 ∈ bd G → x.1.1 v = 0 ∧ y.1.1 v = 0 := by
  exact common_zero_boundary (fun _ hv => hFD hv) hF a root ha P t
    (firstSearch_stopped hM hED hD hE k F hFD hF a root ha P (fun z => z = 0) ht)
    hG hx hy

end
end SquareIce.RaySpinka.AdaptiveTerminalClient
