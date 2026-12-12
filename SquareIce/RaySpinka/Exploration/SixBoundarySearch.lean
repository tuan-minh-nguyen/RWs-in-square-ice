import SquareIce.RaySpinka.Exploration.FirstSearchProtection
import SquareIce.RaySpinka.Geometry.MaximalDomainSelectionFibre

set_option warningAsError true

/-!
# Ordered search for a boundary at height divisible by six

In Step 2 of Ray–Spinka, §4.2, we stop the joint exploration when the
higher absolute height first has a boundary at a multiple of six.
All completions of the observations select the same domain. On its
boundary the order holds for every pair of signed completions.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SixBoundarySearch

open FiniteHeight EvenDomainPadding ExactAbsoluteObservation OrderedMaximalSearch
open ActualOrderedInitialState AdaptiveTerminalClient SearchExteriorPosterior
open MaximalEvenDomain MaximalDomainSelectionFibre
open SquareIce.RaySpinkaPlanarFKG

variable {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (hF : FiniteAlternating.FiniteSimplyConnected E)
    (a root : Lattice) (ha : a ∉ E)
    {s : OrderedObservationState (D : Set Lattice) M}

/-- Every signed completion on the high side selects the terminal domain,
including the case where no admissible domain exists. -/
theorem high_selection
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun r => (6 : ℤ) ∣ r)).support)
    (y : ObservedHeight s.observed s.high) :
    largestActual hF ha root (fun _ => True) (heightGood (fun r => (6 : ℤ) ∣ r) y.1) =
      possible E hF a root ha (fun _ => True) (fun r => (6 : ℤ) ∣ r) s := by
  let p := fun r => (6 : ℤ) ∣ r
  let P : Lattice → Prop := fun _ => True
  have stop := firstSearch_stopped hM hED hD hE k E hED hF a root ha P p hs
  have agree : ∀ v ∈ observedIn E s, highGood p s v ↔ heightGood p y.1 v := by
    intro v hv
    simp only [observedIn, Finset.mem_filter] at hv
    obtain ⟨_, hd, ho⟩ := hv
    have hd' : v ∈ D := hd
    rw [highGood, dif_pos hd, heightGood, dif_pos hd']
    exact iff_of_eq (congrArg p (y.2 ⟨v, hd'⟩ ho).symm)
  have correct := terminal_correct (fun _ hv => hED hv) hF a root ha P p s
    (heightGood p y.1) stop agree
  change largestActual hF ha root P (heightGood p y.1) = possible E hF a root ha P p s
  cases hsel : possible E hF a root ha P p s with
  | none =>
    rw [hsel] at correct
    cases hact : largestActual hF ha root P (heightGood p y.1) with
    | none => rfl
    | some G => exact (correct ⟨G, (largestActual_some hF ha hact).1⟩).elim
  | some G =>
    rw [hsel] at correct
    obtain ⟨_, hG, hmax⟩ := correct
    cases hact : largestActual hF ha root P (heightGood p y.1) with
    | none =>
      exact ((largestPossible_none_iff hF ha root P (heightGood p y.1) E).mp hact
        ⟨G, actual_compatible E hG⟩).elim
    | some H =>
      obtain ⟨hH, hmax'⟩ := largestActual_some hF ha hact
      exact congrArg some (Finset.Subset.antisymm (hmax H hH) (hmax' G hG))

/-- We retain the absolute-height order on the whole selected boundary
even after sampling the signs. -/
theorem boundary_order
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun r => (6 : ℤ) ∣ r)).support)
    {G : Finset Lattice}
    (hG : possible E hF a root ha (fun _ => True) (fun r => (6 : ℤ) ∣ r) s = some G)
    (x : ObservedHeight s.observed s.low) (y : ObservedHeight s.observed s.high) :
    ∀ v : D, v.1 ∈ bd G → |x.1.1 v| ≤ |y.1.1 v| := by
  have stop := firstSearch_stopped hM hED hD hE k E hED hF a root ha
    (fun _ => True) (fun r => (6 : ℤ) ∣ r) hs
  have hbd := nextSite_none_boundary (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun r => (6 : ℤ) ∣ r) s stop hG
  intro v hv
  have ho := ((mem_observedIn v.2).mp (hbd hv)).2
  rw [x.2 v ho, y.2 v ho]
  exact s.ordered _ ho

end SquareIce.RaySpinka.SixBoundarySearch
