import SquareIce.Probability.RaySpinkaAdaptiveChargedHistoryClient
import SquareIce.Probability.RaySpinkaActualInitialDomains
import SquareIce.Probability.RaySpinkaMaximalDomainSelectionFibre

set_option warningAsError true

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.PositiveMaximalHistory
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.AdaptiveChargedHistoryClient
open SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section
local instance positiveMaximalHistoryPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The nonconstant alternating height is a genuine vertex of every finite
alternating-boundary carrier.  It vanishes at every even vertex and is one at
every odd vertex. -/
private def alternatingHeight (D : Finset Lattice) : Height01 D where
  val := fun v => FiniteHeight.height01 v.1
  property := by
    constructor
    · intro v w hvw
      exact (isHeight_iff_adjacent FiniteHeight.height01).mp
        FiniteHeight.height01_isHeight v.1 w.1 hvw
    · intro v hv
      rfl

private lemma alternatingHeight_eq_zero {D : Finset Lattice} {v : Lattice}
    (hv : v ∈ D) (he : EvenVertex v) :
    (alternatingHeight D).1 ⟨v, hv⟩ = 0 := by
  simp [alternatingHeight, FiniteHeight.height01, he]

/-- The full cap is its own largest compatible domain whenever it is
admissible.  This is independent of the already observed set. -/
private lemma possible_eq_cap {E : Finset Lattice} {root a : Lattice}
    (hF : FiniteAlternating.FiniteSimplyConnected E) (ha : a ∉ E)
    (P good : Lattice → Prop) (S : Finset Lattice)
    (hE : Admissible E root (fun v => P v ∧ good v) E) :
    largestPossible hF ha root P good S = some E := by
  cases hs : largestPossible hF ha root P good S with
  | none =>
      exact ((largestPossible_none_iff hF ha root P good S).mp hs
        ⟨E, actual_compatible S hE⟩).elim
  | some G =>
      have hG := largestPossible_some hF ha hs
      have hEG : E ⊆ G := hG.2 E (actual_compatible S hE)
      have hGE : G ⊆ E := hG.1.1
      have heq : G = E := Finset.Subset.antisymm hGE hEG
      exact congrArg some heq

private lemma alternatingHeight_admissibleCap
    {D E : Finset Lattice} (hED : E ⊆ D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) {root : Lattice}
    (hroot : root ∈ E) :
    Admissible E root
      (fun v => True ∧ heightGood (fun z => z = 0) (alternatingHeight D) v) E := by
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  simp only [heightGood, dif_pos (hED u.2)]
  rw [alternatingHeight_eq_zero (hED u.2) he, abs_zero]

private def flatState {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (k : Height01 E) : OrderedObservationState (D : Set Lattice) M :=
  initialState hM hED hD hE (alternatingHeight D) k

private lemma flatState_admissibleCap {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    {root : Lattice} (hroot : root ∈ E) :
    Admissible E root
      (fun v => True ∧ highGood (fun z => z = 0)
        (flatState hM hED hD hE k) v) E := by
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  have hret : (⟨u.1, hED u.2⟩ : (D : Set Lattice)) ∈ retainedSet D E :=
    Or.inr ⟨u.2, hu⟩
  simp only [highGood,
    dif_pos (show u.1 ∈ (D : Set Lattice) from hED u.2)]
  change highRecord E (alternatingHeight D) ⟨u.1, hED u.2⟩ = 0
  rw [highRecord_observed (alternatingHeight D) hret,
    alternatingHeight_eq_zero (hED u.2) he, abs_zero]

private lemma flatState_possible {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    possible E hF a root ha (fun _ => True) (fun z => z = 0)
      (flatState hM hED hD hE k) = some E := by
  exact possible_eq_cap hF ha (fun _ => True)
    (highGood (fun z => z = 0) (flatState hM hED hD hE k))
    (observedIn E (flatState hM hED hD hE k))
    (flatState_admissibleCap hM hED hD hE hF k hroot)

private lemma flatState_boundary_observed {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (k : Height01 E) : bd E ⊆ observedIn E (flatState hM hED hD hE k) := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have hvD : u.1 ∈ D := hED u.2
  apply (mem_observedIn hvD).2
  refine ⟨u.2, ?_⟩
  change (⟨u.1, hvD⟩ : (D : Set Lattice)) ∈ retainedSet D E
  exact Or.inr ⟨u.2, hu⟩

private lemma flatState_stopped {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    nextSite E (fun _ hv => hED hv) hF a root ha (fun _ => True)
      (fun z => z = 0) (flatState hM hED hD hE k) = none := by
  have hp := flatState_possible hM hED hD hE hF k a root ha hroot
  have hb : ¬ (bd E \ observedIn E (flatState hM hED hD hE k)).Nonempty := by
    intro h
    obtain ⟨v, hv⟩ := h
    exact (Finset.mem_sdiff.mp hv).2
      (flatState_boundary_observed hM hED hD hE k (Finset.mem_sdiff.mp hv).1)
  unfold nextSite
  split
  · rename_i hn
    rw [hp] at hn
  · rename_i G hG
    have heq := Option.some.inj (hG.symm.trans hp)
    subst G
    split
    · rename_i hne
      exact (hb hne).elim
    · rfl

private lemma firstSearch_flatState_support {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    flatState hM hED hD hE k ∈
      (firstSearch hM hED hD hE k E hED hF a root ha
        (fun _ => True) (fun z => z = 0)).support := by
  rw [firstSearch]
  apply (PMF.mem_support_bind_iff _ _ _).2
  refine ⟨flatState hM hED hD hE k, ?_, ?_⟩
  · apply (PMF.mem_support_map_iff _ _ _).2
    exact ⟨alternatingHeight D, PMF.mem_support_uniformOfFintype _, rfl⟩
  · rw [explore_of_stopped _ _ (flatState_stopped hM hED hD hE hF k a root ha hroot)]
    exact (PMF.mem_support_pure_iff _ _).2 rfl

private lemma lowLaw_subtype_support {D : Set Lattice} [Fintype D] {M : ℕ}
    [Admissible (boundedSignedData (D := D) M)]
    (s : OrderedObservationState D M)
    (x : ObservedFibre (M := M) s.observed s.low) : x.1 ∈ s.lowLaw.support := by
  let _ := s.low_nonempty
  change x.1 ∈ ((PMF.uniformOfFintype
    (ObservedFibre (M := M) s.observed s.low)).map Subtype.val).support
  exact (PMF.mem_support_map_iff _ _ _).2
    ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩

private lemma highLaw_subtype_support {D : Set Lattice} [Fintype D] {M : ℕ}
    [Admissible (boundedSignedData (D := D) M)]
    (s : OrderedObservationState D M)
    (x : ObservedFibre (M := M) s.observed s.high) : x.1 ∈ s.highLaw.support := by
  let _ := s.high_nonempty
  change x.1 ∈ ((PMF.uniformOfFintype
    (ObservedFibre (M := M) s.observed s.high)).map Subtype.val).support
  exact (PMF.mem_support_map_iff _ _ _).2
    ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩

/-- A positive-mass branch of the actual first adaptive search.  On this
branch the terminal state selects the whole even cap, and both charged signed
posteriors have that same cap as their largest actual admissible domain. -/
theorem exists_positive_firstSearchChargedHistory_commonCap
    {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    ∃ (s : OrderedObservationState (D : Set Lattice) M)
      (x y : AmbientSigned (D := (D : Set Lattice)) (M := M)),
      firstSearchChargedHistory hM hED hD hE k E hED hF a root ha
        (fun _ => True) (fun z => z = 0) (s, x, y) ≠ 0 ∧
      possible E hF a root ha (fun _ => True) (fun z => z = 0) s = some E ∧
      nextSite E (fun _ hv => hED hv) hF a root ha (fun _ => True)
        (fun z => z = 0) s = none ∧
      bd E ⊆ observedIn E s ∧
      Admissible E root (fun v => True ∧ completionGood (fun z => z = 0) y v) E ∧
      (∀ H, Admissible E root (fun v => True ∧ completionGood (fun z => z = 0) y v) H →
        H ⊆ E) ∧
      Admissible E root (fun v => True ∧ completionGood (fun z => z = 0) x v) E ∧
      (∀ H, Admissible E root (fun v => True ∧ completionGood (fun z => z = 0) x v) H →
        H ⊆ E) := by
  let s := flatState hM hED hD hE k
  let xl : ObservedFibre (M := M) s.observed s.low := Classical.choice s.low_nonempty
  let xh : ObservedFibre (M := M) s.observed s.high := Classical.choice s.high_nonempty
  have hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support :=
    firstSearch_flatState_support hM hED hD hE hF k a root ha hroot
  have hx : xl.1 ∈ s.lowLaw.support := lowLaw_subtype_support s xl
  have hy : xh.1 ∈ s.highLaw.support := highLaw_subtype_support s xh
  have hmass : firstSearchChargedHistory hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0) (s, xl.1, xh.1) ≠ 0 := by
    rw [firstSearchChargedHistory_apply]
    exact mul_ne_zero
      (mul_ne_zero ((firstSearch hM hED hD hE k E hED hF a root ha
        (fun _ => True) (fun z => z = 0)).mem_support_iff s |>.mp hs)
        ((s.lowLaw.mem_support_iff xl.1).mp hx))
      ((s.highLaw.mem_support_iff xh.1).mp hy)
  have hp := flatState_possible hM hED hD hE hF k a root ha hroot
  have hc := firstSearchChargedHistory_success_certificate hM hED hD hE k E hED hF
    a root ha (fun _ => True) ((PMF.mem_support_iff _ _).2 hmass) hp
  refine ⟨s, xl.1, xh.1, hmass, hp, hc.1, hc.2.1, hc.2.2.1,
    hc.2.2.2.1, hc.2.2.2.2, ?_⟩
  intro H hH
  exact hH.1

end
end SquareIce.RaySpinka.PositiveMaximalHistory
