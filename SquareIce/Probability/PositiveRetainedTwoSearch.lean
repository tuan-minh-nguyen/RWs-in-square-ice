import SquareIce.Probability.RaySpinkaRetainedHistorySecondOutsideIn
import SquareIce.Probability.RaySpinkaMaximalDomainCommonInteriorClient

set_option warningAsError true

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.PositiveRetainedTwoSearch
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce.RaySpinka.MaximalDomainCommonInteriorClient
open SquareIce.RaySpinka.AdaptiveChargedHistoryClient
open SquareIce.RaySpinka.RetainedHistorySecondOutsideIn

noncomputable section
local instance positiveRetainedTwoSearchPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

def positiveAlternatingHeight (D : Finset Lattice) : Height01 D where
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
    (positiveAlternatingHeight D).1 ⟨v, hv⟩ = 0 := by
  simp [positiveAlternatingHeight, FiniteHeight.height01, he]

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
      (fun v => True ∧ heightGood (fun z => z = 0) (positiveAlternatingHeight D) v) E := by
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  simp only [heightGood, dif_pos (hED u.2)]
  rw [alternatingHeight_eq_zero (hED u.2) he, abs_zero]

def positiveFlatState {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (k : Height01 E) : OrderedObservationState (D : Set Lattice) M :=
  initialState hM hED hD hE (positiveAlternatingHeight D) k

private lemma flatState_admissibleCap {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    {root : Lattice} (hroot : root ∈ E) :
    Admissible E root
      (fun v => True ∧ highGood (fun z => z = 0)
        (positiveFlatState hM hED hD hE k) v) E := by
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  have hret : (⟨u.1, hED u.2⟩ : (D : Set Lattice)) ∈ retainedSet D E :=
    Or.inr ⟨u.2, hu⟩
  simp only [highGood,
    dif_pos (show u.1 ∈ (D : Set Lattice) from hED u.2)]
  change highRecord E (positiveAlternatingHeight D) ⟨u.1, hED u.2⟩ = 0
  rw [highRecord_observed (positiveAlternatingHeight D) hret,
    alternatingHeight_eq_zero (hED u.2) he, abs_zero]

private lemma flatState_possible {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    possible E hF a root ha (fun _ => True) (fun z => z = 0)
      (positiveFlatState hM hED hD hE k) = some E := by
  exact possible_eq_cap hF ha (fun _ => True)
    (highGood (fun z => z = 0) (positiveFlatState hM hED hD hE k))
    (observedIn E (positiveFlatState hM hED hD hE k))
    (flatState_admissibleCap hM hED hD hE hF k hroot)

private lemma flatState_boundary_observed {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (k : Height01 E) : bd E ⊆ observedIn E (positiveFlatState hM hED hD hE k) := by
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
      (fun z => z = 0) (positiveFlatState hM hED hD hE k) = none := by
  have hp := flatState_possible hM hED hD hE hF k a root ha hroot
  have hb : ¬ (bd E \ observedIn E (positiveFlatState hM hED hD hE k)).Nonempty := by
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
    positiveFlatState hM hED hD hE k ∈
      (firstSearch hM hED hD hE k E hED hF a root ha
        (fun _ => True) (fun z => z = 0)).support := by
  rw [firstSearch]
  apply (PMF.mem_support_bind_iff _ _ _).2
  refine ⟨positiveFlatState hM hED hD hE k, ?_, ?_⟩
  · apply (PMF.mem_support_map_iff _ _ _).2
    exact ⟨positiveAlternatingHeight D, PMF.mem_support_uniformOfFintype _, rfl⟩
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

/-- The signed high observation on the realized alternating branch. -/

def positiveHighObservation {D E : Finset Lattice} (_hED : E ⊆ D) :
    ObservedHeight (retainedSet D E) (highRecord E (positiveAlternatingHeight D)) :=
  ⟨positiveAlternatingHeight D, fun _ hv => (highRecord_observed (positiveAlternatingHeight D) hv).symm⟩

def positiveLowObservation {D E : Finset Lattice} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) :
    ObservedHeight (retainedSet D E) (fun v => FiniteHeight.height01 v.1) :=
  ⟨(pad hED hD hE k (fun _ => false)).1, (pad hED hD hE k (fun _ => false)).2⟩

private lemma highObservation_level {D E : Finset Lattice} (hED : E ⊆ D)
    (hE : EvenBoundary E) : LevelOnBoundary hED (positiveHighObservation hED).1 0 := by
  intro v hv
  exact alternatingHeight_eq_zero (hED v.2) (hE v hv)

private lemma lowObservation_level {D E : Finset Lattice} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) :
    LevelOnBoundary hED (positiveLowObservation hED hD hE k).1 0 := by
  intro v hv
  have hret : (⟨v.1, hED v.2⟩ : D) ∈ retainedSet D E := Or.inr ⟨v.2, hv⟩
  have ha := (positiveLowObservation hED hD hE k).2 ⟨v.1, hED v.2⟩ hret
  exact abs_eq_zero.mp (by simpa [FiniteHeight.height01, hE v hv] using ha)

private lemma highObservation_largest {D E : Finset Lattice} (hED : E ⊆ D)
    (hE : EvenBoundary E) (hF : FiniteAlternating.FiniteSimplyConnected E)
    {a root : Lattice} (ha : a ∉ E) (hroot : root ∈ E) :
    largestActual hF ha root (fun _ => True)
      (heightGood (fun z => z = 0) (positiveHighObservation hED).1) = some E := by
  apply possible_eq_cap hF ha (fun _ => True)
    (heightGood (fun z => z = 0) (positiveHighObservation hED).1) E
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  simp only [heightGood, dif_pos (hED u.2)]
  change |(positiveAlternatingHeight D).1 ⟨u.1, hED u.2⟩| = 0
  rw [alternatingHeight_eq_zero (hED u.2) he, abs_zero]

private lemma lowObservation_largest {D E : Finset Lattice} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    {a root : Lattice} (ha : a ∉ E) (hroot : root ∈ E) :
    largestActual hF ha root (fun _ => True)
      (heightGood (fun z => z = 0) (positiveLowObservation hED hD hE k).1) = some E := by
  apply possible_eq_cap hF ha (fun _ => True)
    (heightGood (fun z => z = 0) (positiveLowObservation hED hD hE k).1) E
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  simp only [heightGood, dif_pos (hED u.2)]
  have hret : (⟨u.1, hED u.2⟩ : D) ∈ retainedSet D E := Or.inr ⟨u.2, hu⟩
  have ha := (positiveLowObservation hED hD hE k).2 ⟨u.1, hED u.2⟩ hret
  simpa [FiniteHeight.height01, he] using ha

/-- The complete adaptive composition: run the original first search, then run
its retained-history second search, and only then charge both actual posterior
fibres.  The middle state is the same state consumed by the second search. -/
def retainedTwoSearchChargedHistory {D E F : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop)
    (n : ℕ) : PMF (OrderedObservationState (D : Set Lattice) M ×
      AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)) :=
  (firstSearch hM hED hD hE k F hFD hF a root ha P p).bind
    (secondOutsideInChargedHistory (fun _ hv => hFD hv) hF a root ha P p n)

/-- Forgetting all revealed histories after both searches leaves exactly the
original padded smaller law and original larger uniform law, in that order. -/
theorem retainedTwoSearchChargedHistory_marginals
    {D E F : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]
    (k : Height01 E) (hFD : F ⊆ D)
    (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop)
    (n : ℕ) :
    (retainedTwoSearchChargedHistory hM hED hD hE k hFD hF a root ha P p n).map
        (fun z => z.2.1) =
      (PMF.uniformOfFintype (PaddedHeight D E)).map (fun h => toAmbient hM h.1) ∧
    (retainedTwoSearchChargedHistory hM hED hD hE k hFD hF a root ha P p n).map
        (fun z => z.2.2) =
      (PMF.uniformOfFintype (Height01 D)).map (toAmbient hM) := by
  constructor
  · rw [retainedTwoSearchChargedHistory, PMF.map_bind]
    have hsecond (s : OrderedObservationState (D : Set Lattice) M) :
        (secondOutsideInChargedHistory (fun _ hv => hFD hv) hF a root ha P p n s).map
          (fun z => z.2.1) = s.lowLaw :=
      (secondOutsideInChargedHistory_marginals
        (fun _ hv => hFD hv) hF a root ha P p n s).1
    simp_rw [hsecond]
    exact (firstSearch_marginals hM hED hD hE k F hFD hF a root ha P p).1
  · rw [retainedTwoSearchChargedHistory, PMF.map_bind]
    have hsecond (s : OrderedObservationState (D : Set Lattice) M) :
        (secondOutsideInChargedHistory (fun _ hv => hFD hv) hF a root ha P p n s).map
          (fun z => z.2.2) = s.highLaw :=
      (secondOutsideInChargedHistory_marginals
        (fun _ hv => hFD hv) hF a root ha P p n s).2
    simp_rw [hsecond]
    exact (firstSearch_marginals hM hED hD hE k F hFD hF a root ha P p).2

/-- The shared normalized interior on the same explicit alternating branch.
Both boundary heights are literally `6 * 0 = 0`. -/
def positiveBranchCommonInterior {D E : Finset Lattice} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 E)] [Nonempty (Height01 E)] (k : Height01 E) :
    PMF (Height01 D × Height01 D) :=
  commonInteriorSplice hED hED hE (positiveHighObservation hED).1
    (positiveLowObservation hED hD hE k).1 0 0
    (highObservation_level hED hE) (lowObservation_level hED hD hE k)

/-- On the alternating fibre the second, low-observation candidate is again
the whole cap.  This is a proof from the zero even boundary, not a successful
outcome premise. -/
private lemma flatState_secondPossible {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0)
      (positiveFlatState hM hED hD hE k) = some E := by
  unfold secondPossible possible
  apply possible_eq_cap hF ha (fun _ => True)
    (highGood (fun z => z = 0) _) (observedIn E _)
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  simp only [highGood,
    dif_pos (show u.1 ∈ (D : Set Lattice) from hED u.2)]
  change FiniteHeight.height01 u.1 = 0
  simp [FiniteHeight.height01, he]

/-- The successful second candidate has no unobserved boundary vertex.  Hence
its finite exploration is the retained point mass, for every supplied fuel. -/
private lemma flatState_secondStopped {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0)
      (positiveFlatState hM hED hD hE k) = none := by
  have hp := flatState_secondPossible hM hED hD hE hF k a root ha hroot
  unfold secondPossible at hp
  have hb : ¬ (bd E \ observedIn E (positiveFlatState hM hED hD hE k)).Nonempty := by
    intro h
    obtain ⟨v, hv⟩ := h
    exact (Finset.mem_sdiff.mp hv).2
      (flatState_boundary_observed hM hED hD hE k (Finset.mem_sdiff.mp hv).1)
  unfold secondNextSite nextSite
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

/-- Both source selectors stop successfully on the same positive branch, with
the same cap, zero predicate and already observed cap boundary. -/
theorem positiveFlatState_twoSearch_commonCap {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    possible E hF a root ha (fun _ => True) (fun z => z = 0)
        (positiveFlatState hM hED hD hE k) = some E ∧
    secondPossible (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0)
        (positiveFlatState hM hED hD hE k) = some E ∧
    nextSite E (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0)
        (positiveFlatState hM hED hD hE k) = none ∧
    secondNextSite (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0)
        (positiveFlatState hM hED hD hE k) = none ∧
    bd E ⊆ observedIn E (positiveFlatState hM hED hD hE k) := by
  exact ⟨flatState_possible hM hED hD hE hF k a root ha hroot,
    flatState_secondPossible hM hED hD hE hF k a root ha hroot,
    flatState_stopped hM hED hD hE hF k a root ha hroot,
    flatState_secondStopped hM hED hD hE hF k a root ha hroot,
    flatState_boundary_observed hM hED hD hE k⟩

/-- The fully composed first-and-second-search law has a strictly nonzero atom
on the explicit alternating fibre.  Its final state is the same retained state:
both searches have stopped successfully, and the two signed samples come from
the actual low/high posterior fibres of that state. -/
theorem positiveFlatState_retainedTwoSearch_atom {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) (n : ℕ) :
    retainedTwoSearchChargedHistory hM hED hD hE k hED hF a root ha
      (fun _ => True) (fun z => z = 0) n
      (positiveFlatState hM hED hD hE k,
        toAmbient hM (positiveLowObservation hED hD hE k).1,
        toAmbient hM (positiveHighObservation hED).1) ≠ 0 := by
  let s := positiveFlatState hM hED hD hE k
  let xl : ObservedFibre (M := M) s.observed s.low :=
    ⟨toAmbient hM (positiveLowObservation hED hD hE k).1,
      (positiveLowObservation hED hD hE k).2⟩
  let xh : ObservedFibre (M := M) s.observed s.high :=
    ⟨toAmbient hM (positiveHighObservation hED).1,
      (positiveHighObservation hED).2⟩
  have hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support :=
    firstSearch_flatState_support hM hED hD hE hF k a root ha hroot
  have hx : xl.1 ∈ s.lowLaw.support := lowLaw_subtype_support s xl
  have hy : xh.1 ∈ s.highLaw.support := highLaw_subtype_support s xh
  have ht : s ∈ (secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).support := by
    rw [secondOutsideInSearch, explore_of_stopped _ _
      (flatState_secondStopped hM hED hD hE hF k a root ha hroot) n]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  have hsecond : (s, xl.1, xh.1) ∈
      (secondOutsideInChargedHistory (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0) n s).support := by
    apply (PMF.mem_support_iff _ _).2
    rw [secondOutsideInChargedHistory_apply]
    exact mul_ne_zero
      (mul_ne_zero
        ((secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
          (fun _ => True) (fun z => z = 0) n s).mem_support_iff s |>.mp ht)
        ((s.lowLaw.mem_support_iff xl.1).mp hx))
      ((s.highLaw.mem_support_iff xh.1).mp hy)
  change retainedTwoSearchChargedHistory hM hED hD hE k hED hF a root ha
    (fun _ => True) (fun z => z = 0) n (s, xl.1, xh.1) ≠ 0
  apply (PMF.mem_support_iff _ _).1
  rw [retainedTwoSearchChargedHistory]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨s, hs, hsecond⟩

/-- Every observation already retained before the second search is preserved
by the two signed fields in the positive composed atom. -/
theorem positiveFlatState_atom_preserves_observations {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) :
    ∀ v : (D : Set Lattice), v ∈ (positiveFlatState hM hED hD hE k).observed →
      |(toAmbient hM (positiveLowObservation hED hD hE k).1).1.1 v| =
          (positiveFlatState hM hED hD hE k).low v ∧
      |(toAmbient hM (positiveHighObservation hED).1).1.1 v| =
          (positiveFlatState hM hED hD hE k).high v := by
  let s := positiveFlatState hM hED hD hE k
  let xl : ObservedFibre (M := M) s.observed s.low :=
    ⟨toAmbient hM (positiveLowObservation hED hD hE k).1,
      (positiveLowObservation hED hD hE k).2⟩
  let xh : ObservedFibre (M := M) s.observed s.high :=
    ⟨toAmbient hM (positiveHighObservation hED).1,
      (positiveHighObservation hED).2⟩
  have hx : xl.1 ∈ s.lowLaw.support := lowLaw_subtype_support s xl
  have hy : xh.1 ∈ s.highLaw.support := highLaw_subtype_support s xh
  intro v hv
  exact ⟨lowLaw_observation s hx v hv, highLaw_observation s hy v hv⟩

/-- The two actual posterior fibres occurring in the positive atom are the
original conditional fibres, not new independent fields. -/
theorem positiveFlatState_exactPosteriorLaws {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]
    (k : Height01 E) :
    (positiveFlatState hM hED hD hE k).lowLaw =
        (PMF.uniformOfFintype (PaddedHeight D E)).map (fun h => toAmbient hM h.1) ∧
    (positiveFlatState hM hED hD hE k).highLaw =
      (uniformPosterior (ActualOrderedInitialState.reveal E)
        (ActualOrderedInitialState.reveal E (positiveAlternatingHeight D))).map
          (toAmbient hM) := by
  exact ⟨initial_lowLaw hM hED hD hE (positiveAlternatingHeight D) k,
    initial_highLaw hM hED hD hE (positiveAlternatingHeight D) k⟩

/-- The two concrete signed heights in the charged atom have the same actual
largest maximal domain, at their original levels. -/
theorem positiveObservations_commonLargestActual {D E : Finset Lattice}
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    largestActual hF ha root (fun _ => True)
        (heightGood (fun z => z = 0) (positiveHighObservation hED).1) = some E ∧
    largestActual hF ha root (fun _ => True)
        (heightGood (fun z => z = 0)
          (positiveLowObservation hED hD hE k).1) = some E := by
  exact ⟨highObservation_largest hED hE hF ha hroot,
    lowObservation_largest hED hD hE hF k ha hroot⟩

/-- One common interior sample on the realized two-search branch has exactly
both actual maximal-selection posterior marginals.  It preserves both signed
exteriors and gives literal normalized-height and colour agreement on `E`. -/
theorem positiveBranchCommonInterior_sourceMarginals
    {D E : Finset Lattice} (hED : E ⊆ D) (hD : EvenBoundary D)
    (hE : EvenBoundary E) [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    letI : Nonempty
      (ObservedHeight (retainedSet D E)
        (highRecord E (positiveAlternatingHeight D))) :=
      ⟨positiveHighObservation hED⟩
    letI : Nonempty
      (ObservedHeight (retainedSet D E) (fun v => FiniteHeight.height01 v.1)) :=
      ⟨positiveLowObservation hED hD hE k⟩
    (positiveBranchCommonInterior hED hD hE k).map Prod.fst =
      (uniformPosterior
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E)
          (highRecord E (positiveAlternatingHeight D)))
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E)
          (highRecord E (positiveAlternatingHeight D))
          (positiveHighObservation hED))).map Subtype.val ∧
    (positiveBranchCommonInterior hED hD hE k).map Prod.snd =
      (uniformPosterior
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (fun v => FiniteHeight.height01 v.1))
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (fun v => FiniteHeight.height01 v.1)
          (positiveLowObservation hED hD hE k))).map Subtype.val ∧
    ∀ q ∈ (positiveBranchCommonInterior hED hD hE k).support,
      (∀ v : E, q.1.1 ⟨v.1, hED v.2⟩ - 6 * 0 = q.2.1 ⟨v.1, hED v.2⟩ - 6 * 0) ∧
      (∀ v : E, (q.1.1 ⟨v.1, hED v.2⟩ : ZMod 3) =
        (q.2.1 ⟨v.1, hED v.2⟩ : ZMod 3)) ∧
      (∀ v : D, Retained (E := E) v →
        q.1.1 v = (positiveHighObservation hED).1.1 v) ∧
      (∀ v : D, Retained (E := E) v →
        q.2.1 v = (positiveLowObservation hED hD hE k).1.1 v) := by
  let _ : Nonempty
      (ObservedHeight (retainedSet D E)
        (highRecord E (positiveAlternatingHeight D))) :=
    ⟨positiveHighObservation hED⟩
  let _ : Nonempty
      (ObservedHeight (retainedSet D E) (fun v => FiniteHeight.height01 v.1)) :=
    ⟨positiveLowObservation hED hD hE k⟩
  have hS : ∀ v ∈ retainedSet D E, Retained (E := E) v := fun _ hv => hv
  have hhl := highObservation_level hED hE
  have hll := lowObservation_level hED hD hE k
  have hhs := highObservation_largest hED hE hF ha hroot
  have hls := lowObservation_largest hED hD hE hF k ha hroot
  have hfst : (positiveBranchCommonInterior hED hD hE k).map Prod.fst =
      (uniformPosterior
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E)
          (highRecord E (positiveAlternatingHeight D)))
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E)
          (highRecord E (positiveAlternatingHeight D))
          (positiveHighObservation hED))).map Subtype.val := by
    exact commonInteriorSplice_selection_fst hF ha (fun _ => True) (fun z => z = 0)
      (retainedSet D E) (highRecord E (positiveAlternatingHeight D))
      (positiveHighObservation hED) hED hED hE 0 0 hhl hhs hS
      (positiveLowObservation hED hD hE k).1 hll
  have hsnd : (positiveBranchCommonInterior hED hD hE k).map Prod.snd =
      (uniformPosterior
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (fun v => FiniteHeight.height01 v.1))
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (fun v => FiniteHeight.height01 v.1)
          (positiveLowObservation hED hD hE k))).map Subtype.val := by
    exact commonInteriorSplice_selection_snd hF ha (fun _ => True) (fun z => z = 0)
      (retainedSet D E) (fun v => FiniteHeight.height01 v.1)
      (positiveLowObservation hED hD hE k) hED hED hE 0 0 hll hls hS
      (positiveHighObservation hED).1 hhl
  refine ⟨hfst, hsnd, ?_⟩
  intro q hq
  refine ⟨commonInteriorSplice_normalized hED hED hE (positiveHighObservation hED).1
      (positiveLowObservation hED hD hE k).1 0 0 hhl hll hq,
    commonInteriorSplice_colors hED hED hE (positiveHighObservation hED).1
      (positiveLowObservation hED hD hE k).1 0 0 hhl hll hq, ?_, ?_⟩
  · exact commonInteriorSplice_retained_fst hED hED hE (positiveHighObservation hED).1
      (positiveLowObservation hED hD hE k).1 0 0 hhl hll hq
  · exact commonInteriorSplice_retained_snd hED hED hE (positiveHighObservation hED).1
      (positiveLowObservation hED hD hE k).1 0 0 hhl hll hq

end
end SquareIce.RaySpinka.PositiveRetainedTwoSearch
