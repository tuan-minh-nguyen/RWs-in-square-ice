import SquareIce.Probability.RaySpinkaAdaptiveChargedHistoryClient
import SquareIce.Probability.RaySpinkaMaximalDomainSelectionFibre

set_option warningAsError true

/-! # The second outside-in search on a retained history

The second outside-in search chooses each query from the low absolute
observations. The paired version records both absolute values at each
queried vertex. The fallback search starts with two copies of the low
observations and keeps the original high signed law fixed. Its low history
and the original high signed field have a product law for each input state.
-/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.RetainedHistorySecondOutsideIn

open SquareIce.RaySpinka FiniteColoringModel FiniteHeight FiniteAlternating
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce.RaySpinka.AdaptiveChargedHistoryClient
open SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.EvenDomainPadding

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

section GenericSecondSearch

variable {D : Set Lattice} [Fintype D] {M : ℕ}
variable [SquareIce.RaySpinkaPlanarFKG.Admissible (boundedSignedData (D := D) M)]

/-- Copy the retained low absolute observations into both coordinates. -/
private def lowSelectionView (s : OrderedObservationState D M) :
    OrderedObservationState D M where
  observed := s.observed
  trace := s.trace
  low := s.low
  high := s.low
  ordered := fun _ _ => le_rfl
  low_nonempty := s.low_nonempty
  high_nonempty := s.low_nonempty

/-- The candidate selected by the actual low observations retained in `s`. -/
def secondPossible {F : Finset V} (_hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (s : OrderedObservationState D M) :
    Option (Finset V) :=
  possible F hF a root ha P p (lowSelectionView s)

/-- The next low-field query, or `none` on either a no-candidate branch or a
successful branch whose selected boundary has already been observed. -/
def secondNextSite {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (s : OrderedObservationState D M) : Option D :=
  nextSite F hFD hF a root ha P p (lowSelectionView s)

/-- A genuine finite second outside-in search. `hFD` is used only by the
selector. The recursive PMF is the original ordered observation recursion on
the actual retained histories. -/
def secondOutsideInSearch {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (n : ℕ)
    (s : OrderedObservationState D M) : PMF (OrderedObservationState D M) :=
  explore (secondNextSite hFD hF a root ha P p) n s

/-- The second search retains both exact original conditional interior laws. -/
theorem secondOutsideInSearch_marginals {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M) :
    (secondOutsideInSearch hFD hF a root ha P p n s).bind
        OrderedObservationState.lowLaw = s.lowLaw ∧
      (secondOutsideInSearch hFD hF a root ha P p n s).bind
        OrderedObservationState.highLaw = s.highLaw := by
  exact ⟨explore_bind_low _ n s, explore_bind_high _ n s⟩

/-- The second-search charged sample retains the terminal history and samples
both signed fields from that history's actual posterior fibres. -/
def secondOutsideInChargedHistory {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M) :
    PMF (OrderedObservationState D M ×
      AmbientSigned (D := D) (M := M) × AmbientSigned (D := D) (M := M)) :=
  chargedHistory (secondOutsideInSearch hFD hF a root ha P p n s)

/-- Exact point masses of the retained-history second-search law. -/
theorem secondOutsideInChargedHistory_apply {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s t : OrderedObservationState D M)
    (x y : AmbientSigned (D := D) (M := M)) :
    secondOutsideInChargedHistory hFD hF a root ha P p n s (t, x, y) =
      secondOutsideInSearch hFD hF a root ha P p n s t *
        t.lowLaw x * t.highLaw y := by
  exact chargedHistory_apply _ t x y

/-- Forgetting the second-search history leaves precisely the two input signed
posterior laws, in their original low/high order. -/
theorem secondOutsideInChargedHistory_marginals {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M) :
    (secondOutsideInChargedHistory hFD hF a root ha P p n s).map
        (fun z => z.2.1) = s.lowLaw ∧
      (secondOutsideInChargedHistory hFD hF a root ha P p n s).map
        (fun z => z.2.2) = s.highLaw := by
  constructor
  · rw [secondOutsideInChargedHistory, chargedHistory_map_low]
    exact (secondOutsideInSearch_marginals hFD hF a root ha P p n s).1
  · rw [secondOutsideInChargedHistory, chargedHistory_map_high]
    exact (secondOutsideInSearch_marginals hFD hF a root ha P p n s).2

/-- Both second-search outputs still satisfy every observation present before
the second stage. -/
theorem secondOutsideInChargedHistory_initial_observation {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s t : OrderedObservationState D M)
    {x y : AmbientSigned (D := D) (M := M)}
    (h : (t, x, y) ∈
      (secondOutsideInChargedHistory hFD hF a root ha P p n s).support)
    (v : D) (hv : v ∈ s.observed) :
    |x.1.1 v| = s.low v ∧ |y.1.1 v| = s.high v := by
  obtain ⟨ht, hx, hy⟩ := chargedHistory_support _ h
  obtain ⟨hsub, hvals⟩ := explore_retains _ n s ht
  exact ⟨(lowLaw_observation t hx v (hsub hv)).trans (hvals v hv).1,
    (highLaw_observation t hy v (hsub hv)).trans (hvals v hv).2⟩

/-- Cap-cardinality fuel suffices for the second low-field search, uniformly
in every retained input history. -/
theorem secondOutsideInSearch_terminal {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M)
    (hn : (F \ observedIn F s).card < n)
    {t : OrderedObservationState D M}
    (ht : t ∈ (secondOutsideInSearch hFD hF a root ha P p n s).support) :
    secondNextSite hFD hF a root ha P p t = none := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    let choose : OrderedObservationState D M → Option D :=
      secondNextSite hFD hF a root ha P p
    cases hq : choose s with
    | none =>
      rw [secondOutsideInSearch, explore_of_stopped choose s hq] at ht
      have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      exact hq
    | some v =>
      have hq' : nextSite F hFD hF a root ha P p (lowSelectionView s) =
          some v := hq
      obtain ⟨hvF, hv, _⟩ :=
        nextSite_some_spec hFD hF a root ha P p (lowSelectionView s) hq'
      have hv' : v ∉ s.observed := hv
      simp only [secondOutsideInSearch] at ht
      change t ∈ (explore choose (n + 1) s).support at ht
      simp only [explore, OrderedObservationState.step, hq, dif_pos hv'] at ht
      obtain ⟨u, hu, hut⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      have he := observedIn_advance s v hvF hv' hu
      have hno : v.1 ∉ observedIn F s := fun hm =>
        hv ((mem_observedIn v.2).1 hm).2
      have hd := unobserved_card_decrease hvF hno
      rw [← he] at hd
      exact ih (s := u) (t := t) (by omega) hut

/-- Every observation after the second stage was either already retained or
is a query in the prescribed finite cap. -/
theorem secondOutsideInSearch_observed_mem_or_mem_cap {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M)
    {t : OrderedObservationState D M}
    (ht : t ∈ (secondOutsideInSearch hFD hF a root ha P p n s).support) :
    ∀ v : D, v ∈ t.observed → v ∈ s.observed ∨ v.1 ∈ F := by
  induction n generalizing s t with
  | zero =>
    change t ∈ (PMF.pure s).support at ht
    have he := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    exact fun v hv => Or.inl hv
  | succ n ih =>
    let choose : OrderedObservationState D M → Option D :=
      secondNextSite hFD hF a root ha P p
    cases hq : choose s with
    | none =>
      rw [secondOutsideInSearch, explore_of_stopped choose s hq] at ht
      have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      exact fun v hv => Or.inl hv
    | some v =>
      have hq' : nextSite F hFD hF a root ha P p (lowSelectionView s) =
          some v := hq
      obtain ⟨hvF, hv, _⟩ :=
        nextSite_some_spec hFD hF a root ha P p (lowSelectionView s) hq'
      have hv' : v ∉ s.observed := hv
      simp only [secondOutsideInSearch] at ht
      change t ∈ (explore choose (n + 1) s).support at ht
      simp only [explore, OrderedObservationState.step, hq, dif_pos hv'] at ht
      obtain ⟨u, hu, hut⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      obtain ⟨hueq, _⟩ := advance_support_spec s v hv' hu
      intro w hw
      rcases ih (s := u) (t := t) hut w hw with huw | hwF
      · rw [hueq] at huw
        rcases huw with he | hs
        · subst w
          exact Or.inr hvF
        · exact Or.inl hs
      · exact Or.inr hwF

/-- No second-stage query enters the strict interior of a domain admissible
for any completion of the terminal low observations. This includes the
no-candidate branch and is the geometric input needed by exterior splicing. -/
theorem secondOutsideInSearch_protects_actual_domain {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M)
    {t : OrderedObservationState D M}
    (ht : t ∈ (secondOutsideInSearch hFD hF a root ha P p n s).support)
    (good : V → Prop)
    (hgood : ∀ v ∈ observedIn F t,
      highGood p (lowSelectionView t) v ↔ good v) :
    ∀ w ∈ observedIn F t, w ∉ observedIn F s → P w ∧
      ∀ G, Admissible F root (fun v => P v ∧ good v) G →
        w ∉ G ∨ w ∈ bd G := by
  induction n generalizing s t with
  | zero =>
    change t ∈ (PMF.pure s).support at ht
    have he := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    intro w hw hn
    exact (hn hw).elim
  | succ n ih =>
    let choose : OrderedObservationState D M → Option D :=
      secondNextSite hFD hF a root ha P p
    cases hq : choose s with
    | none =>
      rw [secondOutsideInSearch, explore_of_stopped choose s hq] at ht
      have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      intro w hw hn
      exact (hn hw).elim
    | some v =>
      have hq' : nextSite F hFD hF a root ha P p (lowSelectionView s) =
          some v := hq
      obtain ⟨hvF, hv, E, hE, hvbd⟩ :=
        nextSite_some_spec hFD hF a root ha P p (lowSelectionView s) hq'
      have hv' : v ∉ s.observed := hv
      simp only [secondOutsideInSearch] at ht
      change t ∈ (explore choose (n + 1) s).support at ht
      simp only [explore, OrderedObservationState.step, hq, dif_pos hv'] at ht
      obtain ⟨u, hu, hut⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      obtain ⟨hueq, hvals⟩ := advance_support_spec s v hv' hu
      have hst : s.observed ⊆ u.observed := by
        intro z hz
        rw [hueq]
        exact Or.inr hz
      obtain ⟨hutsub, hutvals⟩ := explore_retains choose n u hut
      have hgoodu : ∀ z ∈ observedIn F u,
          highGood p (lowSelectionView u) z ↔ good z := by
        intro z hz
        have hc := highGood_congr (F := F) (p := p)
          (s := lowSelectionView u) (t := lowSelectionView t)
          (fun x hx => (hutvals x hx).1.symm) z hz
        exact hc.trans (hgood z (observedIn_mono hutsub hz))
      have hgoods : ∀ z ∈ observedIn F s,
          highGood p (lowSelectionView s) z ↔ good z := by
        intro z hz
        have hc := highGood_congr (F := F) (p := p)
          (s := lowSelectionView s) (t := lowSelectionView u)
          (fun x hx => (hvals x hx).1.symm) z hz
        exact hc.trans (hgoodu z (observedIn_mono hst hz))
      intro w hw hnot
      by_cases hwu : w ∈ observedIn F u
      · have heq := observedIn_advance s v hvF hv' hu
        rw [heq, Finset.mem_insert] at hwu
        rcases hwu with he | ho
        · subst w
          have hsel := largestPossible_some hF ha hE
          refine ⟨(hsel.1.2.2.2 v.1 hvbd).2.1, ?_⟩
          intro G hG
          have hG' : Admissible F root
              (Compatible P (highGood p (lowSelectionView s))
                (observedIn F s)) G := by
            refine ⟨hG.1, hG.2.1, hG.2.2.1, ?_⟩
            intro z hz
            have h := hG.2.2.2 z hz
            exact ⟨h.1, h.2.1, fun hs => (hgoods z hs).mpr h.2.2⟩
          exact query_preserves_interior (hsel.2 G hG') hvbd
        · exact (hnot ho).elim
      · exact ih (s := u) (t := t) hut hgood w hw hwu

/-- Query protection specialized to an actual low signed posterior. -/
theorem secondOutsideInSearch_protects_low_posterior {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M)
    {t : OrderedObservationState D M}
    (ht : t ∈ (secondOutsideInSearch hFD hF a root ha P p n s).support)
    {x : AmbientSigned (D := D) (M := M)} (hx : x ∈ t.lowLaw.support) :
    ∀ w ∈ observedIn F t, w ∉ observedIn F s → P w ∧
      ∀ G, Admissible F root (fun v => P v ∧ completionGood p x v) G →
        w ∉ G ∨ w ∈ bd G := by
  apply secondOutsideInSearch_protects_actual_domain hFD hF a root ha P p n s ht
  intro v hv
  obtain ⟨_, hd, hvs⟩ := Finset.mem_filter.mp hv
  simp only [highGood, lowSelectionView, completionGood, dif_pos hd,
    lowLaw_observation t hx _ hvs]

/-- The stopped second stage has the exact two-way source outcome for every
low posterior. In particular, `none` proves nonexistence for that low field;
it is not a default candidate or an assumed failure probability. -/
theorem secondSearch_stopped_outcome {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (s : OrderedObservationState D M)
    (hs : secondNextSite hFD hF a root ha P p s = none)
    {x : AmbientSigned (D := D) (M := M)} (hx : x ∈ s.lowLaw.support) :
    match secondPossible hFD hF a root ha P p s with
    | none => ¬ ∃ E, Admissible F root
        (fun v => P v ∧ completionGood p x v) E
    | some E => bd E ⊆ observedIn F s ∧
        Admissible F root (fun v => P v ∧ completionGood p x v) E ∧
        ∀ G, Admissible F root (fun v => P v ∧ completionGood p x v) G →
          G ⊆ E := by
  have hgood : ∀ v ∈ observedIn F s,
      highGood p (lowSelectionView s) v ↔ completionGood p x v := by
    intro v hv
    obtain ⟨_, hd, hvs⟩ := Finset.mem_filter.mp hv
    simp only [highGood, lowSelectionView, completionGood, dif_pos hd,
      lowLaw_observation s hx _ hvs]
  exact terminal_correct hFD hF a root ha P p (lowSelectionView s)
    (completionGood p x) hs hgood

/-- The stopped second-stage option is exactly the canonical largest actual
low-posterior domain. This is the selector identity consumed by the maximal-
selection fibre and its normalized exterior splice. -/
theorem secondSearch_stopped_option_eq_largestActual {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (s : OrderedObservationState D M)
    (hs : secondNextSite hFD hF a root ha P p s = none)
    {x : AmbientSigned (D := D) (M := M)} (hx : x ∈ s.lowLaw.support) :
    secondPossible hFD hF a root ha P p s =
      largestActual hF ha root P (completionGood p x) := by
  have ho := secondSearch_stopped_outcome hFD hF a root ha P p s hs hx
  cases hsel : secondPossible hFD hF a root ha P p s with
  | none =>
    rw [hsel] at ho
    symm
    apply (largestPossible_none_iff hF ha root P (completionGood p x) F).mpr
    rintro ⟨E, hE⟩
    apply ho
    exact ⟨E, actual_of_boundary_observed hE ((bd_subset E).trans hE.1)⟩
  | some E =>
    rw [hsel] at ho
    obtain ⟨hbd, hE, hmax⟩ := ho
    symm
    cases hlargest : largestActual hF ha root P (completionGood p x) with
    | none =>
      exfalso
      exact (largestPossible_none_iff hF ha root P (completionGood p x) F).mp
        hlargest ⟨E, actual_compatible F hE⟩
    | some G =>
      obtain ⟨hG, hGmax⟩ := largestActual_some hF ha hlargest
      have hGE : G ⊆ E := hmax G hG
      have hEG : E ⊆ G := hGmax E hE
      have hEq : G = E := Finset.Subset.antisymm hGE hEG
      simp only [hEq]

/-- A supported low posterior after a fuel-complete second search has the
same explicit successful/no-candidate alternative. -/
theorem secondOutsideInSearch_supported_outcome {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M)
    (hn : (F \ observedIn F s).card < n)
    {t : OrderedObservationState D M}
    (ht : t ∈ (secondOutsideInSearch hFD hF a root ha P p n s).support)
    {x : AmbientSigned (D := D) (M := M)} (hx : x ∈ t.lowLaw.support) :
    match secondPossible hFD hF a root ha P p t with
    | none => ¬ ∃ E, Admissible F root
        (fun v => P v ∧ completionGood p x v) E
    | some E => bd E ⊆ observedIn F t ∧
        Admissible F root (fun v => P v ∧ completionGood p x v) E ∧
        ∀ G, Admissible F root (fun v => P v ∧ completionGood p x v) G →
          G ⊆ E := by
  exact secondSearch_stopped_outcome hFD hF a root ha P p t
    (secondOutsideInSearch_terminal hFD hF a root ha P p n s hn ht) hx

/-- Start the second search with two copies of the low observations. The
original high observations are kept in the input state. -/
def lowOnlySecondSearch {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (n : ℕ)
    (s : OrderedObservationState D M) : PMF (OrderedObservationState D M) :=
  secondOutsideInSearch hFD hF a root ha P p n (lowSelectionView s)

/-- Averaging over the low search recovers the input low signed law. -/
theorem lowOnlySecondSearch_bind_low {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M) :
    (lowOnlySecondSearch hFD hF a root ha P p n s).bind
        OrderedObservationState.lowLaw = s.lowLaw :=
  (secondOutsideInSearch_marginals hFD hF a root ha P p n (lowSelectionView s)).1

/-- Cap-cardinality fuel suffices for the low-only search. -/
theorem lowOnlySecondSearch_terminal {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M)
    (hn : (F \ observedIn F s).card < n)
    {t : OrderedObservationState D M}
    (ht : t ∈ (lowOnlySecondSearch hFD hF a root ha P p n s).support) :
    secondNextSite hFD hF a root ha P p t = none :=
  secondOutsideInSearch_terminal hFD hF a root ha P p n (lowSelectionView s) hn ht

/-- Retain the new low history and draw the original high signed field
independently of that history and of the low signed field. -/
def lowOnlySecondHistory {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (n : ℕ)
    (s : OrderedObservationState D M) :
    PMF (OrderedObservationState D M ×
      AmbientSigned (D := D) (M := M) × AmbientSigned (D := D) (M := M)) :=
  (lowOnlySecondSearch hFD hF a root ha P p n s).bind fun t =>
    t.lowLaw.bind fun x =>
      s.highLaw.map fun y => (t, x, y)

/-- The signed records of the new low history and of the original high
field have a product law for each fixed input state. -/
theorem lowOnlySecondHistory_map_records {F : Finset V} {α β : Type*}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M)
    (lowRecord : OrderedObservationState D M → AmbientSigned (D := D) (M := M) → α)
    (highRecord : AmbientSigned (D := D) (M := M) → β) :
    (lowOnlySecondHistory hFD hF a root ha P p n s).map
        (fun z => (lowRecord z.1 z.2.1, highRecord z.2.2)) =
      ((lowOnlySecondSearch hFD hF a root ha P p n s).bind
        fun t => t.lowLaw.map (lowRecord t)).bind
          fun x => (s.highLaw.map highRecord).map fun y => (x, y) := by
  simp only [lowOnlySecondHistory, PMF.map_bind, PMF.map_comp, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]

/-- Forgetting the new low history recovers the entire signed pair law at
the input state. -/
theorem lowOnlySecondHistory_map_pair {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M) :
    (lowOnlySecondHistory hFD hF a root ha P p n s).map Prod.snd = posteriorPair s := by
  have h := lowOnlySecondHistory_map_records hFD hF a root ha P p n s (fun _ => id) id
  change (lowOnlySecondHistory hFD hF a root ha P p n s).map Prod.snd =
    ((lowOnlySecondSearch hFD hF a root ha P p n s).bind fun t => t.lowLaw.map id).bind
      (fun x => (s.highLaw.map id).map fun y => (x, y)) at h
  simpa only [PMF.map_id, lowOnlySecondSearch_bind_low, posteriorPair] using h

theorem lowOnlySecondHistory_support {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop)
    (n : ℕ) (s : OrderedObservationState D M)
    {t : OrderedObservationState D M}
    {x y : AmbientSigned (D := D) (M := M)} :
    (t, x, y) ∈ (lowOnlySecondHistory hFD hF a root ha P p n s).support ↔
      t ∈ (lowOnlySecondSearch hFD hF a root ha P p n s).support ∧
      x ∈ t.lowLaw.support ∧ y ∈ s.highLaw.support := by
  unfold lowOnlySecondHistory
  constructor
  · intro h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨x', hx', h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨y', hy', he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    have ht : u = t := congrArg Prod.fst he
    have hx : x' = x := congrArg (fun z => z.2.1) he
    have hy : y' = y := congrArg (fun z => z.2.2) he
    subst u
    subst x'
    subst y'
    exact ⟨hu, hx', hy'⟩
  · rintro ⟨ht, hx, hy⟩
    exact (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨t, ht, (PMF.mem_support_bind_iff _ _ _).mpr
        ⟨x, hx, (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩⟩⟩

end GenericSecondSearch

section FiniteExteriorAndFreshInterior

variable {D : Finset Lattice} {M : ℕ}
variable [SquareIce.RaySpinkaPlanarFKG.Admissible
  (boundedSignedData (D := (D : Set Lattice)) M)]

/-- Retention from the previous stage propagates through every observation of
the second stage. No premise is imposed on newly generated observations: cap
queries lie outside the strict interior of the selected low-field domain. -/
theorem secondOutsideInSearch_terminal_retained {F G : Finset Lattice}
    (hFD : ∀ v ∈ F, v ∈ (D : Set Lattice))
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (n : ℕ)
    (s : OrderedObservationState (D : Set Lattice) M)
    (hn : (F \ observedIn F s).card < n)
    {t : OrderedObservationState (D : Set Lattice) M}
    (ht : t ∈ (secondOutsideInSearch hFD hF a root ha P p n s).support)
    {x : AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (hx : x ∈ t.lowLaw.support)
    (hG : secondPossible hFD hF a root ha P p t = some G)
    (hinit : ∀ v : ↥(D : Set Lattice), v ∈ s.observed →
      Retained (D := D) (E := G) ⟨v.1, v.2⟩) :
    ∀ v : ↥(D : Set Lattice), v ∈ t.observed →
      Retained (D := D) (E := G) ⟨v.1, v.2⟩ := by
  have ho := secondOutsideInSearch_supported_outcome hFD hF a root ha P p
    n s hn ht hx
  rw [hG] at ho
  obtain ⟨_, hGa, _⟩ := ho
  intro v hv
  by_cases hold : v ∈ s.observed
  · exact hinit v hold
  · have hcap : v.1 ∈ F := by
      rcases secondOutsideInSearch_observed_mem_or_mem_cap hFD hF a root ha P p
        n s ht v hv with hs | hcap
      · exact (hold hs).elim
      · exact hcap
    have hvnew : v.1 ∈ observedIn F t :=
      (mem_observedIn v.2).mpr ⟨hcap, hv⟩
    have hnot : v.1 ∉ observedIn F s := by
      intro hm
      exact hold ((mem_observedIn v.2).mp hm).2
    have hprotect := secondOutsideInSearch_protects_low_posterior hFD hF a root ha P p
      n s ht hx v.1 hvnew hnot
    exact retained_of_not_strictInterior (E := G) (hprotect.2 G hGa)

/-- If the input observations are retained on the cap's signed exterior,
all low-only observations are retained on the selected domain's exterior. -/
theorem lowOnlySecondSearch_terminal_retained {F G : Finset Lattice}
    (hFD : ∀ v ∈ F, v ∈ (D : Set Lattice))
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (n : ℕ)
    (s : OrderedObservationState (D : Set Lattice) M)
    (hn : (F \ observedIn F s).card < n)
    {t : OrderedObservationState (D : Set Lattice) M}
    {x y : AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (h : (t, x, y) ∈ (lowOnlySecondHistory hFD hF a root ha P p n s).support)
    (hG : secondPossible hFD hF a root ha P p t = some G)
    (hinit : ∀ v : ↥(D : Set Lattice), v ∈ s.observed →
      Retained (D := D) (E := F) ⟨v.1, v.2⟩) :
    ∀ v : ↥(D : Set Lattice), v ∈ t.observed →
      Retained (D := D) (E := G) ⟨v.1, v.2⟩ := by
  obtain ⟨ht, hx, _⟩ := (lowOnlySecondHistory_support hFD hF a root ha P p n s).mp h
  have hs := secondOutsideInSearch_supported_outcome hFD hF a root ha P p n
    (lowSelectionView s) hn ht hx
  rw [hG] at hs
  have hGF : G ⊆ F := hs.2.1.1
  refine secondOutsideInSearch_terminal_retained hFD hF a root ha P p n
    (lowSelectionView s) hn ht hx hG ?_
  intro v hv
  by_cases hg : v.1 ∈ G
  · rcases hinit v hv with hf | ⟨hf, hb⟩
    · exact (hf (hGF hg)).elim
    · exact Or.inr ⟨hg, boundary_restrict hGF ⟨v.1, hf⟩ hb hg⟩
  · exact Or.inl hg

/-- On a successful stopped branch the selected domain supports the same
fresh normalized interior used by `selectionPosterior_eq_splice`. The separate
`FiniteHeight.Height01` sample does not alter the old observations. No joint
independence of the two original signed fields is asserted. -/
theorem secondSearch_stopped_selectionPosterior_eq_splice
    {F : Finset Lattice}
    (hM : ∀ h : FiniteHeight.Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hFD : ∀ v ∈ F, v ∈ (D : Set Lattice))
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop)
    {S : Set D} {b : D → ℤ}
    (s : OrderedObservationState (D : Set Lattice) M)
    (hs : secondNextSite hFD hF a root ha P p s = none)
    {x : AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (hx : x ∈ s.lowLaw.support)
    (h : ObservedHeight S b) (hxh : x = toAmbient hM h.1)
    {G : Finset Lattice}
    (hG : secondPossible hFD hF a root ha P p s = some G)
    [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    (hED : G ⊆ D) (he : EvenBoundary G)
    [Fintype (FiniteHeight.Height01 G)] [Nonempty (FiniteHeight.Height01 G)]
    (H : ℤ) (hH : LevelOnBoundary hED h.1 H)
    (hS : ∀ v ∈ S, Retained (E := G) v) :
    (uniformPosterior (reveal hF ha root P p S b)
        (reveal hF ha root P p S b h)).map Subtype.val =
      (PMF.uniformOfFintype (FiniteHeight.Height01 G)).map
        (fun k => (splice hED he h.1 H hH k).1) := by
  subst x
  have hlarge := secondSearch_stopped_option_eq_largestActual hFD hF a root ha P p
    s hs hx
  rw [hG] at hlarge
  have hgood : completionGood p (toAmbient hM h.1) = heightGood p h.1 := by
    funext v
    by_cases hv : v ∈ D
    · have hv' : v ∈ (D : Set Lattice) := hv
      simp [completionGood, toAmbient, heightGood, hv, hv', planarOfHeight01]
    · simp [completionGood, heightGood, hv]
  have hselected : largestActual hF ha root P (heightGood p h.1) = some G := by
    rw [← hgood]
    exact hlarge.symm
  exact selectionPosterior_eq_splice hF ha P p S b h hED he H hH hselected hS

end FiniteExteriorAndFreshInterior

end

end SquareIce.RaySpinka.RetainedHistorySecondOutsideIn
