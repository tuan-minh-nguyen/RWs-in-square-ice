import SquareIce.RaySpinka.Exploration.AdaptiveTerminalClient

set_option warningAsError true

/-! Retained adaptive histories together with their two exact signed posteriors.
The product below is only a way of exposing both individual posterior laws in
one finite sample. It is not asserted to extend the one-site ordered coupling
to a globally ordered pair. Only absolute values are observed; hidden signs
are sampled by the exact signed fibre laws and are not artificially frozen. -/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.AdaptiveChargedHistoryClient
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.AdaptiveTerminalClient
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

section GenericChargedHistory
variable {D : Set Lattice} [Fintype D] {M : ℕ}
variable [Admissible (boundedSignedData (D := D) M)]

/-- The two exact signed posteriors on a charged absolute-observation history. -/
def posteriorPair (s : OrderedObservationState D M) :
    PMF (AmbientSigned (D := D) (M := M) × AmbientSigned (D := D) (M := M)) :=
  s.lowLaw.bind fun x => s.highLaw.map fun y => (x, y)

@[simp] theorem posteriorPair_map_fst (s : OrderedObservationState D M) :
    (posteriorPair s).map Prod.fst = s.lowLaw := by
  simp only [posteriorPair, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (x : AmbientSigned (D := D) (M := M)) :
      s.highLaw.map (fun _ : AmbientSigned (D := D) (M := M) => x) = PMF.pure x := by
    convert PMF.map_const s.highLaw x
    rfl
  simp_rw [hconst]
  exact PMF.bind_pure _

@[simp] theorem posteriorPair_map_snd (s : OrderedObservationState D M) :
    (posteriorPair s).map Prod.snd = s.highLaw := by
  rw [posteriorPair, PMF.map_bind]
  have hmap (x : AmbientSigned (D := D) (M := M)) :
      (s.highLaw.map fun y => (x, y)).map Prod.snd = s.highLaw := by
    rw [PMF.map_comp]
    exact PMF.map_id s.highLaw
  simp_rw [hmap]
  exact PMF.bind_const _ _

/-- Pointwise normalization of the two posterior fibres. -/
theorem posteriorPair_apply (s : OrderedObservationState D M)
    (x y : AmbientSigned (D := D) (M := M)) :
    posteriorPair s (x, y) = s.lowLaw x * s.highLaw y := by
  rw [posteriorPair, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      have hne : (x, y) ≠ (x, y') := by
        intro heq
        exact hy' (congrArg Prod.snd heq).symm
      simp [hne]
  · intro x' hx'
    have hmap : (s.highLaw.map fun y' => (x', y')) (x, y) = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro y'
      have hne : (x, y) ≠ (x', y') := by
        intro heq
        exact hx' (congrArg Prod.fst heq).symm
      simp [hne]
    rw [hmap, mul_zero]

lemma posteriorPair_support (s : OrderedObservationState D M)
    {x y : AmbientSigned (D := D) (M := M)}
    (h : (x, y) ∈ (posteriorPair s).support) :
    x ∈ s.lowLaw.support ∧ y ∈ s.highLaw.support := by
  have hne := ((posteriorPair s).mem_support_iff (x, y)).mp h
  rw [posteriorPair_apply] at hne
  exact ⟨(s.lowLaw.mem_support_iff x).mpr (fun hz => hne (by simp [hz])),
    (s.highLaw.mem_support_iff y).mpr (fun hz => hne (by simp [hz]))⟩

/-- A finite history law together with a pair drawn from its two exact signed
posteriors. The history is retained in the sample, rather than reconstructed
from an auxiliary flag. -/
def chargedHistory (μ : PMF (OrderedObservationState D M)) :
    PMF (OrderedObservationState D M ×
      AmbientSigned (D := D) (M := M) × AmbientSigned (D := D) (M := M)) :=
  μ.bind fun s => (posteriorPair s).map fun p => (s, p)

@[simp] theorem chargedHistory_map_history (μ : PMF (OrderedObservationState D M)) :
    (chargedHistory μ).map Prod.fst = μ := by
  simp only [chargedHistory, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (s : OrderedObservationState D M) :
      (posteriorPair s).map (fun _ => s) = PMF.pure s := by
    exact PMF.map_const (posteriorPair s) s
  simp_rw [hconst]
  exact PMF.bind_pure μ

@[simp] theorem chargedHistory_map_low (μ : PMF (OrderedObservationState D M)) :
    (chargedHistory μ).map (fun z => z.2.1) = μ.bind OrderedObservationState.lowLaw := by
  simp only [chargedHistory, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (μ.bind fun s => (posteriorPair s).map Prod.fst) = _
  simp_rw [posteriorPair_map_fst]

@[simp] theorem chargedHistory_map_high (μ : PMF (OrderedObservationState D M)) :
    (chargedHistory μ).map (fun z => z.2.2) = μ.bind OrderedObservationState.highLaw := by
  simp only [chargedHistory, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (μ.bind fun s => (posteriorPair s).map Prod.snd) = _
  simp_rw [posteriorPair_map_snd]

/-- Exact point mass at a retained history and a signed posterior pair. -/
theorem chargedHistory_apply_pair (μ : PMF (OrderedObservationState D M))
    (s : OrderedObservationState D M)
    (p : AmbientSigned (D := D) (M := M) × AmbientSigned (D := D) (M := M)) :
    chargedHistory μ (s, p) = μ s * posteriorPair s p := by
  rw [chargedHistory, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single p]
    · simp
    · intro p' hp'
      have hne : (s, p) ≠ (s, p') := by
        intro heq
        exact hp' (congrArg Prod.snd heq).symm
      simp [hne]
  · intro s' hs'
    have hmap : ((posteriorPair s').map fun p' => (s', p')) (s, p) = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro p'
      have hne : (s, p) ≠ (s', p') := by
        intro heq
        exact hs' (congrArg Prod.fst heq).symm
      simp [hne]
    rw [hmap, mul_zero]

theorem chargedHistory_apply (μ : PMF (OrderedObservationState D M))
    (s : OrderedObservationState D M)
    (x y : AmbientSigned (D := D) (M := M)) :
    chargedHistory μ (s, x, y) = μ s * s.lowLaw x * s.highLaw y := by
  simpa only [posteriorPair_apply, mul_assoc] using chargedHistory_apply_pair μ s (x, y)

lemma chargedHistory_support (μ : PMF (OrderedObservationState D M))
    {s : OrderedObservationState D M}
    {x y : AmbientSigned (D := D) (M := M)}
    (h : (s, x, y) ∈ (chargedHistory μ).support) :
    s ∈ μ.support ∧ x ∈ s.lowLaw.support ∧ y ∈ s.highLaw.support := by
  have hne := ((chargedHistory μ).mem_support_iff (s, x, y)).mp h
  rw [chargedHistory_apply] at hne
  exact ⟨(μ.mem_support_iff s).mpr (fun hz => hne (by simp [hz])),
    (s.lowLaw.mem_support_iff x).mpr (fun hz => hne (by simp [hz])),
    (s.highLaw.mem_support_iff y).mpr (fun hz => hne (by simp [hz]))⟩

/-- Both signed outputs satisfy every absolute observation retained by their
charged history. -/
theorem chargedHistory_observation (μ : PMF (OrderedObservationState D M))
    {s : OrderedObservationState D M}
    {x y : AmbientSigned (D := D) (M := M)}
    (h : (s, x, y) ∈ (chargedHistory μ).support) :
    (∀ v ∈ s.observed, |x.1.1 v| = s.low v) ∧
      (∀ v ∈ s.observed, |y.1.1 v| = s.high v) := by
  obtain ⟨_, hx, hy⟩ := chargedHistory_support μ h
  exact ⟨lowLaw_observation s hx, highLaw_observation s hy⟩

/-- Retain both signed posteriors after an arbitrary finite adaptive run. -/
def exploreChargedHistory (choose : OrderedObservationState D M → Option D)
    (n : ℕ) (s : OrderedObservationState D M) :
    PMF (OrderedObservationState D M ×
      AmbientSigned (D := D) (M := M) × AmbientSigned (D := D) (M := M)) :=
  chargedHistory (explore choose n s)

/-- The two signed marginals remain the original conditional laws after every
finite number of adaptive observations. -/
theorem exploreChargedHistory_marginals
    (choose : OrderedObservationState D M → Option D)
    (n : ℕ) (s : OrderedObservationState D M) :
    (exploreChargedHistory choose n s).map (fun z => z.2.1) = s.lowLaw ∧
      (exploreChargedHistory choose n s).map (fun z => z.2.2) = s.highLaw := by
  constructor
  · rw [exploreChargedHistory, chargedHistory_map_low, explore_bind_low]
  · rw [exploreChargedHistory, chargedHistory_map_high, explore_bind_high]

/-- Every original absolute observation is unchanged in both signed outputs
after an arbitrary finite run. No claim is made about signs which were never
observed. -/
theorem exploreChargedHistory_initial_observation
    (choose : OrderedObservationState D M → Option D)
    (n : ℕ) (s t : OrderedObservationState D M)
    {x y : AmbientSigned (D := D) (M := M)}
    (h : (t, x, y) ∈ (exploreChargedHistory choose n s).support)
    (v : D) (hv : v ∈ s.observed) :
    |x.1.1 v| = s.low v ∧ |y.1.1 v| = s.high v := by
  obtain ⟨ht, hx, hy⟩ := chargedHistory_support (explore choose n s) h
  obtain ⟨hsub, hvals⟩ := explore_retains choose n s ht
  exact ⟨(lowLaw_observation t hx v (hsub hv)).trans (hvals v hv).1,
    (highLaw_observation t hy v (hsub hv)).trans (hvals v hv).2⟩

end GenericChargedHistory

section SuccessfulFirstSearch
variable {D E : Finset Lattice} {M : ℕ}
variable (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
variable [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]

/-- The actual first maximal-domain search with its two signed terminal
posteriors retained. -/
def firstSearchChargedHistory
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop) :
    PMF (OrderedObservationState (D : Set Lattice) M ×
      AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)) :=
  chargedHistory (firstSearch hM hED hD hE k F hFD hF a root ha P p)

/-- Forgetting the signed posteriors recovers precisely the actual first-search
history law. -/
@[simp] theorem firstSearchChargedHistory_map_history
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop) :
    (firstSearchChargedHistory hM hED hD hE k F hFD hF a root ha P p).map Prod.fst =
      firstSearch hM hED hD hE k F hFD hF a root ha P p := by
  exact chargedHistory_map_history _

/-- The individual signed terminal marginals are exactly the original padded
smaller law and larger finite-volume law. -/
theorem firstSearchChargedHistory_marginals
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop) :
    (firstSearchChargedHistory hM hED hD hE k F hFD hF a root ha P p).map
        (fun z => z.2.1) =
      (PMF.uniformOfFintype (PaddedHeight D E)).map (fun h => toAmbient hM h.1) ∧
    (firstSearchChargedHistory hM hED hD hE k F hFD hF a root ha P p).map
        (fun z => z.2.2) =
      (PMF.uniformOfFintype (Height01 D)).map (toAmbient hM) := by
  constructor
  · rw [firstSearchChargedHistory, chargedHistory_map_low]
    exact (firstSearch_marginals hM hED hD hE k F hFD hF a root ha P p).1
  · rw [firstSearchChargedHistory, chargedHistory_map_high]
    exact (firstSearch_marginals hM hED hD hE k F hFD hF a root ha P p).2

/-- Exact normalization on every first-search history and signed output pair. -/
theorem firstSearchChargedHistory_apply
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop)
    (t : OrderedObservationState (D : Set Lattice) M)
    (x y : AmbientSigned (D := (D : Set Lattice)) (M := M)) :
    firstSearchChargedHistory hM hED hD hE k F hFD hF a root ha P p (t, x, y) =
      firstSearch hM hED hD hE k F hFD hF a root ha P p t * t.lowLaw x * t.highLaw y := by
  exact chargedHistory_apply _ t x y

/-- A supported successful exact-zero terminal outcome is correct for both
signed posteriors: the selected domain is largest for the high posterior and
is still a genuine admissible domain for the low posterior. -/
theorem firstSearchChargedHistory_success_certificate
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop)
    {t : OrderedObservationState (D : Set Lattice) M}
    {x y : AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (h : (t, x, y) ∈ (firstSearchChargedHistory hM hED hD hE k F hFD hF a root ha P
      (fun z => z = 0)).support)
    {G : Finset Lattice}
    (hG : possible F hF a root ha P (fun z => z = 0) t = some G) :
    nextSite F (fun _ hv => hFD hv) hF a root ha P (fun z => z = 0) t = none ∧
    bd G ⊆ observedIn F t ∧
    Admissible F root (fun v => P v ∧ completionGood (fun z => z = 0) y v) G ∧
    (∀ H, Admissible F root (fun v => P v ∧ completionGood (fun z => z = 0) y v) H →
      H ⊆ G) ∧
    Admissible F root (fun v => P v ∧ completionGood (fun z => z = 0) x v) G := by
  change (t, x, y) ∈ (chargedHistory (firstSearch hM hED hD hE k F hFD hF a root ha P
    (fun z => z = 0))).support at h
  obtain ⟨ht, hx, hy⟩ := chargedHistory_support _ h
  have hstop := firstSearch_stopped hM hED hD hE k F hFD hF a root ha P
    (fun z => z = 0) ht
  have hcorrect := terminal_correct (fun _ hv => hFD hv) hF a root ha P
    (fun z => z = 0) t (completionGood (fun z => z = 0) y) hstop
    (highGood_of_completion (fun z => z = 0) t hy)
  rw [hG] at hcorrect
  obtain ⟨hbd, hhigh, hlargest⟩ := hcorrect
  refine ⟨hstop, hbd, hhigh, hlargest, ?_⟩
  refine ⟨hhigh.1, hhigh.2.1, hhigh.2.2.1, ?_⟩
  intro v hv
  have hvD : v ∈ D := hFD (hhigh.1 (bd_subset G hv))
  have hzero := firstSearch_common_zero_boundary hM hED hD hE k F hFD hF a root ha P
    ht hG hx hy (⟨v, hvD⟩ : ↥(D : Set Lattice)) hv
  have hb := hhigh.2.2.2 v hv
  refine ⟨hb.1, hb.2.1, ?_⟩
  have hvD' : v ∈ (D : Set Lattice) := hvD
  simp only [completionGood, dif_pos hvD']
  simp [hzero.1]

end SuccessfulFirstSearch
end
end SquareIce.RaySpinka.AdaptiveChargedHistoryClient
