import SquareIce.RaySpinka.Coupling.NestedRestart
import SquareIce.RaySpinka.Coupling.OrderedInteriorCoupling
import SquareIce.RaySpinka.Exploration.SixBoundarySearch

set_option warningAsError true

/-!
# Iteration of the ordered coupling

We follow Ray–Spinka, §4.2, Steps 1–3, at a fixed vertex. We first work on
the larger domain with the smaller height extended by random exterior signs.
At each restart the number of vertices in the smaller domain decreases.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.IteratedCoupling

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding ExactAbsoluteObservation ActualOrderedInitialState
open CommonDomainObservation OrderedMaximalSearch AdaptiveTerminalClient FirstSearchProtection
open MaximalDomainSelectionFibre SearchExteriorPosterior
open NestedSearch NestedRestart NestedPosterior OrderedInteriorCoupling SixBoundarySearch
open SquareIce.RaySpinkaPlanarFKG
open NestedHistory UnpadMarginal

variable {D E : Finset Lattice} {M : ℕ}
variable [Fintype (Height01 D)] [Nonempty (Height01 D)]

private theorem finish (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (k : Height01 E) (hF : FiniteSimplyConnected E) (a root : Lattice) (ha : a ∉ E)
    (ih : Smaller root a E)
    (s : OrderedObservationState (D : Set Lattice) M)
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun r => (6 : ℤ) ∣ r)).support) :
    ∃ q : PMF (Height01 D × Height01 D),
      q.map (fun z => toAmbient hM z.1) = s.lowLaw ∧
      q.map (fun z => toAmbient hM z.2) = s.highLaw ∧
      (∀ z ∈ q.support, Run root a hF ha z.1 z.2) ∧
      RestartLaw root a E (q.map (tail ∘ path root hF ha)) := by
  classical
  have hb := firstSearch_outer_boundary hM hED hD hE k E hED hF a root ha (fun _ => True) hs
  let _ := s.low_nonempty
  let _ := s.high_nonempty
  let l : ObservedHeight s.observed s.low :=
    (boundedObservedEquiv hM hD s.observed s.low
      (fun v hv => (hb v hv).1) (fun v hv => (hb v hv).2.1)).symm
      (Classical.choice s.low_nonempty)
  let r : ObservedHeight s.observed s.high :=
    (boundedObservedEquiv hM hD s.observed s.high
      (fun v hv => (hb v hv).1) (fun v hv => (hb v hv).2.2)).symm
      (Classical.choice s.high_nonempty)
  let _ : Nonempty (ObservedHeight s.observed s.low) := ⟨l⟩
  let _ : Nonempty (ObservedHeight s.observed s.high) := ⟨r⟩
  let μ := PMF.uniformOfFintype (ObservedHeight s.observed s.low)
  let ν := PMF.uniformOfFintype (ObservedHeight s.observed s.high)
  have hl : s.lowLaw = μ.map (fun x => toAmbient hM x.1) :=
    observedSignedLaw_eq_map hM hD s.observed s.low
      (fun v hv => (hb v hv).1) (fun v hv => (hb v hv).2.1)
  have hr : s.highLaw = ν.map (fun y => toAmbient hM y.1) :=
    observedSignedLaw_eq_map hM hD s.observed s.high
      (fun v hv => (hb v hv).1) (fun v hv => (hb v hv).2.2)
  have sel := high_selection hM hED hD hE k hF a root ha hs
  have law : Coupled root hF ha (μ.map Subtype.val) (ν.map Subtype.val) := by
    cases hsel : possible E hF a root ha (fun _ => True) (fun r => (6 : ℤ) ∣ r) s with
    | none =>
      apply independent
      intro _ _ _ hy
      obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact ⟨.noOuter ((sel y).trans hsel), path_noOuter ((sel y).trans hsel)⟩
    | some G =>
      obtain ⟨hGE, _, hret⟩ := firstSearch_protection hM hED hD hE k E hED hF a root ha
        (fun _ => True) (Finset.Subset.refl E) hs hsel
      have hG := (largestActual_some hF ha ((sel r).trans hsel)).1.2.2.1
      have haG : a ∉ G := fun hv => ha (hGE hv)
      have ord := boundary_order hM hED hD hE k hF a root ha hs hsel
      have joint := mix μ ν (residual root hG haG s.observed s.low)
        (residual root hF ha s.observed s.high)
        (fun x y => restart ih hED hF ha hG haG hGE s.observed s.low s.high
          hret ord x y ((sel y).trans hsel))
      unfold μ ν at joint
      rw [mixture, mixture] at joint
      exact joint
  obtain ⟨q, hq, hq', hrun, ht⟩ := law
  refine ⟨q, ?_, ?_, hrun, ht⟩
  · change q.map (toAmbient hM ∘ Prod.fst) = _
    rw [← PMF.map_comp, hq, PMF.map_comp]
    exact hl.symm
  · change q.map (toAmbient hM ∘ Prod.snd) = _
    rw [← PMF.map_comp, hq', PMF.map_comp]
    exact hr.symm

variable [Fintype (Height01 E)] [Nonempty (Height01 E)]

private theorem step (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteSimplyConnected E) (a root : Lattice) (ha : a ∉ E)
    (ih : Smaller root a E) :
    Coupled root hF ha (PMF.uniformOfFintype (Height01 E)) (PMF.uniformOfFintype (Height01 D)) := by
  classical
  obtain ⟨M, hM⟩ := exists_height_bound (D := D)
  let h : Height01 D := Classical.arbitrary _
  let := boundedSigned_admissible M (planarOfHeight01 h) (fun v => hM h ⟨v.1,v.2⟩)
  let := Fintype.ofEquiv _ (paddingEquiv hED hD hE)
  let k : Height01 E := Classical.arbitrary _
  let : Nonempty (PaddedHeight D E) := ⟨pad hED hD hE k (fun _ => false)⟩
  refine unpad hED hD hE (Run root a hF ha) (Run root a hF ha)
    (fun _ _ _ eq run => run.restrict hED eq)
    (fun q => RestartLaw root a E (q.map (tail ∘ path root hF ha)))
    (fun q => RestartLaw root a E (q.map (tail ∘ path root hF ha))) ?_
    (assemble hM hED hD hE k hF a root ha (fun r => (6 : ℤ) ∣ r)
      (Run root a hF ha) _ (fun q => RestartLaw.average _ q)
      (finish hM hED hD hE k hF a root ha ih))
  intro q hl ht
  rw [PMF.map_comp]
  refine Eq.mp (congrArg (RestartLaw root a E) ?_) ht
  apply map_eq
  intro z hz
  have hu : z.1 ∈ (q.map Prod.fst).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
  rw [hl] at hu
  have hshift : Shift z.1 (project hED hE z.1) := by
    refine ⟨0, fun v => ?_⟩
    rw [extendHeight, dif_pos (hED v.2), project_apply hED hE hu, mul_zero, add_zero]
  exact congrArg tail (path_shift hED hED (Finset.Subset.refl E) hED hshift (self_shift z.2))

/-- We couple both uniform heights through all the successive searches,
including unsuccessful searches. -/
theorem exists_coupling (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteSimplyConnected E) (a root : Lattice) (ha : a ∉ E) :
    Coupled root hF ha (PMF.uniformOfFintype (Height01 E)) (PMF.uniformOfFintype (Height01 D)) := by
  suffices ∀ n : ℕ, E.card ≤ n →
      Coupled root hF ha (PMF.uniformOfFintype (Height01 E)) (PMF.uniformOfFintype (Height01 D)) from this E.card le_rfl
  intro n
  induction n generalizing D E with
  | zero =>
    intro h
    apply step hED hD hE hF a root ha
    intro G H _ _ _ _ hGE lt
    have := lt_of_lt_of_le (Finset.card_lt_card lt) ((Finset.card_le_card hGE).trans h)
    exact (Nat.not_lt_zero _ this).elim
  | succ n ih =>
    intro h
    apply step hED hD hE hF a root ha
    intro G H _ _ _ _ hGE lt heG heH hH haH
    have hlt := lt_of_lt_of_le (Finset.card_lt_card lt) ((Finset.card_le_card hGE).trans h)
    exact ih lt.1 heG heH hH haH (Nat.le_of_lt_succ hlt)

end SquareIce.RaySpinka.IteratedCoupling
