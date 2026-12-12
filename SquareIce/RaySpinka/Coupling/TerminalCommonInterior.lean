import SquareIce.RaySpinka.Coupling.MaximalDomainCommonInteriorClient
import SquareIce.RaySpinka.Exploration.ActualOrderedInitialState

set_option warningAsError true

/-!
# Common interior at a terminal observation

After the two searches have stopped, we can choose the common domain from
the observation. We keep both conditional laws and couple the colours on
the chosen domain. In the absence of such a domain we sample independently.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.TerminalCommonInterior

open FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open ExactAbsoluteObservation EvenDomainPadding ActualOrderedInitialState
open SignedExteriorSplice SearchExteriorPosterior MaximalDomainCommonInteriorClient
open MaximalEvenDomain (bd)

variable {D : Finset Lattice} {M : ℕ}
variable [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]

/-- We require all previous observations to lie outside the strict interior
of the common domain, and both signed heights to vanish on its boundary
for every possible completion of the observations. -/
def Good (s : OrderedObservationState (D : Set Lattice) M) (G : Finset Lattice) : Prop :=
  G ⊆ D ∧ EvenBoundary G ∧
  (∀ v ∈ s.observed, Retained (E := G) v) ∧
  ∀ x ∈ s.lowLaw.support, ∀ y ∈ s.highLaw.support,
    ∀ v : ↥(D : Set Lattice), v.1 ∈ bd G → x.1.1 v = 0 ∧ y.1.1 v = 0

/-- Conditional on one terminal observation, we sample two heights with
the original low and high laws. If the observation selects a domain,
the two colourings agree throughout that domain. -/
theorem exists_law [Fintype (Height01 D)]
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (s : OrderedObservationState (D : Set Lattice) M)
    (hb : ∀ v ∈ internalBoundary D,
      let w : (D : Set Lattice) := ⟨v.1, v.2⟩
      w ∈ s.observed ∧ s.low w = 0 ∧ s.high w = 0)
    (g : Option (Finset Lattice)) (hg : ∀ G, g = some G → Good s G) :
    ∃ q : PMF (Height01 D × Height01 D),
      q.map (fun z => toAmbient hM z.1) = s.lowLaw ∧
      q.map (fun z => toAmbient hM z.2) = s.highLaw ∧
      ∀ G, g = some G → ∀ z ∈ q.support, ∀ v : D, v.1 ∈ G →
        (z.1.1 v : ZMod 3) = (z.2.1 v : ZMod 3) := by
  classical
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
  cases g with
  | none =>
    refine ⟨μ.bind (fun x => ν.map (fun y => (x.1, y.1))), ?_, ?_, by simp⟩
    · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hl]
      apply congrArg (PMF.bind μ)
      funext x
      exact PMF.map_const ν (toAmbient hM x.1)
    · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const, hr]
  | some G =>
    obtain ⟨hGD, hG, hret, hz⟩ := hg G rfl
    have zero (x : ObservedHeight s.observed s.low)
        (y : ObservedHeight s.observed s.high) :
        LevelOnBoundary hGD x.1 0 ∧ LevelOnBoundary hGD y.1 0 := by
      have hx : toAmbient hM x.1 ∈ s.lowLaw.support := by
        rw [hl, PMF.mem_support_map_iff]
        exact ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩
      have hy : toAmbient hM y.1 ∈ s.highLaw.support := by
        rw [hr, PMF.mem_support_map_iff]
        exact ⟨y, PMF.mem_support_uniformOfFintype _, rfl⟩
      have hbG (v : G) (hv : v ∈ internalBoundary G) :=
        hz _ hx _ hy ⟨v.1, hGD v.2⟩ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      exact ⟨fun v hv => (hbG v hv).1, fun v hv => (hbG v hv).2⟩
    let e := exteriorFibreEquiv hGD hG l.1 0 (zero l r).1
    let _ : Fintype (Height01 G) := Fintype.ofEquiv _ e.symm
    let _ : Nonempty (Height01 G) := ⟨e.symm ⟨l.1, fun _ _ => rfl⟩⟩
    let m : ObservedHeight s.observed s.low → ℤ := fun _ => 0
    let n : ObservedHeight s.observed s.high → ℤ := fun _ => 0
    have hm : ∀ x, LevelOnBoundary hGD x.1 (6 * m x) := fun x => (zero x r).1
    have hn : ∀ y, LevelOnBoundary hGD y.1 (6 * n y) := fun y => (zero l y).2
    let q := observedCommonInterior hGD hGD hG m n hm hn
    obtain ⟨h₁, h₂⟩ := observedCommonInterior_marginals hGD hGD hG m n hm hn hret hret
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [hl]
      simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map (toAmbient hM)) h₁
    · rw [hr]
      simpa only [PMF.map_comp, Function.comp_def] using congrArg (PMF.map (toAmbient hM)) h₂
    · rintro _ heq z hz v hv
      cases Option.some.inj heq
      exact observedCommonInterior_colors hGD hGD hG m n hm hn hz ⟨v.1, hv⟩

end SquareIce.RaySpinka.TerminalCommonInterior
