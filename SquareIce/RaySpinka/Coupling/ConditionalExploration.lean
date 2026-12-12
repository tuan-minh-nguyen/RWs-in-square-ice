import SquareIce.RaySpinka.Coupling.ExplorationHistory
import SquareIce.RaySpinka.Exploration.HistoryProbability
import SquareIce.RaySpinka.CitedLocalMixing

set_option autoImplicit false
set_option warningAsError true

/-!
# The two conditional estimates on one exploration

We transfer estimates on the paths of the repeated exploration in
Ray–Spinka, §4.2, to the finite sample space of the two colourings.
We condition on the retained domains and the success indicators.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory SquareIce InfiniteVolume

namespace SquareIce.RaySpinka.IteratedCoupling

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight NestedHistory RetainedFiltration
open ProtectedIteration ProtectedIteration.SourceProcess

private theorem conditional_success {a : Lattice} {N C₀ : ℕ} {b : ℝ}
    (p : PMF (Fin N)) (f : Fin N → ℕ → Stage a) (i : ℕ) (hb : 0 ≤ b)
    (h : ∀ B : Set (ℕ → Stage a), (∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B → v ∈ B) →
      (∀ w ∈ B, ¬ (w i).met ∧ DyadicScaleGate 0 C₀ 1 (w i).domain) →
      ENNReal.ofReal b * (p.map f).toOuterMeasure B ≤
        (p.map f).toOuterMeasure (B ∩ {w | (w (i + 2)).met})) :
    let kept := fun j ω => (f ω j).domain
    let met := fun j ω => (f ω j).met
    ∀ᵐ ω ∂(p.toMeasure.restrict (protectedNonSuccessEvent 0 kept met C₀ 1 i)),
      b ≤ (condExpKernel p.toMeasure (history kept met i) ω).real
        {ω' | protectedTau met (i + 2) ω' ≤ i + 2} := by
  intro kept met
  let W := {w : ℕ → Stage a | ¬ (w i).met ∧ DyadicScaleGate 0 C₀ 1 (w i).domain}
  have hW : MeasurableSet[history kept met i] (f ⁻¹' W) :=
    (success_measurable kept met i).compl.inter
      (retained_measurable kept met i {D | DyadicScaleGate 0 C₀ 1 D})
  have hW' : ∀ w v, (∀ j ≤ i, w j = v j) → w ∈ W → v ∈ W := by
    intro w v he hw
    change ¬ (v i).met ∧ DyadicScaleGate 0 C₀ 1 (v i).domain
    rw [← he i le_rfl]
    exact hw
  have hs := le_conditional_path Stage.domain Stage.met f p i
    (A := {w | (w (i + 2)).met}) hb hW hW' (fun B hB hBW => h B hB fun _ hw => hBW hw)
  have hsub : protectedNonSuccessEvent 0 kept met C₀ 1 i ⊆ f ⁻¹' W := by
    intro ω hω
    obtain ⟨hn, hg⟩ := ProcessInputs.mem_protectedNonSuccessEvent_iff.mp hω
    exact ⟨hn i le_rfl, hg i le_rfl⟩
  filter_upwards [hs.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with ω hω
  refine hω.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro z hz
  exact firstWithin_le_of_witness (p := met) (j := i + 2) le_rfl hz

/-- We enumerate the same joint law for both estimates. At an even time
before success we test the success bound only when the current domain
contains a dyadic box of radius at least `C₀`. -/
theorem RepeatedLaw.conditional_exploration {t n C₀ : ℕ} {C c b : ℝ} {a : Lattice}
    [Fintype (Height01 (largeSourceDomain t n))] [Nonempty (Height01 (largeSourceDomain t n))]
    [Fintype (Height01 (smallSourceDomain t))] [Nonempty (Height01 (smallSourceDomain t))]
    {hE : FiniteSimplyConnected (smallSourceDomain t)} {ha : a ∉ smallSourceDomain t}
    (q : RepeatedLaw (largeSourceDomain t n) (smallSourceDomain t) hE ha 0)
    (hED : smallSourceDomain t ⊆ largeSourceDomain t n) (hC : 0 ≤ C) (hb : 0 ≤ b) :
    let w := fun z : Height01 (largeSourceDomain t n) × Height01 (smallSourceDomain t) =>
      stage 0 hE ha z.1 z.2
    (∀ i u : ℕ, ∀ B : Set (ℕ → Stage a), (∀ x y, (∀ j ≤ i, x j = y j) → x ∈ B → y ∈ B) →
      (q.law.map w).toOuterMeasure (B ∩ {v | 2 * u + 1 ≤
        sourceScale 0 (v i).domain - sourceScale 0 (v (i + 1)).domain}) ≤
      ENNReal.ofReal (C * Real.exp (-c * u)) * (q.law.map w).toOuterMeasure B) →
    (∀ i : ℕ, ∀ B : Set (ℕ → Stage a), (∀ x y, (∀ j ≤ i, x j = y j) → x ∈ B → y ∈ B) →
      (∀ v ∈ B, ¬ (v i).met ∧ DyadicScaleGate 0 C₀ 1 (v i).domain) →
      ENNReal.ofReal b * (q.law.map w).toOuterMeasure B ≤
        (q.law.map w).toOuterMeasure (B ∩ {v | (v (i + 2)).met})) →
    ∃ N, Nonempty (RaySpinkaExploration t n N C₀ C c b) := by
  intro w hloss hsucc
  obtain ⟨N, p, f, hp, hf⟩ := enumerate q.law
  have hmap : p.map (w ∘ f) = q.law.map w := by rw [← PMF.map_comp, hp]
  refine ⟨N, ⟨{
    toExplorationLaw := q.onFinite hED p f hp hf
    loss_bound := ?_
    success_bound := ?_
  }⟩⟩
  · intro i
    rw [ae_all_iff]
    intro u
    refine conditional_path_le Stage.domain Stage.met (w ∘ f) p i
      (A := {v | 2 * u + 1 ≤ sourceScale 0 (v i).domain - sourceScale 0 (v (i + 1)).domain})
      (mul_nonneg hC (Real.exp_pos (-c * u)).le) ?_
    rw [hmap]
    exact hloss i u
  · intro j
    rw [Nat.mul_succ]
    refine conditional_success (C₀ := C₀) p (w ∘ f) (2 * j) hb ?_
    rw [hmap]
    exact hsucc (2 * j)

end SquareIce.RaySpinka.IteratedCoupling
