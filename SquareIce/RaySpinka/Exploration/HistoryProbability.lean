import Mathlib.Probability.Kernel.Condexp
import SquareIce.RaySpinka.Exploration.RetainedFiltration
import SquareIce.RaySpinka.Limit.Covariance

set_option autoImplicit false
set_option warningAsError true

/-!
# Conditional probabilities given the retained domains

For the exploration in Ray–Spinka, §4.2, we pass from inequalities on
events determined by the finite history to almost sure conditional bounds.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory SquareIce.InfiniteVolume

namespace SquareIce.RaySpinka.RetainedFiltration
open Coupling

variable {N : ℕ} (retained : ℕ → Fin N → Option (Finset Lattice))
    (success : ℕ → Fin N → Prop) (p : PMF (Fin N)) (i : ℕ)

/-- We represent a history event by a set of paths determined by their
first `i + 1` values, including when the sampled paths do not exhaust
the path space. -/
theorem exists_path_event {α : Type} (d : α → Option (Finset Lattice)) (s : α → Prop)
    (f : Fin N → ℕ → α) (i : ℕ) (A : Set (Fin N))
    (h : ∀ ω ω', (∀ j ≤ i, d (f ω j) = d (f ω' j) ∧ (s (f ω j) ↔ s (f ω' j))) →
      ω ∈ A → ω' ∈ A) :
    ∃ B : Set (ℕ → α), (∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B → v ∈ B) ∧ f ⁻¹' B = A := by
  refine ⟨{w | ∃ ω ∈ A, ∀ j ≤ i, f ω j = w j}, ?_, ?_⟩
  · rintro w v he ⟨ω, hω, hw⟩
    exact ⟨ω, hω, fun j hj => (hw j hj).trans (he j hj)⟩
  · ext ω
    constructor
    · rintro ⟨ω', hω', he⟩
      exact h ω' ω (fun j hj => ⟨congrArg d (he j hj), iff_of_eq (congrArg s (he j hj))⟩) hω'
    · exact fun hω => ⟨ω, hω, fun _ _ => rfl⟩

private lemma history_event {B : Set (Fin N)} (hB : MeasurableSet[history retained success i] B)
    (ω ω' : Fin N) (he : ∀ j ≤ i, retained j ω = retained j ω' ∧ (success j ω ↔ success j ω')) :
    ω ∈ B ↔ ω' ∈ B := by
  change MeasurableSet[MeasurableSpace.generateFrom _] B at hB
  induction B, hB using MeasurableSpace.generateFrom_induction with
  | hC B hB _ =>
    obtain ⟨j, hj, (⟨A, rfl⟩ | rfl)⟩ := hB
    · simp only [Set.mem_preimage, (he j hj).1]
    · exact (he j hj).2
  | empty => rfl
  | compl _ _ ih => exact not_congr ih
  | iUnion _ _ ih => simp only [Set.mem_iUnion, ih]

private lemma integrable_conditional (A : Set (Fin N)) :
    Integrable (fun ω => (condExpKernel p.toMeasure (history retained success i) ω).real A)
      (p.toMeasure.trim ((history retained success).le i)) := by
  have hm := (history retained success).le i
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  exact Integrable.trim hm (integrable_toReal_condExpKernel hA)
    (measurable_condExpKernel hA).ennreal_toReal.stronglyMeasurable

private lemma integral_conditional (A : Set (Fin N)) {B : Set (Fin N)}
    (hB : MeasurableSet[history retained success i] B) :
    (∫ ω in B, (condExpKernel p.toMeasure (history retained success i) ω).real A
      ∂p.toMeasure.trim ((history retained success).le i)) =
      probability p (B ∩ A) := by
  have hm := (history retained success).le i
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hf : Integrable (A.indicator (fun _ => (1 : ℝ))) p.toMeasure :=
    (integrable_const 1).indicator hA
  rw [integral_congr_ae (ae_restrict_of_ae (condExpKernel_ae_eq_trim_condExp hm hA)),
    ← setIntegral_trim hm stronglyMeasurable_condExp hB, setIntegral_condExp hm hf hB,
    integral_indicator hA, setIntegral_const, measureReal_restrict_apply hA,
    smul_eq_mul, mul_one, Set.inter_comm, probability_eq_toOuterMeasure_toReal,
    Measure.real, p.toMeasure_apply_eq_toOuterMeasure_apply ((hm B hB).inter hA)]

private lemma integral_constant (c : ℝ) {B : Set (Fin N)}
    (hB : MeasurableSet[history retained success i] B) :
    (∫ _ω in B, c ∂p.toMeasure.trim ((history retained success).le i)) = c * probability p B := by
  have hm := (history retained success).le i
  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, trim_measurableSet_eq hm hB,
    p.toMeasure_apply_eq_toOuterMeasure_apply (hm B hB), probability_eq_toOuterMeasure_toReal]

/-- We bound the conditional probability by testing all events determined
by the retained domains and success indicators through time `i`. -/
theorem conditional_le {A : Set (Fin N)} {c : ℝ}
    (h : ∀ B : Set (Fin N), (∀ ω ω', (∀ j ≤ i,
      retained j ω = retained j ω' ∧ (success j ω ↔ success j ω')) → ω ∈ B → ω' ∈ B) →
      probability p (B ∩ A) ≤ c * probability p B) :
    ∀ᵐ ω ∂(p.toMeasure.trim ((history retained success).le i)),
      (condExpKernel p.toMeasure (history retained success i) ω).real A ≤ c := by
  refine ae_le_of_forall_setIntegral_le (integrable_conditional retained success p i A)
    (integrable_const c) ?_
  intro B hB _
  rw [integral_conditional retained success p i A hB, integral_constant retained success p i c hB]
  exact h B fun ω ω' he => (history_event retained success i hB ω ω' he).mp

/-- For a lower bound on a history event `W` we need only test history
events contained in `W`. -/
theorem le_conditional {A W : Set (Fin N)} {c : ℝ}
    (hW : MeasurableSet[history retained success i] W)
    (h : ∀ B : Set (Fin N), (∀ ω ω', (∀ j ≤ i,
      retained j ω = retained j ω' ∧ (success j ω ↔ success j ω')) → ω ∈ B → ω' ∈ B) →
      B ⊆ W → c * probability p B ≤ probability p (B ∩ A)) :
    ∀ᵐ ω ∂(p.toMeasure.restrict W),
      c ≤ (condExpKernel p.toMeasure (history retained success i) ω).real A := by
  have hm := (history retained success).le i
  apply ae_of_ae_trim hm
  rw [← restrict_trim hm p.toMeasure hW]
  refine ae_le_of_forall_setIntegral_le (integrable_const c)
    (integrable_conditional retained success p i A).restrict ?_
  intro B hB _
  rw [Measure.restrict_restrict hB, integral_constant retained success p i c (hB.inter hW),
    integral_conditional retained success p i A (hB.inter hW)]
  exact h (B ∩ W) (fun ω ω' he =>
    (history_event retained success i (hB.inter hW) ω ω' he).mp) Set.inter_subset_right

/-- We average the event inequality over any family of conditional
laws. No finiteness assumption on the path space is required. -/
theorem bind_le {X Y : Type} (p : PMF X) (q : X → PMF Y) {A B : Set Y} {c d : ℝ≥0∞}
    (h : ∀ x ∈ p.support, c * (q x).toOuterMeasure A ≤ d * (q x).toOuterMeasure B) :
    c * (p.bind q).toOuterMeasure A ≤ d * (p.bind q).toOuterMeasure B := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ p.support
  · rw [mul_left_comm c, mul_left_comm d]
    exact mul_le_mul_right (h x hx) _
  · rw [(p.apply_eq_zero_iff x).mpr hx, zero_mul, zero_mul, mul_zero, mul_zero]

private lemma finite_mass (A : Set (Fin N)) : p.toOuterMeasure A ≠ ∞ := by
  rw [← p.toMeasure_apply_eq_toOuterMeasure_apply (show MeasurableSet A from
    MeasurableSet.of_discrete)]
  exact measure_ne_top _ _

/-- We transfer the upper estimate on paths to the conditional probability
on the finite sample space. -/
theorem conditional_path_le {α : Type} (d : α → Option (Finset Lattice)) (s : α → Prop)
    (f : Fin N → ℕ → α) (p : PMF (Fin N)) (i : ℕ) {A : Set (ℕ → α)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ B : Set (ℕ → α), (∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B → v ∈ B) →
      (p.map f).toOuterMeasure (B ∩ A) ≤ ENNReal.ofReal c * (p.map f).toOuterMeasure B) :
    ∀ᵐ ω ∂(p.toMeasure.trim ((history (fun j ω => d (f ω j)) (fun j ω => s (f ω j))).le i)),
      (condExpKernel p.toMeasure
        (history (fun j ω => d (f ω j)) (fun j ω => s (f ω j)) i) ω).real (f ⁻¹' A) ≤ c := by
  apply conditional_le
  intro B hB
  obtain ⟨T, hT, hpre⟩ := exists_path_event d s f i B hB
  have hle := h T hT
  rw [PMF.toOuterMeasure_map_apply, Set.preimage_inter, hpre,
    PMF.toOuterMeasure_map_apply, hpre] at hle
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_mass p B)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hr
  simpa only [probability_eq_toOuterMeasure_toReal] using hr

/-- We transfer a lower estimate on paths while restricting to a specified
event `W` determined by the first `i + 1` stages. -/
theorem le_conditional_path {α : Type} (d : α → Option (Finset Lattice)) (s : α → Prop)
    (f : Fin N → ℕ → α) (p : PMF (Fin N)) (i : ℕ) {A W : Set (ℕ → α)} {c : ℝ} (hc : 0 ≤ c)
    (hW : MeasurableSet[history (fun j ω => d (f ω j)) (fun j ω => s (f ω j)) i] (f ⁻¹' W))
    (hW' : ∀ w v, (∀ j ≤ i, w j = v j) → w ∈ W → v ∈ W)
    (h : ∀ B : Set (ℕ → α), (∀ w v, (∀ j ≤ i, w j = v j) → w ∈ B → v ∈ B) →
      B ⊆ W → ENNReal.ofReal c * (p.map f).toOuterMeasure B ≤ (p.map f).toOuterMeasure (B ∩ A)) :
    ∀ᵐ ω ∂(p.toMeasure.restrict (f ⁻¹' W)), c ≤
      (condExpKernel p.toMeasure
        (history (fun j ω => d (f ω j)) (fun j ω => s (f ω j)) i) ω).real (f ⁻¹' A) := by
  apply le_conditional _ _ p i hW
  intro B hB hBW
  obtain ⟨T, hT, hpre⟩ := exists_path_event d s f i B hB
  have hpre' : f ⁻¹' (T ∩ W) = B := by
    rw [Set.preimage_inter, hpre, Set.inter_eq_left.mpr hBW]
  have hle := h (T ∩ W) (fun w v he hw => ⟨hT w v he hw.1, hW' w v he hw.2⟩)
    Set.inter_subset_right
  rw [PMF.toOuterMeasure_map_apply, hpre', PMF.toOuterMeasure_map_apply,
    Set.preimage_inter, hpre'] at hle
  have hr := ENNReal.toReal_mono (finite_mass p _) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hr
  simpa only [probability_eq_toOuterMeasure_toReal] using hr

end SquareIce.RaySpinka.RetainedFiltration
