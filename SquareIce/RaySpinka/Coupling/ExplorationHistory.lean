import SquareIce.RaySpinka.Coupling.FirstPair
import SquareIce.RaySpinka.Exploration.RetainedFiltration
import SquareIce.RaySpinka.Finite.ExplorationLaw

set_option warningAsError true

/-!
# The finite law and its history

We enumerate the support of the coupling. Every point of the finite
probability space then represents a pair of heights for which we have
verified the exploration. We condition on the retained domains and
success events up to the current time.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.IteratedCoupling
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel EvenDomainPadding
open ExactAbsoluteObservation Coupling TwoSearchCoupling

theorem enumerate {X : Type} [Fintype X] (q : PMF X) :
    ∃ (N : ℕ) (p : PMF (Fin N)) (f : Fin N → X), p.map f = q ∧
      ∀ i, f i ∈ q.support := by
  classical
  let e := Fintype.equivFin q.support
  let x₀ : q.support := ⟨_, q.support_nonempty.choose_spec⟩
  let code (x : X) := e (if h : x ∈ q.support then ⟨x, h⟩ else x₀)
  let f := fun i => (e.symm i).1
  refine ⟨_, q.map code, f, ?_, fun i => (e.symm i).2⟩
  rw [PMF.map_comp]
  refine Eq.trans ?_ (PMF.map_id q)
  apply bind_congr_support
  intro x hx
  have h : f (code x) = x := by simp only [code, dif_pos hx, f, e.symm_apply_apply]
  exact congrArg PMF.pure h

variable {D E : Finset Lattice} {a root : Lattice}
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]

/-- We keep both colourings and the whole exploration on the same
enumeration of the support. -/
noncomputable def RepeatedLaw.onFinite {hE : FiniteSimplyConnected E} {ha : a ∉ E}
    (q : RepeatedLaw D E hE ha root) (hED : E ⊆ D) {N : ℕ}
    (p : PMF (Fin N)) (f : Fin N → Height01 D × Height01 E)
    (hp : p.map f = q.law) (hf : ∀ i, f i ∈ q.law.support) : ExplorationLaw D E N := by
  let kept := fun i ω => NestedHistory.retained root hE ha (f ω).1 (f ω).2 i
  let success := fun i ω => NestedHistory.success root hE ha (f ω).1 (f ω).2 i
  refine {
    law := p
    large := fun ω => heightToColor D (f ω).1
    small := fun ω => heightToColor E (f ω).2
    large_marginal := ?_
    small_marginal := ?_
    exterior_independence := ?_
    history := RetainedFiltration.history kept success
    retained := kept
    success := success
    initial := fun ω => NestedHistory.initial root hE ha (f ω).1 (f ω).2
    nested := fun i ω => NestedHistory.nested root hE ha (f ω).1 (f ω).2 i
    retained_measurable := RetainedFiltration.retained_measurable kept success
    success_measurable := RetainedFiltration.success_measurable kept success
    common_interior := ?_
  }
  · change p.map ((fun z : Height01 D × Height01 E => heightToColor D z.1) ∘ f) = _
    rw [← PMF.map_comp, hp]
    exact q.large_colour
  · change p.map ((fun z : Height01 D × Height01 E => heightToColor E z.2) ∘ f) = _
    rw [← PMF.map_comp, hp]
    exact q.small_colour
  · intro g h
    let F := fun z : Height01 D × Height01 E =>
      g (fun v => extendColor D (heightToColor D z.1) v.1)
    let H := fun z : Height01 D × Height01 E => h (heightToColor E z.2)
    refine (expect_comp_of_map p q.law f hp (fun z => F z * H z)).trans ?_
    rw [q.exterior_independence g h]
    exact congrArg₂ (· * ·) (expect_comp_of_map p q.law f hp F).symm
      (expect_comp_of_map p q.law f hp H).symm
  · intro i ω I hs hI
    obtain ⟨G, hsel, hG, haG, m⟩ := NestedHistory.meets_of_success
      root hE ha (f ω).1 (f ω).2 i I hs hI
    exact q.agree hED (hf ω) hsel m

/-- The original colourings, history and common interior all refer to
one finite sample. -/
theorem RepeatedLaw.exploration {hE : FiniteSimplyConnected E} {ha : a ∉ E}
    (q : RepeatedLaw D E hE ha root) (hED : E ⊆ D) :
    ∃ (N : ℕ) (P : ExplorationLaw D E N),
      probability (independent D E) {z | firstZero root a (firstDomain hE ha root z.1, z.2)} ≤
        probability P.law {ω | P.success 2 ω} := by
  obtain ⟨N, p, f, hp, hf⟩ := enumerate q.law
  refine ⟨N, q.onFinite hED p f hp hf, ?_⟩
  let B := {z : Height01 D × Height01 E | NestedHistory.success root hE ha z.1 z.2 2}
  refine (q.success_lower hED).trans_eq ?_
  change probability q.law B = probability p (f ⁻¹' B)
  rw [probability_eq_toOuterMeasure_toReal, probability_eq_toOuterMeasure_toReal,
    ← PMF.toOuterMeasure_map_apply, hp]

end SquareIce.RaySpinka.IteratedCoupling
