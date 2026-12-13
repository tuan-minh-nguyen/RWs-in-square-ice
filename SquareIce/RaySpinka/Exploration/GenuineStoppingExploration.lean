import SquareIce.RaySpinka.Exploration.AdaptiveDomainMarkov

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Resampling on a saturated event

We choose an observation by a stopping rule. An event is saturated if,
for every colouring in the event, every extension of the observed
pattern also belongs to the event. We prove that resampling the free
colours preserves the uniform law on any nonempty saturated event.
-/

open scoped BigOperators ENNReal
open ProbabilityTheory
namespace SquareIce.RaySpinka

open FiniteColoringModel

/-- An event stable under every extension fibre selected from inside it. -/
def SaturatedAdaptiveEvent {V H K : Type*} [Fintype V] [Fintype K]
    {M : FiniteColoringModel V} (ι : H → K → V) (τ : Coloring M → H)
    (S : Coloring M → Prop) : Prop :=
  ∀ c, S c → ∀ d,
    restrict (ι (τ c)) c.1 = restrict (ι (τ c)) d.1 → S d

/-- Adaptive reveal-and-resample starting from the uniform law on a finite
saturated event, with the output kept as a full model colouring. -/
noncomputable def saturatedAdaptiveResamplingLaw {V H K : Type*}
    [Fintype V] [Fintype K] {M : FiniteColoringModel V}
    (ι : H → K → V) (τ : Coloring M → H) (S : Coloring M → Prop)
    [Fintype {c // S c}] [Nonempty {c // S c}] : PMF (Coloring M) :=
  (PMF.uniformOfFintype {c // S c}).bind fun c =>
    fiberResamplingLaw M (ι (τ c.1)) (observedPattern M (ι (τ c.1)) c.1)


/-- For each observed pattern, we count its extensions in the event
and in the full space of colourings. Under saturation the counts agree
whenever the pattern occurs in the event. -/
theorem saturatedAdaptiveResamplingLaw_eq_map {V H K : Type*}
    [Fintype V] [Fintype K] {M : FiniteColoringModel V}
    (ι : H → K → V) (τ : Coloring M → H) (S : Coloring M → Prop)
    [Fintype {c // S c}] [Nonempty {c // S c}]
    (hτ : AdaptiveObservationRule ι τ) (hS : SaturatedAdaptiveEvent ι τ S) :
    saturatedAdaptiveResamplingLaw ι τ S =
      (PMF.uniformOfFintype {c // S c}).map (fun c => c.1) := by
  classical
  apply PMF.ext
  intro d
  by_cases hd : S d
  · let dd : {c // S c} := ⟨d, hd⟩
    rw [saturatedAdaptiveResamplingLaw, PMF.bind_apply, tsum_fintype]
    simp_rw [adaptiveExplorationResamplingLaw_summand M ι τ hτ]
    simp_rw [PMF.uniformOfFintype_apply]
    let E := Fintype.card (Extension M (ι (τ d)) (restrict (ι (τ d)) d.1))
    let U := {c : {c // S c} //
      restrict (ι (τ d)) c.1.1 = restrict (ι (τ d)) d.1}
    let e : U ≃ Extension M (ι (τ d)) (restrict (ι (τ d)) d.1) :=
      { toFun := fun c => ⟨c.1.1, c.2⟩
        invFun := fun c => ⟨⟨c.1, hS d hd c.1 c.2.symm⟩, c.2⟩
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have hcard : (Finset.univ.filter fun c : {c // S c} =>
          restrict (ι (τ d)) c.1.1 = restrict (ι (τ d)) d.1).card = E := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr e
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hcard]
    have hEpos : 0 < E := by
      dsimp [E]
      exact Fintype.card_pos_iff.mpr ⟨⟨d, rfl⟩⟩
    have hE0 : (E : ℝ≥0∞) ≠ 0 := by exact_mod_cast hEpos.ne'
    have hEtop : (E : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top E
    rw [PMF.map_apply, tsum_eq_single dd]
    · rw [if_pos rfl, PMF.uniformOfFintype_apply]
      calc
        (E : ℝ≥0∞) * ((Fintype.card {c // S c} : ℝ≥0∞)⁻¹ * (E : ℝ≥0∞)⁻¹) =
            (Fintype.card {c // S c} : ℝ≥0∞)⁻¹ * ((E : ℝ≥0∞) * (E : ℝ≥0∞)⁻¹) := by
          ac_rfl
        _ = (Fintype.card {c // S c} : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hE0 hEtop, mul_one]
    · intro c hc
      have hne : d ≠ c.1 := by
        intro h
        apply hc
        apply Subtype.ext
        exact h.symm
      simp [hne]
  · have hleft : saturatedAdaptiveResamplingLaw ι τ S d = 0 := by
      rw [saturatedAdaptiveResamplingLaw, PMF.bind_apply]
      rw [ENNReal.tsum_eq_zero]
      intro c
      have hz : fiberResamplingLaw M (ι (τ c.1))
          (observedPattern M (ι (τ c.1)) c.1) d = 0 := by
        by_contra hn
        have hs : d ∈ (fiberResamplingLaw M (ι (τ c.1))
            (observedPattern M (ι (τ c.1)) c.1)).support := hn
        have hp := observedPattern_eq_of_mem_support_fiberResamplingLaw M
          (ι (τ c.1)) (observedPattern M (ι (τ c.1)) c.1) hs
        have hreg : restrict (ι (τ c.1)) c.1.1 = restrict (ι (τ c.1)) d.1 :=
          congrArg Subtype.val hp.symm
        exact hd (hS c.1 c.2 d hreg)
      rw [hz, mul_zero]
    rw [hleft, PMF.map_apply]
    symm
    rw [ENNReal.tsum_eq_zero]
    intro c
    have hne : d ≠ c.1 := by
      intro h
      apply hd
      rw [h]
      exact c.2
    simp [hne]

/-- If a permutation preserves the history and reverses a sign, the
sign is fair conditional on the history under the uniform law. -/
theorem expect_history_mul_sign_of_equiv {α H : Type*} [Fintype α] [Nonempty α]
    (e : α ≃ α) (history : α → H) (sign : α → Bool)
    (hh : ∀ c, history (e c) = history c) (hs : ∀ c, sign (e c) = !sign c)
    (G : H → ℝ) (F : Bool → ℝ) :
    (𝔼 c, G (history c) * F (sign c)) =
      (𝔼 c, G (history c)) * ((F false + F true) / 2) := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  let A := ∑ c, G (history c) * F (sign c)
  let A' := ∑ c, G (history c) * F (!(sign c))
  have hAA' : A = A' := by
    have h := Fintype.sum_equiv e
      (fun c => G (history (e c)) * F (sign (e c)))
      (fun c => G (history c) * F (sign c)) (fun _ => rfl)
    simp only [hh, hs] at h
    exact h.symm
  have hpoint (b : Bool) : F b + F (!b) = F false + F true := by
    cases b <;> simp [add_comm]
  have hadd : A + A' = (F false + F true) * ∑ c, G (history c) := by
    dsimp [A, A']
    rw [← Finset.sum_add_distrib]
    calc
      (∑ c, (G (history c) * F (sign c) + G (history c) * F (!(sign c)))) =
          ∑ c, G (history c) * (F false + F true) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← mul_add, hpoint]
      _ = _ := by
        simpa [mul_comm] using (Finset.sum_mul Finset.univ
          (fun c => G (history c)) (F false + F true)).symm
  have hs' : A = ((F false + F true) / 2) * ∑ c, G (history c) := by
    nlinarith
  change A / Fintype.card α =
    ((∑ c, G (history c)) / Fintype.card α) * ((F false + F true) / 2)
  rw [hs']
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne'
  field_simp

end SquareIce.RaySpinka
