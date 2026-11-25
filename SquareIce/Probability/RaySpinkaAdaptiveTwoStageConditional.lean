import SquareIce.Probability.RaySpinkaAdaptiveExteriorConditional

/-!
# Two successive adaptive exterior resampling steps

The one-step exterior coupling is followed by a second reveal-and-resample
step on its retained first colouring. The independent second colouring is
also retained. This is a genuine sequential kernel: a point mass contains
the reciprocal cardinality of the second output's extension fibre, and is zero
when the two successive adaptive summaries differ. The original first-stage
hidden colouring is integrated out exactly as in the one-step theorem.

This finite construction does not assert equality of the first and second
output marginals, independence of two regions of one colouring, a successful
common-interior splice, or an infinite-volume nested Ray--Spinka coupling.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance adaptiveTwoStageConditionalPropDecidable1 (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]

/-- Retain a pair `(c,d)`, reveal the adaptive exterior of `c`, and replace
only `c` by a uniform sample from its newly selected extension fibre. -/
noncomputable def adaptiveExteriorSecondStage
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H) :
    PMF (Coloring M × Coloring M × Coloring N) :=
  μ.bind fun z =>
    (fiberResamplingLaw M (ι (τ z.1)) (observedPattern M (ι (τ z.1)) z.1)).map
      (fun c => (z.1, c, z.2))

/-- Exact point mass after retaining a pair and applying one further adaptive
resampling step. No sum over the retained pair remains. -/
theorem adaptiveExteriorSecondStage_apply
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H)
    (a b : Coloring M) (d : Coloring N) :
    adaptiveExteriorSecondStage μ ι τ (a, b, d) =
      μ (a, d) * fiberResamplingLaw M (ι (τ a))
        (observedPattern M (ι (τ a)) a) b := by
  classical
  rw [adaptiveExteriorSecondStage, PMF.bind_apply]
  rw [tsum_eq_single (a, d)]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp only [if_true]
    · intro c hc
      have hne : (a, b, d) ≠ (a, c, d) := by
        intro h
        exact hc (congrArg (fun q => q.2.1) h).symm
      simp [hne]
  · rintro ⟨c, e⟩ hce
    have hmap : ((fiberResamplingLaw M (ι (τ c))
        (observedPattern M (ι (τ c)) c)).map
        (fun b => (c, b, e))) (a, b, d) = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro b'
      have hne : (a, b, d) ≠ (c, b', e) := by
        intro h
        apply hce
        have hac : a = c := congrArg Prod.fst h
        have hde : d = e := congrArg (fun q => q.2.2) h
        exact Prod.ext hac.symm hde.symm
      simp [hne]
    rw [hmap, mul_zero]

/-- Every charged output of the second stage has exactly the adaptive summary
which selected its extension fibre. -/
theorem adaptiveExteriorSecondStage_second_summary
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H)
    (hτ : AdaptiveObservationRule ι τ)
    {a b : Coloring M} {d : Coloring N}
    (hp : (a, b, d) ∈ (adaptiveExteriorSecondStage μ ι τ).support) :
    adaptiveExteriorSummary ι τ b = adaptiveExteriorSummary ι τ a := by
  classical
  rw [adaptiveExteriorSecondStage, PMF.mem_support_bind_iff] at hp
  obtain ⟨⟨c, e⟩, _hce, hp⟩ := hp
  rw [PMF.mem_support_map_iff] at hp
  obtain ⟨b', hb', heq⟩ := hp
  have hca : c = a := congrArg Prod.fst heq
  have hb : b' = b := congrArg (fun q => q.2.1) heq
  rw [← hca, ← hb]
  exact (adaptiveExteriorSummary_eq_observedPattern_iff ι τ hτ b' c).2
    (observedPattern_eq_of_mem_support_fiberResamplingLaw M (ι (τ c))
      (observedPattern M (ι (τ c)) c) hb')

/-- Two successive adaptive exterior explorations, with the independently
sampled colouring retained throughout the second step. -/
noncomputable def adaptiveExteriorTwoStageIndependentCoupling
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N)) :
    PMF (Coloring M × Coloring M × Coloring N) :=
  adaptiveExteriorSecondStage
    (adaptiveExteriorIndependentCoupling M N ι₁ τ₁ ν) ι₂ τ₂

/-- The exact sequential point mass is the one-step pair mass times the second
adaptive fibre kernel. This retains the second-stage dependence rather than
replacing it by either marginal. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_apply
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (ν : PMF (Coloring N)) (a b : Coloring M) (d : Coloring N) :
    adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν (a, b, d) =
      (PMF.uniformOfFintype (Coloring M) a * ν d) *
        fiberResamplingLaw M (ι₂ (τ₂ a))
          (observedPattern M (ι₂ (τ₂ a)) a) b := by
  rw [adaptiveExteriorTwoStageIndependentCoupling,
    adaptiveExteriorSecondStage_apply,
    adaptiveExteriorIndependentCoupling_apply M N ι₁ τ₁ hτ₁]

/-- **Normalized two-stage point-event formula.** On a common second-summary
fibre, the joint point mass is `N⁻¹ E₂(b)⁻¹ ν(d)`. Different second summaries
have mass zero. Here `N` counts all colourings and `E₂(b)` counts the literal
extensions selected by the second output `b`. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_apply_normalized
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (hτ₂ : AdaptiveObservationRule ι₂ τ₂)
    (ν : PMF (Coloring N)) (a b : Coloring M) (d : Coloring N) :
    adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν (a, b, d) =
      if adaptiveExteriorSummary ι₂ τ₂ b = adaptiveExteriorSummary ι₂ τ₂ a then
        (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ *
          (Fintype.card (Extension M (ι₂ (τ₂ a))
            (restrict (ι₂ (τ₂ a)) b.1)) : ℝ≥0∞)⁻¹ * ν d
      else 0 := by
  classical
  rw [adaptiveExteriorTwoStageIndependentCoupling_apply M N ι₁ τ₁ ι₂ τ₂ hτ₁,
    fiberResamplingLaw_apply_observed_of, PMF.uniformOfFintype_apply]
  by_cases h : adaptiveExteriorSummary ι₂ τ₂ b = adaptiveExteriorSummary ι₂ τ₂ a
  · have hp : observedPattern M (ι₂ (τ₂ a)) b =
        observedPattern M (ι₂ (τ₂ a)) a :=
      (adaptiveExteriorSummary_eq_observedPattern_iff ι₂ τ₂ hτ₂ b a).mp h
    rw [if_pos h, if_pos hp]
    ac_rfl
  · have hp : observedPattern M (ι₂ (τ₂ a)) b ≠
        observedPattern M (ι₂ (τ₂ a)) a := fun hp =>
      h ((adaptiveExteriorSummary_eq_observedPattern_iff ι₂ τ₂ hτ₂ b a).mpr hp)
    rw [if_neg h, if_neg hp]
    simp

/-- **Normalized point conditioning for iteration.**  If the retained
one-step point `(a,d)` is charged, dividing the joint triple probability by
that point's probability gives exactly the second adaptive fibre mass of `b`.
This is a point-event tower formula, not an assertion that the two output
marginals are equal. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_probability_point_div
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (ν : PMF (Coloring N)) (a b : Coloring M) (d : Coloring N)
    (hd : 0 < ν d) :
    Coupling.probability
        (adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν)
        {(a, b, d)} /
      Coupling.probability (adaptiveExteriorIndependentCoupling M N ι₁ τ₁ ν)
        {(a, d)} =
      (fiberResamplingLaw M (ι₂ (τ₂ a))
        (observedPattern M (ι₂ (τ₂ a)) a) b).toReal := by
  rw [Coupling.probability_eq_toOuterMeasure_toReal,
    Coupling.probability_eq_toOuterMeasure_toReal,
    PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    adaptiveExteriorTwoStageIndependentCoupling_apply M N ι₁ τ₁ ι₂ τ₂ hτ₁,
    adaptiveExteriorIndependentCoupling_apply M N ι₁ τ₁ hτ₁,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hμ : (PMF.uniformOfFintype (Coloring M) a).toReal ≠ 0 := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact inv_ne_zero (by exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (Coloring M) ≠ 0))
  have hν : (ν d).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hd.ne', ν.apply_ne_top d⟩
  field_simp

/-- A common second summary and a charged retained sample give a strictly
positive joint point mass. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_apply_pos
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ₁ : AdaptiveObservationRule ι₁ τ₁)
    (hτ₂ : AdaptiveObservationRule ι₂ τ₂)
    (ν : PMF (Coloring N)) (a b : Coloring M) (d : Coloring N)
    (hs : adaptiveExteriorSummary ι₂ τ₂ b = adaptiveExteriorSummary ι₂ τ₂ a)
    (hd : 0 < ν d) :
    0 < adaptiveExteriorTwoStageIndependentCoupling M N ι₁ τ₁ ι₂ τ₂ ν (a, b, d) := by
  rw [adaptiveExteriorTwoStageIndependentCoupling_apply_normalized
    M N ι₁ τ₁ ι₂ τ₂ hτ₁ hτ₂, if_pos hs]
  apply ENNReal.mul_pos_iff.mpr
  refine ⟨?_, hd⟩
  exact ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _),
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)⟩

end

end SquareIce.RaySpinka
