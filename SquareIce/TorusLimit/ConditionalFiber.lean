import Mathlib.MeasureTheory.Integral.Prod
import SquareIce.TorusLimit.CommonLimit.FiniteEntropy
import SquareIce.TorusLimit.FiniteExpectation

/-!
# Conditional fibres of a uniform finite law with one independent colour

The results here are model independent.  In particular, the source type may be
any nonempty finite subtype of square-ice configurations.  A uniform bound on
all fixed-colour fibres therefore controls cylinder masses for the raw,
balanced, and both-zero-winding uniform sectors by the same argument.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open MeasureTheory ProbabilityTheory

namespace SquareIce.TorusLimit.ConditionalFiber

open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Restricting the source to any subtype cannot increase a fixed-colour
fibre cardinality. -/
theorem card_subtype_val_fiber_le
    {α β γ : Type*} [Fintype α]
    (p : α → Prop) [Fintype (Subtype p)]
    (f : α × γ → β) (t : γ) (b : β) (K : ℝ)
    (hcard : (Fintype.card {a : α // f (a, t) = b} : ℝ) ≤ K) :
    (Fintype.card {a : Subtype p // f (a.1, t) = b} : ℝ) ≤ K := by
  let F : {a : Subtype p // f (a.1, t) = b} → {a : α // f (a, t) = b} :=
    fun a => ⟨a.1.1, a.2⟩
  have hF : Function.Injective F := by
    intro a a' h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z => (z.1 : α)) h
  have hle : Fintype.card {a : Subtype p // f (a.1, t) = b} ≤
      Fintype.card {a : α // f (a, t) = b} :=
    Fintype.card_le_of_injective F hF
  have hleR : (Fintype.card {a : Subtype p // f (a.1, t) = b} : ℝ) ≤
      (Fintype.card {a : α // f (a, t) = b} : ℝ) := by
    exact_mod_cast hle
  exact hleR.trans hcard

/-- Mapping a product whose first factor is the pushforward of a finite
uniform law is the same as mapping the original uniform product. -/
lemma map_prod_uniform_of_eq_map
    {α β γ δ : Type*} [Fintype α] [Fintype γ]
    [Nonempty α] [Nonempty γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ]
    (ν : Measure δ) (l : α → δ) (hl : Measurable l)
    (hν : ν = Measure.map l (PMF.uniformOfFintype α).toMeasure)
    (g : δ × γ → β) (hg : Measurable g) :
    Measure.map g (ν.prod (PMF.uniformOfFintype γ).toMeasure) =
      Measure.map (fun p : α × γ => g (l p.1, p.2))
        ((PMF.uniformOfFintype α).toMeasure.prod
          (PMF.uniformOfFintype γ).toMeasure) := by
  subst ν
  calc
    Measure.map g ((Measure.map l (PMF.uniformOfFintype α).toMeasure).prod
        (PMF.uniformOfFintype γ).toMeasure) =
        Measure.map g (Measure.map (Prod.map l id)
          ((PMF.uniformOfFintype α).toMeasure.prod
            (PMF.uniformOfFintype γ).toMeasure)) := by
      congr 1
      simpa using (Measure.map_prod_map (PMF.uniformOfFintype α).toMeasure
        (PMF.uniformOfFintype γ).toMeasure hl measurable_id)
    _ = _ := by
      rw [Measure.map_map hg (hl.prodMap measurable_id)]
      rfl

/-- The real mass of an atom after mapping a product of two uniform finite
probability measures, written as explicit normalized sums. -/
lemma measureReal_map_uniform_prod_apply_singleton
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (f : α × γ → β) (hf : Measurable f) (b : β) :
    (Measure.map f ((PMF.uniformOfFintype α).toMeasure.prod
      (PMF.uniformOfFintype γ).toMeasure)).real {b} =
        (∑ t : γ, (∑ a : α,
          if f (a, t) = b then (1 : ℝ) else 0) / Fintype.card γ) /
            Fintype.card α := by
  classical
  rw [map_measureReal_apply hf (measurableSet_singleton b)]
  rw [← integral_indicator_one (hf (measurableSet_singleton b))]
  rw [integral_prod _ (Integrable.of_finite)]
  simp_rw [SquareIce.TorusLimit.integral_uniformPmfMeasure]
  simp only [Set.indicator, Pi.one_apply, Set.mem_preimage,
    Set.mem_singleton_iff]
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]

/-- If every fibre with the independent coordinate fixed has real cardinality
at most `K`, then every atom of the resulting mapped product law has mass at
most `K / |α|`. -/
theorem measureReal_map_uniform_prod_le_of_card_fiber_le
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (f : α × γ → β) (hf : Measurable f) (K : ℝ)
    (hcard : ∀ b t, (Fintype.card {a : α // f (a, t) = b} : ℝ) ≤ K)
    (b : β) :
    (Measure.map f ((PMF.uniformOfFintype α).toMeasure.prod
      (PMF.uniformOfFintype γ).toMeasure)).real {b} ≤
        K / Fintype.card α := by
  classical
  rw [measureReal_map_uniform_prod_apply_singleton f hf b]
  let Z : ℝ := Fintype.card α
  let C : ℝ := Fintype.card γ
  have hZ : 0 < Z := by
    dsimp [Z]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card γ)
  have hinner (t : γ) :
      (∑ a : α, if f (a, t) = b then (1 : ℝ) else 0) ≤ K := by
    convert hcard b t using 1
    simp only [Finset.sum_boole]
    exact_mod_cast (Fintype.card_subtype (fun a : α => f (a, t) = b)).symm
  have hout : (∑ t : γ, (∑ a : α,
      if f (a, t) = b then (1 : ℝ) else 0) / C) ≤ K := by
    calc
      (∑ t : γ, (∑ a : α,
          if f (a, t) = b then (1 : ℝ) else 0) / C) ≤
          ∑ _t : γ, K / C := by
        apply Finset.sum_le_sum
        intro t _
        exact div_le_div_of_nonneg_right (hinner t) hC.le
      _ = K := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
        ring
  change (∑ t : γ, (∑ a : α,
    if f (a, t) = b then (1 : ℝ) else 0) / C) / Z ≤ K / Z
  exact div_le_div_of_nonneg_right hout hZ.le

/-- The same fibre estimate phrased directly for a probability law known to
be the mapped uniform product. -/
theorem measureMass_le_of_uniform_prod_map
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : ProbabilityMeasure β) (f : α × γ → β) (hf : Measurable f)
    (hμ : (μ : Measure β) = Measure.map f
      ((PMF.uniformOfFintype α).toMeasure.prod
        (PMF.uniformOfFintype γ).toMeasure))
    (K : ℝ)
    (hcard : ∀ b t, (Fintype.card {a : α // f (a, t) = b} : ℝ) ≤ K)
    (b : β) :
    measureMass μ b ≤ K / Fintype.card α := by
  rw [measureMass, hμ]
  exact measureReal_map_uniform_prod_le_of_card_fiber_le f hf K hcard b

/-- Entropy consequence of a fixed-colour fibre bound, in the normalization
used by the common-torus-limit argument. -/
theorem log_card_sub_log_le_probabilityEntropy_of_uniform_prod_map
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : ProbabilityMeasure β) (f : α × γ → β) (hf : Measurable f)
    (hμ : (μ : Measure β) = Measure.map f
      ((PMF.uniformOfFintype α).toMeasure.prod
        (PMF.uniformOfFintype γ).toMeasure))
    (K : ℝ) (hK : 0 < K)
    (hcard : ∀ b t, (Fintype.card {a : α // f (a, t) = b} : ℝ) ≤ K) :
    Real.log (Fintype.card α) - Real.log K ≤ probabilityEntropy μ := by
  have hmass (b : β) : measureMass μ b ≤ K / Fintype.card α := by
    rw [measureMass, hμ]
    exact measureReal_map_uniform_prod_le_of_card_fiber_le f hf K hcard b
  have h := neg_log_le_probabilityEntropy_of_le μ hmass
  have hZ : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card α))
  calc
    Real.log (Fintype.card α) - Real.log K =
        -Real.log (K / Fintype.card α) := by
      rw [Real.log_div hK.ne' hZ]
      ring
    _ ≤ probabilityEntropy μ := h

/-- Power-of-two form of the fibre entropy estimate.  This is exactly the
`log |sector| - 2 * N * log 2` normalization used for shifted box colourings. -/
theorem log_card_sub_two_mul_log_two_le_probabilityEntropy_of_uniform_prod_map
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (μ : ProbabilityMeasure β) (f : α × γ → β) (hf : Measurable f)
    (hμ : (μ : Measure β) = Measure.map f
      ((PMF.uniformOfFintype α).toMeasure.prod
        (PMF.uniformOfFintype γ).toMeasure))
    (N : ℕ)
    (hcard : ∀ b t, (Fintype.card {a : α // f (a, t) = b} : ℝ) ≤
      (2 : ℝ) ^ (2 * N)) :
    Real.log (Fintype.card α) - 2 * N * Real.log 2 ≤
      probabilityEntropy μ := by
  have h := log_card_sub_log_le_probabilityEntropy_of_uniform_prod_map
    μ f hf hμ ((2 : ℝ) ^ (2 * N)) (by positivity) hcard
  simpa [Real.log_pow, Nat.cast_mul, mul_assoc] using h

end
end SquareIce.TorusLimit.ConditionalFiber
