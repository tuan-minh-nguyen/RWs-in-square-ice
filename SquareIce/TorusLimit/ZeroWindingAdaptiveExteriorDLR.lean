import SquareIce.TorusLimit.ZeroWindingFiniteDLR

/-!
# Stable adaptive exterior conditioning on zero-winding tori

An adaptive summary is stable when the height on the exterior of its explored
region determines the summary itself. On the literal both-zero-winding torus
carrier, the corresponding adaptive relation is then exactly the fixed-domain
exterior relation. We identify its fibre cardinality and normalized uniform
kernel, prove support and resampling identities, and show that an
exterior-stable boundary event does not reweight a realized fibre.

All configurations below already satisfy both zero-winding constraints. This
is a finite height-law Markov bridge; it does not construct the DKKLM E8 spin
law, its two gauges, or any crossing estimate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

local instance adaptiveZeroWindingPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Freezing the explored exterior determines the adaptive summary. -/
def AdaptiveZeroWindingObservationRule {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice) : Prop :=
  ∀ ω η, SameZeroWindingExterior (domain (summary ω)) ω η →
    summary η = summary ω

/-- The realized summary together with its literal frozen exterior height. -/
def SameAdaptiveZeroWindingExterior {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (ω η : ZeroWindingEnvironment n) : Prop :=
  summary η = summary ω ∧ SameZeroWindingExterior (domain (summary ω)) ω η

lemma sameAdaptiveZeroWindingExterior_refl {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (ω : ZeroWindingEnvironment n) :
    SameAdaptiveZeroWindingExterior summary domain ω ω :=
  ⟨rfl, sameZeroWindingExterior_refl _ _⟩

lemma sameAdaptiveZeroWindingExterior_symm {n : ℕ} [NeZero n] {ι : Type*}
    {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    {ω η : ZeroWindingEnvironment n}
    (h : SameAdaptiveZeroWindingExterior summary domain ω η) :
    SameAdaptiveZeroWindingExterior summary domain η ω := by
  refine ⟨h.1.symm, ?_⟩
  rw [h.1]
  exact sameZeroWindingExterior_symm h.2

lemma sameAdaptiveZeroWindingExterior_trans {n : ℕ} [NeZero n] {ι : Type*}
    {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    {ω η ζ : ZeroWindingEnvironment n}
    (hωη : SameAdaptiveZeroWindingExterior summary domain ω η)
    (hηζ : SameAdaptiveZeroWindingExterior summary domain η ζ) :
    SameAdaptiveZeroWindingExterior summary domain ω ζ := by
  refine ⟨hηζ.1.trans hωη.1, ?_⟩
  apply sameZeroWindingExterior_trans hωη.2
  rw [← hωη.1]
  exact hηζ.2

/-- Stability removes the extra summary condition from an adaptive fibre. -/
theorem sameAdaptiveZeroWindingExterior_iff {n : ℕ} [NeZero n] {ι : Type*}
    {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    (hτ : AdaptiveZeroWindingObservationRule summary domain)
    (ω η : ZeroWindingEnvironment n) :
    SameAdaptiveZeroWindingExterior summary domain ω η ↔
      SameZeroWindingExterior (domain (summary ω)) ω η := by
  exact ⟨fun h => h.2, fun h => ⟨hτ ω η h, h⟩⟩

/-- The actual finite fibre of a stable adaptive exterior observation. -/
abbrev AdaptiveZeroWindingExteriorFiber {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (ω : ZeroWindingEnvironment n) :=
  RelationFiber (SameAdaptiveZeroWindingExterior summary domain) ω

/-- A stable adaptive fibre is canonically the corresponding fixed fibre. -/
noncomputable def adaptiveZeroWindingExteriorFiberEquiv {n : ℕ} [NeZero n]
    {ι : Type*} {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    (hτ : AdaptiveZeroWindingObservationRule summary domain)
    (ω : ZeroWindingEnvironment n) :
    AdaptiveZeroWindingExteriorFiber summary domain ω ≃
      ZeroWindingExteriorFiber (domain (summary ω)) ω :=
  Equiv.subtypeEquivRight (sameAdaptiveZeroWindingExterior_iff hτ ω)

/-- Exact adaptive normalization: no extra summary-cardinality factor appears. -/
theorem card_adaptiveZeroWindingExteriorFiber {n : ℕ} [NeZero n] {ι : Type*}
    {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    (hτ : AdaptiveZeroWindingObservationRule summary domain)
    (ω : ZeroWindingEnvironment n) :
    Fintype.card (AdaptiveZeroWindingExteriorFiber summary domain ω) =
      Fintype.card (ZeroWindingExteriorFiber (domain (summary ω)) ω) :=
  Fintype.card_congr (adaptiveZeroWindingExteriorFiberEquiv hτ ω)

/-- Uniform resampling of a realized stable adaptive exterior fibre. -/
noncomputable def adaptiveZeroWindingExteriorConditionalLaw {n : ℕ} [NeZero n]
    {ι : Type*} (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (ω : ZeroWindingEnvironment n) : PMF (ZeroWindingEnvironment n) :=
  uniformRelationFiberLaw (SameAdaptiveZeroWindingExterior summary domain)
    (sameAdaptiveZeroWindingExterior_refl summary domain) ω

/-- The adaptive normalized kernel is literally the fixed-domain Gibbs kernel. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_eq {n : ℕ} [NeZero n]
    {ι : Type*} {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    (hτ : AdaptiveZeroWindingObservationRule summary domain)
    (ω : ZeroWindingEnvironment n) :
    adaptiveZeroWindingExteriorConditionalLaw summary domain ω =
      zeroWindingExteriorConditionalLaw n (domain (summary ω)) ω := by
  apply PMF.ext
  intro η
  rw [adaptiveZeroWindingExteriorConditionalLaw,
    uniformRelationFiberLaw_apply
      (sameAdaptiveZeroWindingExterior_refl summary domain)
      sameAdaptiveZeroWindingExterior_symm sameAdaptiveZeroWindingExterior_trans,
    zeroWindingExteriorConditionalLaw_apply]
  by_cases h : SameAdaptiveZeroWindingExterior summary domain η ω
  · have hs : summary ω = summary η := h.1
    have hfixed : SameZeroWindingExterior (domain (summary ω)) η ω := by
      rw [hs]
      exact h.2
    rw [if_pos h, if_pos hfixed, card_adaptiveZeroWindingExteriorFiber hτ, hs]
  · have hfixed : ¬ SameZeroWindingExterior (domain (summary ω)) η ω := by
      intro hf
      have hs : summary ω = summary η :=
        (hτ ω η (sameZeroWindingExterior_symm hf)).symm
      apply h
      refine ⟨hs, ?_⟩
      rw [← hs]
      exact hf
    rw [if_neg h, if_neg hfixed]

/-- Exact point mass and inverse-fibre normalization on the actual
both-zero-winding state space. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_apply {n : ℕ} [NeZero n]
    {ι : Type*} {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    (ω η : ZeroWindingEnvironment n) :
    adaptiveZeroWindingExteriorConditionalLaw summary domain ω η =
      if SameAdaptiveZeroWindingExterior summary domain η ω then
        (Fintype.card (AdaptiveZeroWindingExteriorFiber summary domain η) : ℝ≥0∞)⁻¹
      else 0 := by
  exact uniformRelationFiberLaw_apply
    (sameAdaptiveZeroWindingExterior_refl summary domain)
    sameAdaptiveZeroWindingExterior_symm sameAdaptiveZeroWindingExterior_trans ω η

/-- Every charged configuration has the realized summary and frozen exterior. -/
theorem sameAdaptiveZeroWindingExterior_of_mem_support {n : ℕ} [NeZero n]
    {ι : Type*} {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    {ω η : ZeroWindingEnvironment n}
    (hη : η ∈ (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).support) :
    SameAdaptiveZeroWindingExterior summary domain ω η := by
  by_contra h
  exact hη (uniformRelationFiberLaw_apply_of_not_related
    (sameAdaptiveZeroWindingExterior_refl summary domain) h)

/-- A compatible adaptive fibre member has strictly positive conditional mass. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_pos {n : ℕ} [NeZero n]
    {ι : Type*} {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    {ω η : ZeroWindingEnvironment n}
    (h : SameAdaptiveZeroWindingExterior summary domain η ω) :
    0 < adaptiveZeroWindingExteriorConditionalLaw summary domain ω η := by
  rw [adaptiveZeroWindingExteriorConditionalLaw_apply, if_pos h]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- The kernel depends only on the realized adaptive exterior datum. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_eq_of_related {n : ℕ} [NeZero n]
    {ι : Type*} {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    {ω η : ZeroWindingEnvironment n}
    (h : SameAdaptiveZeroWindingExterior summary domain ω η) :
    adaptiveZeroWindingExteriorConditionalLaw summary domain ω =
      adaptiveZeroWindingExteriorConditionalLaw summary domain η := by
  exact uniformRelationFiberLaw_eq_of_related
    (sameAdaptiveZeroWindingExterior_refl summary domain)
    sameAdaptiveZeroWindingExterior_symm sameAdaptiveZeroWindingExterior_trans h

/-- Stable adaptive exterior resampling preserves the uniform both-zero-winding law. -/
theorem zeroWindingMeasure_bind_adaptiveExteriorConditionalLaw {n : ℕ} [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {ι : Type*}
    {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice} :
    (PMF.uniformOfFintype (ZeroWindingEnvironment n)).bind
        (adaptiveZeroWindingExteriorConditionalLaw summary domain) =
      PMF.uniformOfFintype (ZeroWindingEnvironment n) := by
  exact uniformRelationResamplingLaw_eq_uniform
    (sameAdaptiveZeroWindingExterior_refl summary domain)
    sameAdaptiveZeroWindingExterior_symm sameAdaptiveZeroWindingExterior_trans

/-- Measure form of stable adaptive both-zero-winding DLR invariance. -/
theorem zeroWindingMeasure_adaptiveExteriorDLR {n : ℕ} [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {ι : Type*}
    {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice} :
    (zeroWindingMeasure n).bind
        (fun ω => (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure) =
      zeroWindingMeasure n := by
  calc
    (zeroWindingMeasure n).bind
        (fun ω => (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure) =
        ((PMF.uniformOfFintype (ZeroWindingEnvironment n)).bind
          (adaptiveZeroWindingExteriorConditionalLaw summary domain)).toMeasure :=
      pmf_toMeasure_bind _ _
    _ = (PMF.uniformOfFintype (ZeroWindingEnvironment n)).toMeasure :=
      congrArg PMF.toMeasure
        zeroWindingMeasure_bind_adaptiveExteriorConditionalLaw
    _ = zeroWindingMeasure n := rfl

/-- A boundary event determined by the frozen exterior height. -/
def ZeroWindingExteriorStable {n : ℕ} [NeZero n] (D : Set Lattice)
    (B : Set (ZeroWindingEnvironment n)) : Prop :=
  ∀ {ω η}, SameZeroWindingExterior D ω η → (ω ∈ B ↔ η ∈ B)

/-- Conditioning a realized exterior fibre on an exterior-stable boundary event
requires no further restriction: every charged configuration satisfies it. -/
theorem mem_boundary_of_mem_adaptiveConditionalSupport {n : ℕ} [NeZero n]
    {ι : Type*} {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice}
    {B : Set (ZeroWindingEnvironment n)} {ω η : ZeroWindingEnvironment n}
    (hB : ZeroWindingExteriorStable (domain (summary ω)) B) (hω : ω ∈ B)
    (hη : η ∈ (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).support) :
    η ∈ B := by
  exact (hB (sameAdaptiveZeroWindingExterior_of_mem_support hη).2).mp hω

/-- The normalized adaptive fibre law assigns mass one to a charged
exterior-stable boundary event. -/
theorem adaptiveZeroWindingExteriorConditionalLaw_toMeasure_boundary {n : ℕ}
    [NeZero n] {ι : Type*} {summary : ZeroWindingEnvironment n → ι}
    {domain : ι → Set Lattice} {B : Set (ZeroWindingEnvironment n)}
    {ω : ZeroWindingEnvironment n}
    (hB : ZeroWindingExteriorStable (domain (summary ω)) B) (hω : ω ∈ B) :
    (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure B = 1 := by
  apply (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).2
  intro η hη
  exact mem_boundary_of_mem_adaptiveConditionalSupport hB hω hη

/-- The part of an actual exterior fibre satisfying a boundary event. -/
abbrev ZeroWindingExteriorBoundaryFiber {n : ℕ} [NeZero n] (D : Set Lattice)
    (B : Set (ZeroWindingEnvironment n)) (ω : ZeroWindingEnvironment n) :=
  {η : ZeroWindingExteriorFiber D ω // η.1 ∈ B}

/-- On a charged exterior-stable boundary event, its restricted and unrestricted
fibre normalizations coincide exactly. -/
theorem card_zeroWindingExteriorBoundaryFiber_of_stable {n : ℕ} [NeZero n]
    {D : Set Lattice} {B : Set (ZeroWindingEnvironment n)}
    {ω : ZeroWindingEnvironment n}
    (hB : ZeroWindingExteriorStable D B) (hω : ω ∈ B) :
    Fintype.card (ZeroWindingExteriorBoundaryFiber D B ω) =
      Fintype.card (ZeroWindingExteriorFiber D ω) := by
  apply Fintype.card_congr
  exact
    { toFun := Subtype.val
      invFun := fun η => ⟨η, (hB η.2).mp hω⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Resampled original periodic lifts under a stable adaptive exterior rule. -/
noncomputable def zeroWindingAdaptiveExteriorResamplingMeasure {n : ℕ} [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice) :
    Measure Environment :=
  Measure.map (fun ω : ZeroWindingEnvironment n => periodicLift ω.1)
    ((PMF.uniformOfFintype (ZeroWindingEnvironment n)).bind
      (adaptiveZeroWindingExteriorConditionalLaw summary domain)).toMeasure

/-- The resampled original lifts have exactly the actual finite-volume law. -/
theorem zeroWindingAdaptiveExteriorResamplingMeasure_eq {n : ℕ} [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] {ι : Type*}
    {summary : ZeroWindingEnvironment n → ι} {domain : ι → Set Lattice} :
    zeroWindingAdaptiveExteriorResamplingMeasure summary domain =
      zeroWindingFiniteVolumeMeasure n := by
  rw [zeroWindingAdaptiveExteriorResamplingMeasure,
    zeroWindingMeasure_bind_adaptiveExteriorConditionalLaw]
  rfl

/-- Probability-measure packaging on the actual positive-even torus sequence. -/
noncomputable def zeroWindingAdaptiveExteriorResamplingProbability (k : ℕ)
    {ι : Type*} (summary : ZeroWindingEnvironment (2 * (k + 1)) → ι)
    (domain : ι → Set Lattice) : ProbabilityMeasure Environment :=
  ⟨zeroWindingAdaptiveExteriorResamplingMeasure summary domain,
    Measure.isProbabilityMeasure_map (measurable_zeroWindingLift _).aemeasurable⟩

/-- Every term of the adaptively resampled sequence equals the original actual
zero-winding probability; no additional limit hypothesis is used. -/
@[simp] theorem zeroWindingAdaptiveExteriorResamplingProbability_eq (k : ℕ)
    {ι : Type*} {summary : ZeroWindingEnvironment (2 * (k + 1)) → ι}
    {domain : ι → Set Lattice} :
    zeroWindingAdaptiveExteriorResamplingProbability k summary domain =
      zeroWindingProbability k := by
  apply ProbabilityMeasure.toMeasure_injective
  exact zeroWindingAdaptiveExteriorResamplingMeasure_eq

end
end SquareIce.TorusLimit
