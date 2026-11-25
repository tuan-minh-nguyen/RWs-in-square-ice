/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

The right-grid stopped-limit and conditional-expectation UI arguments below
are native re-elaborations of TauCeti PR 36784 at commit
85cb88f567651e41d29f2ac3100d1b3d7ed92b58 (Apache 2.0).
The progressive-measurability and SquareIce instantiations are new.
-/
import SquareIce.Probability.CorrectedNaturalDyadicCeiling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Metrizable.Basic

set_option maxHeartbeats 800000

/-!
# Arbitrary-range bounded optional sampling on the natural corrected path

The elementary countable-range sampling theorem is extended to arbitrary
bounded stopping times. The proof uses capped dyadic ceilings, pointwise
càdlàg path regularity and conditional-expectation uniform integrability.
It does not assert unbounded-time sampling, a normalized bracket, class DL,
Aldous control or tightness.
-/

open Filter Function MeasurableSpace MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- A countable-range deterministic time change preserves joint strong
measurability when every value in its range has a strongly measurable section. -/
private theorem stronglyMeasurable_uncurry_of_countable_range
    {α κ Ω E : Type*} [MeasurableSpace α] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [MeasurableSpace E] [PseudoMetrizableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (g : α → κ) (hg : Measurable g) (hgc : (Set.range g).Countable)
    (u : κ → Ω → E) (hu : ∀ q ∈ Set.range g, StronglyMeasurable (u q)) :
    StronglyMeasurable (fun p : α × Ω => u (g p.1) p.2) := by
  apply Measurable.stronglyMeasurable
  intro B hB
  have heq : (fun p : α × Ω => u (g p.1) p.2) ⁻¹' B =
      ⋃ q ∈ Set.range g, (g ⁻¹' {q}) ×ˢ (u q ⁻¹' B) := by
    ext p
    constructor
    · intro hp
      exact Set.mem_biUnion (show g p.1 ∈ Set.range g from ⟨p.1, rfl⟩) ⟨rfl, hp⟩
    · intro hp
      obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
      rcases hpq with ⟨hp1, hp2⟩
      change g p.1 = q at hp1
      change u q p.2 ∈ B at hp2
      simpa [hp1] using hp2
  rw [heq]
  exact MeasurableSet.biUnion hgc fun q hq =>
    (hg (measurableSet_singleton q)).prod ((hu q hq).measurable hB)

private theorem measurable_dyadicCeiling (n : ℕ) : Measurable (dyadicCeiling n) := by
  apply Measurable.subtype_mk
  have ht : Measurable (fun t : ℝ≥0 => (2 ^ n : ℝ) * (t : ℝ)) :=
    measurable_const.mul NNReal.continuous_coe.measurable
  exact ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp ht.nat_ceil).div_const _

/-- A strongly adapted, pointwise right-continuous nonnegative-real-time
process is strongly progressive on its raw filtration. -/
private theorem stronglyProgressive_of_stronglyAdapted_of_rightContinuous
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → E}
    (hu : StronglyAdapted ℱ u)
    (hcont : ∀ z t, ContinuousWithinAt (fun t => u t z) (Set.Ici t) t) :
    IsStronglyProgressive ℱ u := by
  intro s
  let g : ℕ → Set.Iic s → ℝ≥0 := fun n t => min s (dyadicCeiling n t.1)
  have hgm (n : ℕ) : Measurable (g n) :=
    measurable_const.min ((measurable_dyadicCeiling n).comp measurable_subtype_coe)
  have hgc (n : ℕ) : (Set.range (g n)).Countable := by
    refine ((countable_range_dyadicCeiling n).image (min s)).mono ?_
    rintro q ⟨t, rfl⟩
    exact ⟨dyadicCeiling n t.1, ⟨t.1, rfl⟩, rfl⟩
  have hstep (n : ℕ) :
      StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ s)]
        (fun p : Set.Iic s × Ω => u (g n p.1) p.2) := by
    apply stronglyMeasurable_uncurry_of_countable_range (mΩ := ℱ s) (g n) (hgm n) (hgc n)
    intro q hq
    obtain ⟨t, rfl⟩ := hq
    exact (hu _).mono (ℱ.mono (min_le_left _ _))
  apply stronglyMeasurable_of_tendsto atTop hstep
  rw [tendsto_pi_nhds]
  intro p
  have hps : (p.1 : ℝ≥0) ≤ s := p.1.property
  have ht : Tendsto (fun n => g n p.1) atTop (𝓝[≥] (p.1 : ℝ≥0)) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have ht0 : Tendsto (fun n : ℕ => min s (dyadicCeiling n (p.1 : ℝ≥0))) atTop
          (𝓝 (min s (p.1 : ℝ≥0))) :=
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)).min
          (tendsto_dyadicCeiling (p.1 : ℝ≥0)))
      simpa only [g, min_eq_right hps] using ht0
    · exact Eventually.of_forall fun n =>
        le_min hps (le_dyadicCeiling n p.1)
  exact (hcont p.2 p.1).tendsto.comp ht

/-- Pointwise right continuity of the literal corrected path on `ℝ≥0`, with
its unfinished current correction included. -/
theorem continuousWithinAt_realizedContinuousCorrectedProcess_Ici
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (t : ℝ≥0) :
    ContinuousWithinAt
      (fun s : ℝ≥0 => continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (s : ℝ)) (Set.Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hc := (isCadlagPath_continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2).1 (t : ℝ)
  have hm : MapsTo (fun s : ℝ≥0 => (s : ℝ)) (Set.Ioi t) (Set.Ioi (t : ℝ)) :=
    fun _ hs => by exact_mod_cast hs
  simpa only [Function.comp_def] using
    hc.comp NNReal.continuous_coe.continuousAt.continuousWithinAt hm

/-- The actual corrected path is strongly progressive on its own natural
filtration, without completing or right-continuously enlarging that filtration. -/
theorem isStronglyProgressive_realizedContinuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    IsStronglyProgressive (correctedNaturalFiltration i F ω start)
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) := by
  exact stronglyProgressive_of_stronglyAdapted_of_rightContinuous
    (stronglyAdapted_realized_continuousCorrectedProcess i F ω start)
    (continuousWithinAt_realizedContinuousCorrectedProcess_Ici i F ω start)

/-- Conditional expectations of one Lp variable form a uniformly Lp
integrable family, for finite p ≥ 1. Adapted from the exact TauCeti proof;
conditional Jensen is applied to the real variable `‖f‖ ^ p`. -/
private theorem memLp_uniformIntegrable_condExp
    {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} {f : Ω → E}
    (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {ℱ : ι → MeasurableSpace Ω} (hℱ : ∀ i, ℱ i ≤ mΩ) :
    UniformIntegrable (fun i => μ[f | ℱ i]) p μ := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hp_top
  have hp_real : 1 ≤ p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top]
  have hint : Integrable (fun z => ‖f z‖ ^ p.toReal) μ :=
    (integrable_norm_rpow_iff hf.aestronglyMeasurable
      (ne_of_gt (zero_lt_one.trans_le hp)) hp_top).2 hf
  have hui := hint.uniformIntegrable_condExp hℱ
  have hunif : UnifIntegrable (fun i => μ[f | ℱ i]) p μ := by
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hui.unifIntegrable (Real.rpow_pos_of_pos hε p.toReal)
    refine ⟨δ, hδ, fun i s hs hμs => ?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    apply (ENNReal.rpow_le_rpow_iff hp_pos).mp
    calc
      eLpNorm (μ[f | ℱ i]) p (μ.restrict s) ^ p.toReal =
          eLpNorm (fun z => ‖μ[f | ℱ i] z‖ ^ p.toReal) 1 (μ.restrict s) := by
        symm
        simpa [ENNReal.ofReal_toReal hp_top] using
          (eLpNorm_norm_rpow (p := (1 : ℝ≥0∞)) (μ := μ.restrict s)
            (μ[f | ℱ i]) hp_pos)
      _ ≤ eLpNorm (μ[(fun z => ‖f z‖ ^ p.toReal) | ℱ i]) 1 (μ.restrict s) := by
        apply eLpNorm_mono_ae
        filter_upwards [ae_restrict_of_ae (Integrable.norm_condExp_rpow_le hp_real hint),
          ae_restrict_of_ae (condExp_nonneg (μ := μ) (m := ℱ i)
            (f := fun z => ‖f z‖ ^ p.toReal)
            (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _))] with z hz hnonneg
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg hnonneg] using hz
      _ ≤ ENNReal.ofReal (ε ^ p.toReal) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
        exact hbound i s hs hμs
      _ = (ENNReal.ofReal ε) ^ p.toReal := (ENNReal.ofReal_rpow_of_pos hε).symm
  refine ⟨fun _ => integrable_condExp.aestronglyMeasurable, hunif,
    (eLpNorm f p μ).toNNReal, fun i => ?_⟩
  exact (eLpNorm_condExp_le_eLpNorm f hp).trans_eq
    (ENNReal.coe_toNNReal hf.eLpNorm_ne_top).symm

/-- Right-continuous stopped values converge along random times tending from
above to a finite random time. This is the pathwise TauCeti mechanism. -/
private theorem tendsto_stoppedValue_of_tendsto_of_le
    {α Ω E ι : Type*} [TopologicalSpace E]
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [Nonempty ι]
    (X : ι → Ω → E) {l : Filter α} {σ : α → Ω → WithTop ι}
    {τ : Ω → WithTop ι} {z : Ω} (hτ : τ z ≠ ⊤)
    (hσ : Tendsto (fun a => σ a z) l (𝓝 (τ z)))
    (hle : ∀ᶠ a in l, τ z ≤ σ a z)
    (hX : ContinuousWithinAt (fun t => X t z) (Set.Ici (τ z).untopA) (τ z).untopA) :
    Tendsto (fun a => stoppedValue X (σ a) z) l (𝓝 (stoppedValue X τ z)) := by
  have h : Tendsto (fun a => (σ a z).untopA) l (𝓝[≥] (τ z).untopA) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(WithTop.tendsto_untopA hτ).comp hσ, ?_⟩
    filter_upwards [hσ.eventually (eventually_ne_nhds hτ), hle] with a ha hle'
    exact WithTop.untopA_mono ha hle'
  simpa only [stoppedValue, Function.comp_def] using hX.tendsto.comp h

/-- Capped stopped paths converge along the totalized dyadic ceilings. -/
private theorem tendsto_stoppedProcess_withTopDyadicCeiling
    {Ω E : Type*} [TopologicalSpace E]
    (X : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (z : Ω)
    (hτT : τ z ≤ (T : WithTop ℝ≥0))
    (hX : ∀ t, ContinuousWithinAt (fun u => X u z) (Set.Ici t) t) :
    Tendsto (fun n => stoppedProcess X (fun z => withTopDyadicCeiling n (τ z)) T z)
      atTop (𝓝 (stoppedProcess X τ T z)) := by
  have hfinite : min (T : WithTop ℝ≥0) (τ z) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top T))
  have hmin : Tendsto (fun n => min (T : WithTop ℝ≥0) (withTopDyadicCeiling n (τ z)))
      atTop (𝓝 (min (T : WithTop ℝ≥0) (τ z))) :=
    tendsto_const_nhds.min (tendsto_withTopDyadicCeiling hτT)
  simp only [stoppedProcess_eq_stoppedValue_apply]
  exact tendsto_stoppedValue_of_tendsto_of_le X
    (σ := fun n z => min (T : WithTop ℝ≥0) (withTopDyadicCeiling n (τ z)))
    (τ := fun z => min (T : WithTop ℝ≥0) (τ z)) (z := z) hfinite hmin
    (Eventually.of_forall fun n =>
      min_le_min_left _ (le_withTopDyadicCeiling hτT n)) (hX _)

/-- L1 convergence of capped dyadic stopped values, together with
integrability of their limit. No pathwise dominator is assumed. -/
private theorem memLp_one_and_tendsto_eLpNorm_stoppedProcess_withTopDyadicCeiling
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0}
    (hM : Martingale M ℱ μ)
    (hcont : ∀ z t, ContinuousWithinAt (fun t => M t z) (Set.Ici t) t)
    (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    MemLp (stoppedProcess M τ T) 1 μ ∧
      Tendsto (fun n => eLpNorm
        (stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T -
          stoppedProcess M τ T) 1 μ) atTop (𝓝 0) := by
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n z =>
    min (T : WithTop ℝ≥0) (withTopDyadicCeiling n (τ z))
  have hρ (n : ℕ) : IsStoppingTime ℱ (ρ n) :=
    (isStoppingTime_const ℱ T).min (isStoppingTime_withTopDyadicCeiling hτ hτT n)
  have hρcount (n : ℕ) : (Set.range (ρ n)).Countable := by
    refine ((countable_range_withTopDyadicCeiling_comp n τ).image
      (min (T : WithTop ℝ≥0))).mono ?_
    rintro q ⟨z, rfl⟩
    exact ⟨withTopDyadicCeiling n (τ z), ⟨z, rfl⟩, rfl⟩
  have hsamp (n : ℕ) :
      stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T =ᵐ[μ]
        μ[M T | (hρ n).measurableSpace] := by
    simpa only [stoppedProcess_eq_stoppedValue, ρ] using
      hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
        (hρ n) (fun _ => min_le_left _ _) (hρcount n)
  have hT : MemLp (M T) 1 μ := memLp_one_iff_integrable.2 (hM.integrable T)
  have hui0 : UniformIntegrable (fun n => μ[M T | (hρ n).measurableSpace]) 1 μ :=
    memLp_uniformIntegrable_condExp hT le_rfl ENNReal.one_ne_top
      (fun n => (hρ n).measurableSpace_le)
  have hui : UniformIntegrable
      (fun n => stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T) 1 μ :=
    hui0.ae_eq fun n => (hsamp n).symm
  have hlim : ∀ᵐ z ∂μ, Tendsto
      (fun n => stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T z)
        atTop (𝓝 (stoppedProcess M τ T z)) :=
    ae_of_all _ fun z => tendsto_stoppedProcess_withTopDyadicCeiling M τ T z
      (hτT z) (hcont z)
  have hmem := hui.memLp_of_ae_tendsto hlim
  refine ⟨hmem, tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => hui.aestronglyMeasurable n) hmem hui.2.1 hlim⟩

/-- Bounded optional sampling for a strongly progressive, pointwise
right-continuous martingale on a raw filtration. -/
private theorem stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0}
    (hM : Martingale M ℱ μ) (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ z t, ContinuousWithinAt (fun t => M t z) (Set.Ici t) t)
    (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue M τ =ᵐ[μ] μ[M T | hτ.measurableSpace] := by
  have hresult := memLp_one_and_tendsto_eLpNorm_stoppedProcess_withTopDyadicCeiling
    hM hcont hτ T hτT
  have hstop : stoppedProcess M τ T = stoppedValue M τ := by
    ext z
    simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue, min_eq_right (hτT z)]
  have hint : Integrable (stoppedValue M τ) μ := by
    rw [← hstop]
    exact memLp_one_iff_integrable.mp hresult.1
  have hm : StronglyMeasurable[hτ.measurableSpace] (stoppedValue M τ) := by
    borelize E
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_stoppedValue hprog hτ,
        (stronglyMeasurable_stoppedValue_of_le hprog hτ hτT).isSeparable_range⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hM.integrable T)
    (fun _ _ _ => hint.integrableOn) (fun A hA _ => ?_) hm.aestronglyMeasurable
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n z =>
    min (T : WithTop ℝ≥0) (withTopDyadicCeiling n (τ z))
  have hρ (n : ℕ) : IsStoppingTime ℱ (ρ n) :=
    (isStoppingTime_const ℱ T).min (isStoppingTime_withTopDyadicCeiling hτ hτT n)
  have hρcount (n : ℕ) : (Set.range (ρ n)).Countable := by
    refine ((countable_range_withTopDyadicCeiling_comp n τ).image
      (min (T : WithTop ℝ≥0))).mono ?_
    rintro q ⟨z, rfl⟩
    exact ⟨withTopDyadicCeiling n (τ z), ⟨z, rfl⟩, rfl⟩
  have hsample (n : ℕ) :
      stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T =ᵐ[μ]
        μ[M T | (hρ n).measurableSpace] := by
    simpa only [stoppedProcess_eq_stoppedValue, ρ] using
      hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
        (hρ n) (fun _ => min_le_left _ _) (hρcount n)
  have hsamp (n : ℕ) :
      ∫ z in A, stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T z ∂μ =
        ∫ z in A, M T z ∂μ := by
    have hAρ := hτ.measurableSpace_mono (hρ n)
      (fun z => le_min (hτT z) (le_withTopDyadicCeiling (hτT z) n)) A hA
    exact (setIntegral_congr_ae (hτ.measurableSpace_le A hA)
      ((hsample n).mono fun _ h _ => h)).trans
        (setIntegral_condExp (hρ n).measurableSpace_le (hM.integrable T) hAρ)
  have hlim := hresult.2
  rw [hstop] at hlim
  exact tendsto_nhds_unique
    (tendsto_setIntegral_of_L1' (stoppedValue M τ) hint.aestronglyMeasurable
      (Eventually.of_forall fun n => integrable_condExp.congr (hsample n).symm) hlim A)
    (by simpa only [hsamp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ z in A, M T z ∂μ) atTop
        (𝓝 (∫ z in A, M T z ∂μ))))

/-- Ordered bounded optional sampling on a raw filtration; only the later
stopping time needs a deterministic bound. -/
private theorem stoppedValue_ae_eq_condExp_of_le_of_rightContinuous
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} {σ τ : Ω → WithTop ℝ≥0}
    (hM : Martingale M ℱ μ) (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ z t, ContinuousWithinAt (fun t => M t z) (Set.Ici t) t)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue M σ =ᵐ[μ] μ[stoppedValue M τ | hσ.measurableSpace] := by
  have heq := stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous
    hM hprog hcont hτ hτT
  exact (stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous
    hM hprog hcont hσ (fun z => (hστ z).trans (hτT z))).trans
      ((condExp_condExp_of_le (hσ.measurableSpace_mono hτ hστ)
        hτ.measurableSpace_le).symm.trans (condExp_congr_ae heq).symm)

/-- Arbitrary-range optional sampling at one bounded stopping time of the
actual natural corrected path. The unfinished current correction is retained. -/
theorem stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ =ᵐ[independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (T : ℝ)) | hτ.measurableSpace] := by
  exact stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous
    (martingale_realizedContinuousCorrectedProcess_natural i F ω start)
    (isStronglyProgressive_realizedContinuousCorrectedProcess i F ω start)
    (continuousWithinAt_realizedContinuousCorrectedProcess_Ici i F ω start) hτ hτT

/-- Arbitrary-range optional sampling at two ordered bounded stopping times of
the actual natural corrected path. Only the later time needs a bound. -/
theorem stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) σ =ᵐ[independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ | hσ.measurableSpace] := by
  exact stoppedValue_ae_eq_condExp_of_le_of_rightContinuous
    (martingale_realizedContinuousCorrectedProcess_natural i F ω start)
    (isStronglyProgressive_realizedContinuousCorrectedProcess i F ω start)
    (continuousWithinAt_realizedContinuousCorrectedProcess_Ici i F ω start)
    hτ hσ hστ hτT

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
