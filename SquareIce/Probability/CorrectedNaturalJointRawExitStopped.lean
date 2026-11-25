/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The dyadic-ceiling optional-sampling mechanism is natively re-elaborated from
the verified baseline `ContinuousCorrectedNaturalArbitraryOptionalSampling`,
which records TauCeti PR36784 at commit
85cb88f567651e41d29f2ac3100d1b3d7ed92b58 and PR32193 at commit
94ac3a4f16f080d638dee2403b3e347e22939c61 (Apache 2.0). The joint progressive,
stopped-vector and raw-exit declarations are new SquareIce code.
-/
import SquareIce.Probability.CorrectedNaturalRawExitVisibility
import SquareIce.Probability.ContinuousCorrectedNaturalStoppedClassDL
import SquareIce.Probability.JointCorrectedRightContinuity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Metrizable.Basic

set_option maxHeartbeats 800000

/-!
# Joint corrected dynamics stopped at a visible raw exit

The raw exit furnished by `CorrectedNaturalRawExitVisibility` is optional for
both corrected coordinates together, not for either smaller coordinate
filtration in isolation. We prove optional sampling and stopped-process
dynamics directly for the actual Euclidean vector martingale on
`jointCorrectedNaturalFiltration`. Bounded optional values of every
joint-stopped process have a common fourth dominant and form a class-DL family
on each deterministic horizon.

The zero-corrector/constant-drift reconstruction remains an explicit premise
of every raw-exit specialization. No finite-exit assertion, nonzero-corrector
visibility, covariation result or unbounded optional sampling is made.
-/

open Filter Finset Function MeasurableSpace MeasureTheory Preorder Set TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibility
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.ContinuousTimeMaximal
open SquareIce.FullPlaneWalk.QuenchedJ1

private theorem stronglyMeasurable_uncurry_of_countable_range_jointExit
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

private theorem measurable_dyadicCeiling_jointExit (n : ℕ) : Measurable (dyadicCeiling n) := by
  apply Measurable.subtype_mk
  have ht : Measurable (fun t : ℝ≥0 => (2 ^ n : ℝ) * (t : ℝ)) :=
    measurable_const.mul NNReal.continuous_coe.measurable
  exact ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp ht.nat_ceil).div_const _

/-- A strongly adapted, pointwise right-continuous nonnegative-real-time
process is strongly progressive on its raw filtration. -/
private theorem stronglyProgressive_of_stronglyAdapted_of_rightContinuous_jointExit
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
    measurable_const.min ((measurable_dyadicCeiling_jointExit n).comp measurable_subtype_coe)
  have hgc (n : ℕ) : (Set.range (g n)).Countable := by
    refine ((countable_range_dyadicCeiling n).image (min s)).mono ?_
    rintro q ⟨t, rfl⟩
    exact ⟨dyadicCeiling n t.1, ⟨t.1, rfl⟩, rfl⟩
  have hstep (n : ℕ) :
      StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ s)]
        (fun p : Set.Iic s × Ω => u (g n p.1) p.2) := by
    apply stronglyMeasurable_uncurry_of_countable_range_jointExit (mΩ := ℱ s) (g n) (hgm n) (hgc n)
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


/-- The actual vector path is right-continuous on nonnegative real time. -/
theorem continuousWithinAt_realizedCorrectedVectorProcess_Ici_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (t : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => realizedCorrectedVectorProcess F ω start s z)
      (Set.Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  exact continuousWithinAt_realizedCorrectedVectorProcess_Ioi F ω start z t

/-- The full corrected vector is strongly progressive on its literal joint
natural filtration. -/
theorem isStronglyProgressive_realizedCorrectedVectorProcess_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    IsStronglyProgressive (jointCorrectedNaturalFiltration F ω start)
      (realizedCorrectedVectorProcess F ω start) :=
  stronglyProgressive_of_stronglyAdapted_of_rightContinuous_jointExit
    (stronglyAdapted_realizedCorrectedVectorProcess_joint F ω start)
    (continuousWithinAt_realizedCorrectedVectorProcess_Ici_jointExit F ω start)

private theorem memLp_uniformIntegrable_condExp_jointExit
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
private theorem tendsto_stoppedValue_of_tendsto_of_le_jointExit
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
private theorem tendsto_stoppedProcess_withTopDyadicCeiling_jointExit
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
  exact tendsto_stoppedValue_of_tendsto_of_le_jointExit X
    (σ := fun n z => min (T : WithTop ℝ≥0) (withTopDyadicCeiling n (τ z)))
    (τ := fun z => min (T : WithTop ℝ≥0) (τ z)) (z := z) hfinite hmin
    (Eventually.of_forall fun n =>
      min_le_min_left _ (le_withTopDyadicCeiling hτT n)) (hX _)

/-- L1 convergence of capped dyadic stopped values, together with
integrability of their limit. No pathwise dominator is assumed. -/
private theorem memLp_one_and_tendsto_eLpNorm_stoppedProcess_withTopDyadicCeiling_jointExit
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
    memLp_uniformIntegrable_condExp_jointExit hT le_rfl ENNReal.one_ne_top
      (fun n => (hρ n).measurableSpace_le)
  have hui : UniformIntegrable
      (fun n => stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T) 1 μ :=
    hui0.ae_eq fun n => (hsamp n).symm
  have hlim : ∀ᵐ z ∂μ, Tendsto
      (fun n => stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T z)
        atTop (𝓝 (stoppedProcess M τ T z)) :=
    ae_of_all _ fun z => tendsto_stoppedProcess_withTopDyadicCeiling_jointExit M τ T z
      (hτT z) (hcont z)
  have hmem := hui.memLp_of_ae_tendsto hlim
  refine ⟨hmem, tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => hui.aestronglyMeasurable n) hmem hui.2.1 hlim⟩

/-- Bounded optional sampling for a strongly progressive, pointwise
right-continuous martingale on a raw filtration. -/
private theorem stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_jointExit
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0}
    (hM : Martingale M ℱ μ) (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ z t, ContinuousWithinAt (fun t => M t z) (Set.Ici t) t)
    (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue M τ =ᵐ[μ] μ[M T | hτ.measurableSpace] := by
  have hresult := memLp_one_and_tendsto_eLpNorm_stoppedProcess_withTopDyadicCeiling_jointExit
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
private theorem stoppedValue_ae_eq_condExp_of_le_of_rightContinuous_jointExit
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} {σ τ : Ω → WithTop ℝ≥0}
    (hM : Martingale M ℱ μ) (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ z t, ContinuousWithinAt (fun t => M t z) (Set.Ici t) t)
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue M σ =ᵐ[μ] μ[stoppedValue M τ | hσ.measurableSpace] := by
  have heq := stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_jointExit
    hM hprog hcont hτ hτT
  exact (stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_jointExit
    hM hprog hcont hσ (fun z => (hστ z).trans (hτT z))).trans
      ((condExp_condExp_of_le (hσ.measurableSpace_mono hτ hστ)
        hτ.measurableSpace_le).symm.trans (condExp_congr_ae heq).symm)


/-- Arbitrary-range bounded optional sampling of the actual corrected vector
on its joint natural filtration. -/
theorem stoppedValue_realizedCorrectedVectorProcess_ae_eq_condExp_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (realizedCorrectedVectorProcess F ω start) τ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[realizedCorrectedVectorProcess F ω start T |
      hτ.measurableSpace] :=
  stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_jointExit
    (martingale_realizedCorrectedVectorProcess_jointNatural F ω start)
    (isStronglyProgressive_realizedCorrectedVectorProcess_jointExit F ω start)
    (continuousWithinAt_realizedCorrectedVectorProcess_Ici_jointExit F ω start)
    hτ hτT


/-- Ordered bounded optional sampling of the actual corrected vector on its
joint natural filtration. Only the later time needs a deterministic bound. -/
theorem stoppedValue_realizedCorrectedVectorProcess_ae_eq_condExp_stoppedValue_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (realizedCorrectedVectorProcess F ω start) σ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      stoppedValue (realizedCorrectedVectorProcess F ω start) τ |
        hσ.measurableSpace] :=
  stoppedValue_ae_eq_condExp_of_le_of_rightContinuous_jointExit
    (martingale_realizedCorrectedVectorProcess_jointNatural F ω start)
    (isStronglyProgressive_realizedCorrectedVectorProcess_jointExit F ω start)
    (continuousWithinAt_realizedCorrectedVectorProcess_Ici_jointExit F ω start)
    hτ hσ hστ hτT

/-- Stopping the actual two-axis corrected vector at any stopping time of its
joint natural filtration gives a martingale on that same raw filtration. The
outer time may be unbounded or `⊤`; no finite-exit hypothesis is hidden here. -/
theorem martingale_stoppedProcess_realizedCorrectedVectorProcess_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ) :
    Martingale (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ)
      (jointCorrectedNaturalFiltration F ω start)
      (independentQuenchedLaw ω start) := by
  classical
  let N := jointCorrectedNaturalFiltration F ω start
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  change Martingale (stoppedProcess V τ) N P
  have hτN : IsStoppingTime N τ := hτ
  have hprog : IsStronglyProgressive N V :=
    isStronglyProgressive_realizedCorrectedVectorProcess_jointExit F ω start
  have hcont : ∀ z t, ContinuousWithinAt (fun t => V t z) (Set.Ici t) t :=
    continuousWithinAt_realizedCorrectedVectorProcess_Ici_jointExit F ω start
  have hstopped_integrable {η : QuenchedSpace → WithTop ℝ≥0}
      (hη : IsStoppingTime N η) {T : ℝ≥0}
      (hηT : ∀ z, η z ≤ (T : WithTop ℝ≥0)) :
      Integrable (stoppedValue V η) P := by
    have hsamp := stoppedValue_realizedCorrectedVectorProcess_ae_eq_condExp_jointExit
      (τ := η) F ω start hη hηT
    exact integrable_condExp.congr hsamp.symm
  have hprocint (u : ℝ≥0) : Integrable (stoppedProcess V τ u) P := by
    change Integrable (stoppedValue V (fun z => min (u : WithTop ℝ≥0) (τ z))) P
    exact hstopped_integrable ((isStoppingTime_const N u).min hτN)
      (fun _ => min_le_left _ _)
  refine ⟨hprog.stronglyAdapted_stoppedProcess hτN, fun s t hst => ?_⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (N.le s) (hprocint t)
  · intro A hA hμA
    exact (hprocint s).integrableOn
  · intro A hA hμA
    let B : Set QuenchedSpace := A ∩ {z | (s : WithTop ℝ≥0) < τ z}
    have hB : MeasurableSet[N s] B := hA.inter (hτN.measurableSet_gt s)
    have hBμ : MeasurableSet B := N.le s B hB
    have hCμ : MeasurableSet (A \ B) := N.le s (A \ B) (hA.diff hB)
    let ξ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
      max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ z))
    let η : QuenchedSpace → WithTop ℝ≥0 := B.piecewise ξ (fun _ => (s : WithTop ℝ≥0))
    have hξ : IsStoppingTime N ξ :=
      (isStoppingTime_const N s).max ((isStoppingTime_const N t).min hτN)
    have hη : IsStoppingTime N η := by
      exact hξ.piecewise_of_le (isStoppingTime_const N s)
        (fun _ => le_max_left _ _) (fun _ => le_rfl) hB
    have hsη : (fun _ => (s : WithTop ℝ≥0)) ≤ η := by
      intro z
      by_cases hz : z ∈ B
      · simp only [η, ξ, Set.piecewise, if_pos hz]
        exact le_max_left _ _
      · simp only [η, Set.piecewise, if_neg hz]
        exact le_rfl
    have hηt : ∀ z, η z ≤ (t : WithTop ℝ≥0) := by
      intro z
      by_cases hz : z ∈ B
      · simp only [η, ξ, Set.piecewise, if_pos hz]
        exact max_le (WithTop.coe_le_coe.mpr hst) (min_le_left _ _)
      · simp only [η, Set.piecewise, if_neg hz]
        exact WithTop.coe_le_coe.mpr hst
    have hsamp := stoppedValue_realizedCorrectedVectorProcess_ae_eq_condExp_stoppedValue_jointExit
      (σ := fun _ => (s : WithTop ℝ≥0)) (τ := η)
      F ω start (isStoppingTime_const N s) hη hsη hηt
    rw [IsStoppingTime.measurableSpace_const, stoppedValue_const] at hsamp
    have hηeq (z : QuenchedSpace) (hz : z ∈ B) :
        η z = min (t : WithTop ℝ≥0) (τ z) := by
      simp only [η, ξ, Set.piecewise, if_pos hz]
      exact max_eq_right (le_min (WithTop.coe_le_coe.mpr hst) (le_of_lt hz.2))
    have hBeq : ∫ z in B, stoppedProcess V τ s z ∂P =
        ∫ z in B, stoppedProcess V τ t z ∂P := by
      calc
        ∫ z in B, stoppedProcess V τ s z ∂P = ∫ z in B, V s z ∂P := by
          apply setIntegral_congr_fun hBμ
          intro z hz
          exact stoppedProcess_eq_of_le (le_of_lt hz.2)
        _ = ∫ z in B, (P[stoppedValue V η | N s]) z ∂P := by
          exact setIntegral_congr_ae hBμ (hsamp.mono fun _ hz _ => hz)
        _ = ∫ z in B, stoppedValue V η z ∂P := by
          exact setIntegral_condExp (N.le s) (hstopped_integrable hη hηt) hB
        _ = ∫ z in B, stoppedProcess V τ t z ∂P := by
          apply setIntegral_congr_fun hBμ
          intro z hz
          rw [stoppedProcess_eq_stoppedValue_apply]
          simp only [stoppedValue, hηeq z hz]
    have hCeq : ∫ z in A \ B, stoppedProcess V τ s z ∂P =
        ∫ z in A \ B, stoppedProcess V τ t z ∂P := by
      apply setIntegral_congr_fun hCμ
      intro z hz
      have hτs : τ z ≤ (s : WithTop ℝ≥0) := by
        by_contra h
        exact hz.2 ⟨hz.1, lt_of_not_ge h⟩
      rw [stoppedProcess_eq_of_ge hτs,
        stoppedProcess_eq_of_ge (hτs.trans (WithTop.coe_le_coe.mpr hst))]
    have hdisj : Disjoint B (A \ B) := disjoint_sdiff_right
    have hsplit : B ∪ (A \ B) = A := union_sdiff_cancel (fun _ hz => hz.1)
    have hUs := setIntegral_union hdisj hCμ
      (hprocint s).integrableOn (hprocint s).integrableOn
    have hUt := setIntegral_union hdisj hCμ
      (hprocint t).integrableOn (hprocint t).integrableOn
    calc
      ∫ z in A, stoppedProcess V τ s z ∂P =
          (∫ z in B, stoppedProcess V τ s z ∂P) +
            ∫ z in A \ B, stoppedProcess V τ s z ∂P := by rw [← hUs, hsplit]
      _ = (∫ z in B, stoppedProcess V τ t z ∂P) +
            ∫ z in A \ B, stoppedProcess V τ t z ∂P := by rw [hBeq, hCeq]
      _ = ∫ z in A, stoppedProcess V τ t z ∂P := by rw [← hUt, hsplit]
  · exact (hprog.stronglyAdapted_stoppedProcess hτN s).aestronglyMeasurable

/-- Sampling a stopped vector at a bounded optional time is sampling the
original vector at the minimum of the two times, including when the outer
stopping time is unbounded. -/
theorem stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    stoppedValue (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ z =
      stoppedValue (realizedCorrectedVectorProcess F ω start)
        (fun z => min (σ z) (τ z)) z := by
  exact stoppedValue_stoppedProcess_apply
    (ne_top_of_le_ne_top WithTop.coe_ne_top (hσT z))

private lemma integrable_terminalFourthMajorant_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    Integrable (continuousCorrectedTerminalFourthMajorant F T)
      (independentQuenchedLaw ω start) := by
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) (independentQuenchedLaw ω start) :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  exact (((hN.const_mul 8).add (integrable_const _)).add (integrable_const _))

private lemma le_two_add_of_pow_four_le_jointExit
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ^ 4 ≤ y) : x ≤ 2 + y := by
  have hy : 0 ≤ y := (pow_nonneg hx 4).trans hxy
  have hsq : x ^ 2 ≤ 1 + x ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hxself : x ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (x - 1 / 2)]
  nlinarith

/-- A family dominated in norm by one integrable real function is uniformly
integrable at exponent one. This is used for complex, not merely real, values. -/
private lemma uniformIntegrable_of_integrable_norm_bound_jointExit
    {ι Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    (f : ι → Ω → E) (g : Ω → ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hg : Integrable g μ)
    (hfg : ∀ j x, ‖f j x‖ ≤ g x) : UniformIntegrable f 1 μ := by
  have hg1 : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg
  have hu : UnifIntegrable (fun _ : ι => g) 1 μ :=
    unifIntegrable_const le_rfl ENNReal.one_ne_top hg1
  refine ⟨hf, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hδbound⟩ := hu hε
    refine ⟨δ, hδ, fun j s hs hμs => ?_⟩
    calc
      eLpNorm (s.indicator (f j)) 1 μ ≤ eLpNorm (s.indicator g) 1 μ := by
        apply eLpNorm_mono
        intro x
        rw [norm_indicator_eq_indicator_norm, norm_indicator_eq_indicator_norm]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx]
          rw [Real.norm_of_nonneg ((norm_nonneg (f j x)).trans (hfg j x))]
          exact hfg j x
        · simp only [Set.indicator_of_notMem hx, le_refl]
      _ ≤ ENNReal.ofReal ε := hδbound j s hs hμs
  · refine ⟨(eLpNorm g 1 μ).toNNReal, fun j => ?_⟩
    calc
      eLpNorm (f j) 1 μ ≤ eLpNorm g 1 μ := by
        apply eLpNorm_mono
        intro x
        rw [Real.norm_of_nonneg ((norm_nonneg (f j x)).trans (hfg j x))]
        exact hfg j x
      _ = (eLpNorm g 1 μ).toNNReal := (ENNReal.coe_toNNReal hg1.2.ne).symm


private lemma integral_terminalFourthMajorant_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    (∫ z, continuousCorrectedTerminalFourthMajorant F T z
      ∂independentQuenchedLaw ω start) = continuousCorrectedFourthMomentBudget F T := by
  let P := independentQuenchedLaw ω start
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) P :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  have hNint : (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4 ∂P) =
      (2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ) := by
    change (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) = _
    rw [independentQuenchedLaw, integral_prod _ hN]
    simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] using
      (integral_realizedCount_fourth T)
  unfold continuousCorrectedTerminalFourthMajorant continuousCorrectedFourthMomentBudget
  calc
    (∫ z, (8 * (realizedCount z.1 T : ℝ) ^ 4 +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4) ∂P) =
        (∫ z : QuenchedSpace, (8 * (realizedCount z.1 T : ℝ) ^ 4 +
          64 * (2 * F.bound) ^ 4) ∂P) +
        ∫ _z : QuenchedSpace, 64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4 ∂P :=
      integral_add ((hN.const_mul 8).add (integrable_const _)) (integrable_const _)
    _ = 8 * (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4 ∂P) +
        (64 * (2 * F.bound) ^ 4 +
          64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4) := by
      rw [integral_add (hN.const_mul 8) (integrable_const _), integral_const_mul,
        integral_const, integral_const]
      simp only [probReal_univ, smul_eq_mul]
      ring
    _ = _ := by rw [hNint]; ring



/-- Bounded optional times of the full two-axis corrected natural filtration. -/
def JointCorrectedNaturalBoundedStoppingTime
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) : Type :=
  { τ : QuenchedSpace → WithTop ℝ≥0 //
    IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ ∧
      ∀ z, τ z ≤ (T : WithTop ℝ≥0) }

/-- Joint optional sampling makes stopped vector values exactly measurable,
not merely AE limits of one-coordinate approximants. -/
theorem aestronglyMeasurable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) :
    AEStronglyMeasurable
      (stoppedValue (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ)
      (independentQuenchedLaw ω start) := by
  let N := jointCorrectedNaturalFiltration F ω start
  have hprog : IsStronglyProgressive N
      (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) :=
    (isStronglyProgressive_realizedCorrectedVectorProcess_jointExit F ω start).stoppedProcess hτ
  have hm : StronglyMeasurable[N T]
      (stoppedValue (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ) :=
    stronglyMeasurable_stoppedValue_of_le hprog hσ hσT
  exact (hm.mono (N.le T)).aestronglyMeasurable

/-- The Euclidean fourth power has the explicit factor-four terminal dominant.
The squared Euclidean norm is exactly the sum of the two squared coordinate
norms; no coordinate independence or cross-term estimate is used. -/
theorem norm_stoppedValue_realizedCorrectedVectorProcess_pow_four_le_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    ‖stoppedValue (realizedCorrectedVectorProcess F ω start) τ z‖ ^ 4 ≤
      4 * continuousCorrectedTerminalFourthMajorant F T z := by
  let V := realizedCorrectedVectorProcess F ω start
  let M := continuousCorrectedTerminalFourthMajorant F T z
  have h0 : ‖stoppedValue V τ z 0‖ ^ 4 ≤ M := by
    change ‖stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        0 F ω start z.2 (t : ℝ)) τ z‖ ^ 4 ≤ M
    exact norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
      0 F ω start hτT z
  have h1 : ‖stoppedValue V τ z 1‖ ^ 4 ≤ M := by
    change ‖stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        1 F ω start z.2 (t : ℝ)) τ z‖ ^ 4 ≤ M
    exact norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
      1 F ω start hτT z
  have hM : 0 ≤ M := by
    unfold M continuousCorrectedTerminalFourthMajorant
    positivity
  rw [show ‖stoppedValue V τ z‖ ^ 4 = (‖stoppedValue V τ z‖ ^ 2) ^ 2 by ring,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  push_cast
  nlinarith [sq_nonneg (‖stoppedValue V τ z 0‖ ^ 2 - ‖stoppedValue V τ z 1‖ ^ 2)]

/-- The same factor-four dominant controls sampling after an arbitrary outer
joint stopping time. -/
theorem norm_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_pow_four_le_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    ‖stoppedValue (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ z‖ ^ 4 ≤
      4 * continuousCorrectedTerminalFourthMajorant F T z := by
  rw [stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit F ω start hσT]
  exact norm_stoppedValue_realizedCorrectedVectorProcess_pow_four_le_jointExit
    F ω start (fun z => (min_le_left (σ z) (τ z)).trans (hσT z)) z

/-- Fourth-power integrability at an arbitrary bounded joint optional
observation of an arbitrarily joint-stopped corrected vector. -/
theorem integrable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_fourth_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) :
    Integrable (fun z => ‖stoppedValue
      (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ z‖ ^ 4)
      (independentQuenchedLaw ω start) := by
  have hmeas :=
    (aestronglyMeasurable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
      F ω start hσ hτ hσT).norm.pow 4
  apply ((integrable_terminalFourthMajorant_jointExit F ω start T).const_mul 4).mono' hmeas
  filter_upwards with z
  simp only [Pi.pow_apply]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  exact norm_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_pow_four_le_jointExit
    F ω start hσT z

/-- The exact explicit vector fourth-moment budget at every bounded joint
optional observation. The factor four comes only from the two-dimensional
Euclidean norm identity. -/
theorem integral_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_fourth_le_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, ‖stoppedValue
      (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ z‖ ^ 4
      ∂independentQuenchedLaw ω start) ≤
        4 * continuousCorrectedFourthMomentBudget F T := by
  calc
    (∫ z, ‖stoppedValue
      (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ z‖ ^ 4
      ∂independentQuenchedLaw ω start) ≤
        ∫ z, 4 * continuousCorrectedTerminalFourthMajorant F T z
          ∂independentQuenchedLaw ω start :=
      integral_mono
        (integrable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_fourth_jointExit
          F ω start hσ hτ hσT)
        ((integrable_terminalFourthMajorant_jointExit F ω start T).const_mul 4)
        (norm_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_pow_four_le_jointExit
          F ω start hσT)
    _ = 4 * continuousCorrectedFourthMomentBudget F T := by
      rw [integral_const_mul, integral_terminalFourthMajorant_jointExit]

/-- Fixed-horizon optional class DL for an arbitrarily joint-stopped corrected
vector. The index consists of every joint-natural stopping time bounded by T. -/
theorem uniformIntegrable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ) (T : ℝ≥0) :
    UniformIntegrable
      (fun (σ : JointCorrectedNaturalBoundedStoppingTime F ω start T)
        (z : QuenchedSpace) => stoppedValue
          (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ.1 z)
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  let f : JointCorrectedNaturalBoundedStoppingTime F ω start T →
      QuenchedSpace → EuclideanSpace ℂ Axis :=
    fun σ => stoppedValue (stoppedProcess V τ) σ.1
  change UniformIntegrable f 1 P
  refine uniformIntegrable_of_integrable_norm_bound_jointExit f
    (fun z => 2 + 4 * continuousCorrectedTerminalFourthMajorant F T z) ?_
    ((integrable_const 2).add
      ((integrable_terminalFourthMajorant_jointExit F ω start T).const_mul 4)) ?_
  · intro σ
    exact aestronglyMeasurable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
      F ω start σ.2.1 hτ σ.2.2
  · intro σ z
    exact le_two_add_of_pow_four_le_jointExit (norm_nonneg _)
      (norm_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_pow_four_le_jointExit
        F ω start σ.2.2 z)

/-- The arbitrary-range joint stopped vector is simultaneously a martingale and
bounded-horizon optional class DL. -/
theorem martingale_stoppedProcess_realizedCorrectedVectorProcess_jointExit_and_classDL
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ) (T : ℝ≥0) :
    Martingale (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ)
      (jointCorrectedNaturalFiltration F ω start)
      (independentQuenchedLaw ω start) ∧
    UniformIntegrable
      (fun (σ : JointCorrectedNaturalBoundedStoppingTime F ω start T)
        (z : QuenchedSpace) => stoppedValue
          (stoppedProcess (realizedCorrectedVectorProcess F ω start) τ) σ.1 z)
      1 (independentQuenchedLaw ω start) :=
  ⟨martingale_stoppedProcess_realizedCorrectedVectorProcess_jointExit F ω start hτ,
    uniformIntegrable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
      F ω start hτ T⟩

/-- Under the explicit reconstruction, stopping the full corrected vector at
the possibly-`⊤` raw first exit gives genuine joint stopped dynamics. -/
theorem martingale_stoppedProcess_realizedCorrectedVectorProcess_rawExit_jointExit
    {a : ℝ} (ha : 0 < a) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v) :
    Martingale (stoppedProcess (realizedCorrectedVectorProcess F ω start)
      (rawFirstExitRealTime a start))
      (jointCorrectedNaturalFiltration F ω start)
      (independentQuenchedLaw ω start) :=
  martingale_stoppedProcess_realizedCorrectedVectorProcess_jointExit F ω start
    (isStoppingTime_rawFirstExitRealTime_jointCorrectedNatural_of_reconstruction
      ha F ω start v h)

/-- Bounded optional sampling at the capped actual raw exit. The value `⊤` is
left unchanged outside the cap; there is no finite-exit assumption. -/
theorem stoppedValue_realizedCorrectedVectorProcess_rawExitCap_ae_eq_condExp_jointExit
    {a : ℝ} (ha : 0 < a) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v) (T : ℝ≥0) :
    let τ := fun z => min (rawFirstExitRealTime a start z) (T : WithTop ℝ≥0)
    stoppedValue (realizedCorrectedVectorProcess F ω start) τ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[realizedCorrectedVectorProcess F ω start T |
      (isStoppingTime_rawFirstExitRealTime_min_const_jointCorrectedNatural_of_reconstruction
        ha F ω start v h T).measurableSpace] := by
  let τ := fun z => min (rawFirstExitRealTime a start z) (T : WithTop ℝ≥0)
  have hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ :=
    isStoppingTime_rawFirstExitRealTime_min_const_jointCorrectedNatural_of_reconstruction
      ha F ω start v h T
  exact stoppedValue_realizedCorrectedVectorProcess_ae_eq_condExp_jointExit
    F ω start hτ (fun z => min_le_right _ _)

/-- Bounded-horizon optional class DL for the actual vector stopped at the raw
first exit, with the reconstruction assumptions displayed. -/
theorem uniformIntegrable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_rawExit_jointExit
    {a : ℝ} (ha : 0 < a) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v) (T : ℝ≥0) :
    UniformIntegrable
      (fun (σ : JointCorrectedNaturalBoundedStoppingTime F ω start T)
        (z : QuenchedSpace) => stoppedValue
          (stoppedProcess (realizedCorrectedVectorProcess F ω start)
            (rawFirstExitRealTime a start)) σ.1 z)
      1 (independentQuenchedLaw ω start) :=
  uniformIntegrable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit
    F ω start
    (isStoppingTime_rawFirstExitRealTime_jointCorrectedNatural_of_reconstruction
      ha F ω start v h) T

end

end SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped
