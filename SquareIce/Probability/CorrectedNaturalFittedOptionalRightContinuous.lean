/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The dyadic-ceiling argument is a native specialization of the verified
baseline `ContinuousCorrectedNaturalArbitraryOptionalSampling`, which records
TauCeti PR 36784 at commit 85cb88f567651e41d29f2ac3100d1b3d7ed92b58
(Apache 2.0). The exact projected-residue criterion and its application to
the complete fitted compensated square are new.
-/
import SquareIce.Probability.CorrectedNaturalFittedOptionalCountable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Metrizable.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The exact right-continuity gap for optional sampling of the fitted square

The vector square and a continuous occupation version are already
right-continuous. Consequently the complete fitted compensated square is
right-continuous **if and only if** its entire joint-natural current/residue
projection is. Under that single additional path condition, capped dyadic
ceilings give bounded optional sampling at arbitrary joint stopping times.
Countability of the range is not assumed.

This is a conditional regularity refinement, not a construction of a cadlag
modification. It does not prove regularity of the projected residue, right
continuity of the natural filtration, unbounded sampling, or all-time UI.
The current and unfinished correction and the occupation term remain intact.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalRightContinuous

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalCountable
open SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped

/-- The squared corrected coordinate has the same pointwise right limits as
has the actual cadlag corrected vector. -/
theorem continuousWithinAt_normSq_realizedCorrectedVectorCoordinate_Ici
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (t : ℝ≥0) :
    ContinuousWithinAt
      (fun s : ℝ≥0 => Complex.normSq (realizedCorrectedVectorProcess F ω start s z i))
      (Set.Ici t) t := by
  have hv := continuousWithinAt_realizedCorrectedVectorProcess_Ici_jointExit
    F ω start z t
  have hi := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.continuousAt.comp_continuousWithinAt hv
  exact Complex.continuous_normSq.continuousAt.comp_continuousWithinAt hi

/-- **Exact regularity obstruction.** Once the occupation path is
right-continuous, right-continuity of the full compensated square at a path
and time is equivalent to right-continuity of the whole projected
current/unfinished residue there. -/
theorem continuousWithinAt_fittedCompensatedSquareProcess_iff_projection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ) (z : QuenchedSpace) (t : ℝ≥0)
    (hA : ContinuousWithinAt (fun u => A u z) (Set.Ici t) t) :
    ContinuousWithinAt
      (fun u => fittedCompensatedSquareProcess i F ω start A u z) (Set.Ici t) t ↔
    ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t := by
  let X : ℝ≥0 → ℝ := fun u =>
    Complex.normSq (realizedCorrectedVectorProcess F ω start u z i)
  let P : ℝ≥0 → ℝ := fun u => jointNaturalCurrentResidueProjection i F ω start u z
  let K : ℝ≥0 → ℝ := fun u => fittedCompensatedSquareProcess i F ω start A u z
  have hX : ContinuousWithinAt X (Set.Ici t) t :=
    continuousWithinAt_normSq_realizedCorrectedVectorCoordinate_Ici i F ω start z t
  change ContinuousWithinAt K (Set.Ici t) t ↔ ContinuousWithinAt P (Set.Ici t) t
  constructor
  · intro hK
    have hP : P = fun u => (X u - A u z) - K u := by
      funext u
      simp only [X, K, P, fittedCompensatedSquareProcess]
      ring
    rw [hP]
    exact (hX.sub hA).sub hK
  · intro hP
    exact (hX.sub hA).sub hP

private theorem stronglyMeasurable_uncurry_of_countable_range_fitted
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

private theorem measurable_dyadicCeiling_fitted (n : ℕ) : Measurable (dyadicCeiling n) := by
  apply Measurable.subtype_mk
  have ht : Measurable (fun t : ℝ≥0 => (2 ^ n : ℝ) * (t : ℝ)) :=
    measurable_const.mul NNReal.continuous_coe.measurable
  exact ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp ht.nat_ceil).div_const _

private theorem stronglyProgressive_of_stronglyAdapted_of_rightContinuous_fitted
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
    measurable_const.min ((measurable_dyadicCeiling_fitted n).comp measurable_subtype_coe)
  have hgc (n : ℕ) : (Set.range (g n)).Countable := by
    refine ((countable_range_dyadicCeiling n).image (min s)).mono ?_
    rintro q ⟨t, rfl⟩
    exact ⟨dyadicCeiling n t.1, ⟨t.1, rfl⟩, rfl⟩
  have hstep (n : ℕ) :
      StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ s)]
        (fun p : Set.Iic s × Ω => u (g n p.1) p.2) := by
    apply stronglyMeasurable_uncurry_of_countable_range_fitted (mΩ := ℱ s) (g n) (hgm n) (hgc n)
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
    · exact Eventually.of_forall fun n => le_min hps (le_dyadicCeiling n p.1)
  exact (hcont p.2 p.1).tendsto.comp ht

private theorem tendsto_stoppedValue_of_tendsto_of_le_fitted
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

private theorem tendsto_stoppedProcess_withTopDyadicCeiling_fitted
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
  exact tendsto_stoppedValue_of_tendsto_of_le_fitted X
    (σ := fun n z => min (T : WithTop ℝ≥0) (withTopDyadicCeiling n (τ z)))
    (τ := fun z => min (T : WithTop ℝ≥0) (τ z)) (z := z) hfinite hmin
    (Eventually.of_forall fun n =>
      min_le_min_left _ (le_withTopDyadicCeiling hτT n)) (hX _)

private theorem memLp_one_and_tendsto_eLpNorm_stoppedProcess_withTopDyadicCeiling_fitted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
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
  have hTint : Integrable (M T) μ := hM.integrable T
  have hui0 : UniformIntegrable (fun n => μ[M T | (hρ n).measurableSpace]) 1 μ :=
    hTint.uniformIntegrable_condExp (fun n => (hρ n).measurableSpace_le)
  have hui : UniformIntegrable
      (fun n => stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T) 1 μ :=
    hui0.ae_eq fun n => (hsamp n).symm
  have hlim : ∀ᵐ z ∂μ, Tendsto
      (fun n => stoppedProcess M (fun z => withTopDyadicCeiling n (τ z)) T z)
      atTop (𝓝 (stoppedProcess M τ T z)) :=
    ae_of_all _ fun z => tendsto_stoppedProcess_withTopDyadicCeiling_fitted M τ T z
      (hτT z) (hcont z)
  have hmem := hui.memLp_of_ae_tendsto hlim
  refine ⟨hmem, tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => hui.aestronglyMeasurable n) hmem hui.2.1 hlim⟩

private theorem stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_fitted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hM : Martingale M ℱ μ) (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ z t, ContinuousWithinAt (fun t => M t z) (Set.Ici t) t)
    (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue M τ =ᵐ[μ] μ[M T | hτ.measurableSpace] := by
  have hresult := memLp_one_and_tendsto_eLpNorm_stoppedProcess_withTopDyadicCeiling_fitted
    hM hcont hτ T hτT
  have hstop : stoppedProcess M τ T = stoppedValue M τ := by
    ext z
    simp only [stoppedProcess_eq_stoppedValue_apply, stoppedValue, min_eq_right (hτT z)]
  have hint : Integrable (stoppedValue M τ) μ := by
    rw [← hstop]
    exact memLp_one_iff_integrable.mp hresult.1
  have hm : StronglyMeasurable[hτ.measurableSpace] (stoppedValue M τ) := by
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

/-- The actual optional-limit computation for the complete fitted square.
Only right-continuity of the projected residue is added to the continuous
occupation path; no countability of `τ` is required. -/
theorem memLp_one_and_tendsto_eLpNorm_stoppedProcess_fittedCompensatedSquare_dyadic
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (hPcont : ∀ z t, ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (T : ℝ≥0) (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    MemLp (stoppedProcess (fittedCompensatedSquareProcess i F ω start A) τ T) 1
      (independentQuenchedLaw ω start) ∧
    Tendsto (fun n => eLpNorm
      (stoppedProcess (fittedCompensatedSquareProcess i F ω start A)
        (fun z => withTopDyadicCeiling n (τ z)) T -
       stoppedProcess (fittedCompensatedSquareProcess i F ω start A) τ T) 1
      (independentQuenchedLaw ω start)) atTop (𝓝 0) := by
  have hK := (martingale_fittedCompensatedSquareProcess
    i F ω start A hApred hAversion).2.2
  have hKcont : ∀ z t, ContinuousWithinAt
      (fun u => fittedCompensatedSquareProcess i F ω start A u z) (Set.Ici t) t :=
    fun z t => (continuousWithinAt_fittedCompensatedSquareProcess_iff_projection
      i F ω start A z t (hAcont z t)).2 (hPcont z t)
  exact memLp_one_and_tendsto_eLpNorm_stoppedProcess_withTopDyadicCeiling_fitted
    hK hKcont hτ T hτT

/-- Arbitrary-range bounded optional sampling of the entire fitted square,
conditional on exactly the projected-residue right-continuity identified
above. -/
theorem stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_rightContinuous
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (hPcont : ∀ z t, ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      fittedCompensatedSquareProcess i F ω start A T | hτ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let _ : IsProbabilityMeasure P := inferInstance
  have hK : Martingale K N P :=
    (martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion).2.2
  have hKcont : ∀ z t, ContinuousWithinAt (fun u => K u z) (Set.Ici t) t :=
    fun z t => (continuousWithinAt_fittedCompensatedSquareProcess_iff_projection
      i F ω start A z t (hAcont z t)).2 (hPcont z t)
  have hKprog : IsStronglyProgressive N K :=
    stronglyProgressive_of_stronglyAdapted_of_rightContinuous_fitted hK.stronglyAdapted hKcont
  exact stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_fitted
    hK hKprog hKcont hτ hτT

/-- Ordered arbitrary-range bounded optional sampling. Only the later time
needs the deterministic horizon. -/
theorem stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_stoppedValue_arbitrary_of_rightContinuous
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (hPcont : ∀ z t, ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (fittedCompensatedSquareProcess i F ω start A) σ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ |
        hσ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let _ : IsProbabilityMeasure P := inferInstance
  have hK : Martingale K N P :=
    (martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion).2.2
  have hKcont : ∀ z t, ContinuousWithinAt (fun u => K u z) (Set.Ici t) t :=
    fun z t => (continuousWithinAt_fittedCompensatedSquareProcess_iff_projection
      i F ω start A z t (hAcont z t)).2 (hPcont z t)
  have hKprog : IsStronglyProgressive N K :=
    stronglyProgressive_of_stronglyAdapted_of_rightContinuous_fitted hK.stronglyAdapted hKcont
  have heq := stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_fitted
    hK hKprog hKcont hτ hτT
  exact (stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_fitted
    hK hKprog hKcont hσ (fun z => (hστ z).trans (hτT z))).trans
      ((condExp_condExp_of_le (hσ.measurableSpace_mono hτ hστ)
        hτ.measurableSpace_le).symm.trans (condExp_congr_ae heq).symm)

/-- Arbitrary bounded optional values are integrable, with the complete
correction still present. -/
theorem integrable_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_rightContinuous
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (hPcont : ∀ z t, ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    Integrable (stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ)
      (independentQuenchedLaw ω start) :=
  integrable_condExp.congr
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_rightContinuous
      i F ω start A hApred hAversion hAcont hPcont hτ hτT).symm

/-- The full bounded arbitrary-optional family is UI at exponent one on each
fixed horizon. This is a corollary of arbitrary optional sampling, not a
substitute for the missing path regularity. -/
theorem uniformIntegrable_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_rightContinuous
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (hPcont : ∀ z t, ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t)
    (T : ℝ≥0) :
    UniformIntegrable
      (fun (τ : JointCorrectedNaturalBoundedStoppingTime F ω start T)
        (z : QuenchedSpace) =>
          stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ.1 z)
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let _ : IsProbabilityMeasure P := inferInstance
  have hKint : Integrable (K T) P :=
    (martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion).2.1 T
  have hui : UniformIntegrable
      (fun (τ : JointCorrectedNaturalBoundedStoppingTime F ω start T) =>
        P[K T | τ.2.1.measurableSpace]) 1 P :=
    hKint.uniformIntegrable_condExp (fun τ => τ.2.1.measurableSpace_le)
  exact hui.ae_eq fun τ =>
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_rightContinuous
      i F ω start A hApred hAversion hAcont hPcont τ.2.1 τ.2.2).symm

/-- Arbitrary bounded optional sampling preserves the exact terminal mean. -/
theorem integral_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_rightContinuous
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (hPcont : ∀ z t, ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ z
      ∂independentQuenchedLaw ω start) =
    ∫ z, fittedCompensatedSquareProcess i F ω start A T z
      ∂independentQuenchedLaw ω start := by
  rw [integral_congr_ae
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_rightContinuous
      i F ω start A hApred hAversion hAcont hPcont hτ hτT)]
  exact integral_condExp hτ.measurableSpace_le

end

end SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalRightContinuous
