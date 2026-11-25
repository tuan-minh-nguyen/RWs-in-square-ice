/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The generic dyadic optional-limit mechanism is a native re-elaboration of the
verified baseline `CorrectedNaturalFittedOptionalRightContinuous` at commit
8ad873dff9ed37980903a9f4cabece726ad2a4ba.  That baseline records TauCeti PR
36784 at commit 85cb88f567651e41d29f2ac3100d1b3d7ed92b58 (Apache 2.0).
The common-event representative criterion and its transport are new.
-/
import SquareIce.Probability.CorrectedNaturalFittedOptionalRightContinuous

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Common-event right versions of the projected current/residue

The canonical conditional-expectation projection need not be modified when an
explicit adapted right-continuous representative is supplied together with a
single almost-sure event on which it agrees with the canonical projection at
**all** times.  This common-event (indistinguishability) premise, not a
separate fixed-time AE equality for each time, is what controls arbitrary
optional times.

No representative is constructed here and no cadlag modification is asserted.
The canonical representative recovers the previous pointwise criterion.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedResidueVersion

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
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalRightContinuous
open SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped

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


/-- An adapted right-continuous representative of the complete projected
current/unfinished residue. The last field is one common all-time event, not
merely a separately selected AE representative at every deterministic time. -/
structure ProjectedResidueRightVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) where
  representative : ℝ≥0 → QuenchedSpace → ℝ
  stronglyAdapted : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
    representative
  rightContinuous : ∀ z t, ContinuousWithinAt
    (fun u => representative u z) (Set.Ici t) t
  indistinguishable : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
    representative t z = jointNaturalCurrentResidueProjection i F ω start t z

/-- In particular, a common-event version is a fixed-time AE representative of
the canonical conditional expectation. The converse implication is false in
general and is not asserted. -/
theorem ae_eq_jointProjection_of_common
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (v : ProjectedResidueRightVersion i F ω start) (t : ℝ≥0) :
    v.representative t =ᵐ[independentQuenchedLaw ω start]
      jointNaturalCurrentResidueProjection i F ω start t :=
  v.indistinguishable.mono fun _ hz => hz t

/-- The previous pointwise hypothesis is the canonical special case of the
common-event criterion. -/
noncomputable def canonicalProjectedResidueRightVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hPcont : ∀ z t, ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t) :
    ProjectedResidueRightVersion i F ω start where
  representative := jointNaturalCurrentResidueProjection i F ω start
  stronglyAdapted _ := stronglyMeasurable_condExp
  rightContinuous := hPcont
  indistinguishable := Filter.Eventually.of_forall fun _ _ => rfl

/-- The square formed with an explicitly supplied projected-residue version. -/
noncomputable def fittedCompensatedSquareProcessWithVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A R : ℝ≥0 → QuenchedSpace → ℝ) (t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  Complex.normSq (realizedCorrectedVectorProcess F ω start t z i) - A t z - R t z

/-- At each fixed time the supplied-version square agrees AE with the original
square. This separate family of identities is not what justifies arbitrary
optional transport; the common all-time event is used for that step below. -/
theorem fittedCompensatedSquareProcessWithVersion_ae_eq
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (A : ℝ≥0 → QuenchedSpace → ℝ) (v : ProjectedResidueRightVersion i F ω start)
    (t : ℝ≥0) :
    fittedCompensatedSquareProcessWithVersion i F ω start A v.representative t =ᵐ[
      independentQuenchedLaw ω start]
      fittedCompensatedSquareProcess i F ω start A t := by
  filter_upwards [v.indistinguishable] with z hz
  simp only [fittedCompensatedSquareProcessWithVersion, fittedCompensatedSquareProcess]
  rw [hz t]

private lemma stronglyAdapted_fittedCompensatedSquareProcessWithVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (v : ProjectedResidueRightVersion i F ω start) :
    StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fittedCompensatedSquareProcessWithVersion i F ω start A v.representative) := by
  intro t
  apply StronglyMeasurable.sub
  · apply StronglyMeasurable.sub
    · have h := (isStronglyProgressive_realizedCorrectedVectorProcess_jointExit
        F ω start).stronglyAdapted t
      exact Complex.continuous_normSq.comp_stronglyMeasurable
        ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.comp_stronglyMeasurable h)
    · exact (hApred.stronglyAdapted t).mono
        (correctedPastSigma_le_jointCorrectedPastSigma i F ω start t)
  · exact v.stronglyAdapted t

/-- The supplied-version square is a martingale under exactly the original
occupation hypotheses. Fixed-time AE congruence is sufficient for this
finite-arity property. -/
theorem martingale_fittedCompensatedSquareProcessWithVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (v : ProjectedResidueRightVersion i F ω start) :
    Martingale (fittedCompensatedSquareProcessWithVersion
      i F ω start A v.representative) (jointCorrectedNaturalFiltration F ω start)
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hK : Martingale (fittedCompensatedSquareProcess i F ω start A) N P :=
    (martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion).2.2
  exact hK.congr (stronglyAdapted_fittedCompensatedSquareProcessWithVersion
    i F ω start A hApred v) fun t =>
      (fittedCompensatedSquareProcessWithVersion_ae_eq A v t).symm

private lemma continuousWithinAt_fittedCompensatedSquareProcessWithVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start) (z : QuenchedSpace) (t : ℝ≥0) :
    ContinuousWithinAt (fun u => fittedCompensatedSquareProcessWithVersion
      i F ω start A v.representative u z) (Set.Ici t) t := by
  have hX := continuousWithinAt_normSq_realizedCorrectedVectorCoordinate_Ici
    i F ω start z t
  exact (hX.sub (hAcont z t)).sub (v.rightContinuous z t)

/-- Arbitrary bounded optional sampling of the supplied-version square. -/
theorem stoppedValue_fittedCompensatedSquareProcessWithVersion_ae_eq_condExp_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (fittedCompensatedSquareProcessWithVersion
      i F ω start A v.representative) τ =ᵐ[independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      fittedCompensatedSquareProcessWithVersion i F ω start A v.representative T |
        hτ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let M := fittedCompensatedSquareProcessWithVersion i F ω start A v.representative
  let _ : IsProbabilityMeasure P := inferInstance
  have hM : Martingale M N P :=
    martingale_fittedCompensatedSquareProcessWithVersion i F ω start A hApred hAversion v
  have hMcont : ∀ z t, ContinuousWithinAt (fun u => M u z) (Set.Ici t) t :=
    continuousWithinAt_fittedCompensatedSquareProcessWithVersion i F ω start A hAcont v
  have hMprog : IsStronglyProgressive N M :=
    stronglyProgressive_of_stronglyAdapted_of_rightContinuous_fitted
      hM.stronglyAdapted hMcont
  exact stoppedValue_ae_eq_condExp_of_le_const_of_rightContinuous_fitted
    hM hMprog hMcont hτ hτT

/-- **Common-event criterion for the original square.** An adapted
right-continuous representative that agrees with the canonical projection on
one common all-time AE event gives arbitrary bounded optional sampling of the
original, unmodified compensated square. -/
theorem stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_commonVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      fittedCompensatedSquareProcess i F ω start A T | hτ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  let M := fittedCompensatedSquareProcessWithVersion i F ω start A v.representative
  let K := fittedCompensatedSquareProcess i F ω start A
  have hstop : stoppedValue M τ =ᵐ[P] stoppedValue K τ := by
    filter_upwards [v.indistinguishable] with z hz
    simp only [stoppedValue, M, K, fittedCompensatedSquareProcessWithVersion,
      fittedCompensatedSquareProcess]
    rw [hz (τ z).untopA]
  have hopt := stoppedValue_fittedCompensatedSquareProcessWithVersion_ae_eq_condExp_arbitrary
    i F ω start A hApred hAversion hAcont v hτ hτT
  have hterm : P[M T | hτ.measurableSpace] =ᵐ[P] P[K T | hτ.measurableSpace] :=
    condExp_congr_ae (fittedCompensatedSquareProcessWithVersion_ae_eq A v T)
  exact hstop.symm.trans (hopt.trans hterm)

/-- Ordered arbitrary bounded optional sampling under the same common-event
criterion. -/
theorem stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_stoppedValue_arbitrary_of_commonVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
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
  let _ : IsProbabilityMeasure P := inferInstance
  have heq := stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_commonVersion
    i F ω start A hApred hAversion hAcont v hτ hτT
  exact (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_commonVersion
    i F ω start A hApred hAversion hAcont v hσ
      (fun z => (hστ z).trans (hτT z))).trans
    ((condExp_condExp_of_le (hσ.measurableSpace_mono hτ hστ)
      hτ.measurableSpace_le).symm.trans (condExp_congr_ae heq).symm)

/-- Arbitrary bounded optional values of the original square are integrable
under the common-event criterion. -/
theorem integrable_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_commonVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    Integrable (stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ)
      (independentQuenchedLaw ω start) :=
  integrable_condExp.congr
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_commonVersion
      i F ω start A hApred hAversion hAcont v hτ hτT).symm

/-- Fixed-horizon UI over all jointly optional times, without requiring the
canonical projection to be right-continuous off the common event. -/
theorem uniformIntegrable_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_commonVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start) (T : ℝ≥0) :
    UniformIntegrable
      (fun (τ : JointCorrectedNaturalBoundedStoppingTime F ω start T)
        (z : QuenchedSpace) =>
          stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ.1 z)
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let _ : IsProbabilityMeasure P := inferInstance
  have hKint : Integrable (K T) P :=
    (martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion).2.1 T
  have hui : UniformIntegrable
      (fun (τ : JointCorrectedNaturalBoundedStoppingTime F ω start T) =>
        P[K T | τ.2.1.measurableSpace]) 1 P :=
    hKint.uniformIntegrable_condExp (fun τ => τ.2.1.measurableSpace_le)
  exact hui.ae_eq fun τ =>
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_commonVersion
      i F ω start A hApred hAversion hAcont v τ.2.1 τ.2.2).symm

/-- Exact terminal-mean preservation at an arbitrary bounded optional time. -/
theorem integral_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_commonVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ z
      ∂independentQuenchedLaw ω start) =
    ∫ z, fittedCompensatedSquareProcess i F ω start A T z
      ∂independentQuenchedLaw ω start := by
  rw [integral_congr_ae
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_commonVersion
      i F ω start A hApred hAversion hAcont v hτ hτT)]
  exact integral_condExp hτ.measurableSpace_le

/-- **Explicit null-completion construction.** If every ambient null set is
visible in every joint natural past, and one common AE event gives
right-continuity of the canonical projection at all times, we may set the
representative to zero on the exceptional set. The null-completion premise
makes this indicator strongly adapted; the common event makes it
indistinguishable from the canonical projection. -/
noncomputable def projectedResidueRightVersion_of_nullCompletion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hnull : ∀ (t : ℝ≥0) (B : Set QuenchedSpace),
      independentQuenchedLaw ω start B = 0 →
        MeasurableSet[jointCorrectedNaturalFiltration F ω start t] B)
    (hPcont : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      ContinuousWithinAt
        (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t) :
    ProjectedResidueRightVersion i F ω start := by
  let G : Set QuenchedSpace := {z | ∀ t, ContinuousWithinAt
    (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t}
  let R : ℝ≥0 → QuenchedSpace → ℝ := fun t =>
    G.indicator (jointNaturalCurrentResidueProjection i F ω start t)
  have hGnull : independentQuenchedLaw ω start Gᶜ = 0 := by
    exact mem_ae_iff.mp hPcont
  have hGmeas (t : ℝ≥0) : MeasurableSet[jointCorrectedNaturalFiltration F ω start t] G := by
    have hc := hnull t Gᶜ hGnull
    simpa only [compl_compl] using hc.compl
  have hRadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start) R := by
    intro t
    exact stronglyMeasurable_condExp.indicator (hGmeas t)
  have hRcont : ∀ z t, ContinuousWithinAt (fun u => R u z) (Set.Ici t) t := by
    intro z t
    by_cases hz : z ∈ G
    · simpa only [R, Set.indicator_of_mem hz] using hz t
    · have hfun : (fun u => R u z) = fun _ => (0 : ℝ) := by
        funext u
        simp [R, hz]
      rw [hfun]
      exact continuousWithinAt_const
  have hRind : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      R t z = jointNaturalCurrentResidueProjection i F ω start t z := by
    filter_upwards [hPcont] with z hz
    have hzG : z ∈ G := hz
    intro t
    simp only [R, Set.indicator_of_mem hzG]
  exact ⟨R, hRadapt, hRcont, hRind⟩

/-- Arbitrary bounded optional sampling now follows from common all-time AE
right-continuity plus visibility of null sets in each natural past, rather
than every-path right-continuity of the canonical projection. -/
theorem stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_ae_rightContinuous
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (hnull : ∀ (t : ℝ≥0) (B : Set QuenchedSpace),
      independentQuenchedLaw ω start B = 0 →
        MeasurableSet[jointCorrectedNaturalFiltration F ω start t] B)
    (hPcont : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      ContinuousWithinAt
        (fun u => jointNaturalCurrentResidueProjection i F ω start u z) (Set.Ici t) t)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      fittedCompensatedSquareProcess i F ω start A T | hτ.measurableSpace] := by
  exact stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_commonVersion
    i F ω start A hApred hAversion hAcont
    (projectedResidueRightVersion_of_nullCompletion i F ω start hnull hPcont) hτ hτT

/-- On an explicitly supplied null set `B`, replace the actual projection by
an isolated time spike at `r`. The definition retains the canonical
conditional expectation everywhere off the null set, but intentionally is not
right-continuous on `B`. -/
noncomputable def projectedResidueNullSpike
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (B : Set QuenchedSpace) (r : ℝ≥0) (t : ℝ≥0) : QuenchedSpace → ℝ := by
  classical
  exact B.piecewise (fun _ => if t = r then 1 else 0)
    (jointNaturalCurrentResidueProjection i F ω start t)

/-- Null visibility in each joint natural past is exactly what makes the
explicit null-set spike a strongly adapted conditional-expectation
representative. -/
theorem stronglyAdapted_projectedResidueNullSpike
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (B : Set QuenchedSpace) (r : ℝ≥0)
    (hnull : ∀ (t : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[jointCorrectedNaturalFiltration F ω start t] A)
    (hB : independentQuenchedLaw ω start B = 0) :
    StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (projectedResidueNullSpike i F ω start B r) := by
  intro t
  exact StronglyMeasurable.piecewise (hnull t B hB)
    stronglyMeasurable_const stronglyMeasurable_condExp

private lemma ae_not_mem_of_null_spike
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Set Ω} (hB : μ B = 0) :
    ∀ᵐ z ∂μ, z ∉ B := by
  refine mem_ae_iff.mpr ?_
  have hs : {z | z ∉ B}ᶜ = B := by ext z; simp
  change μ {z | z ∉ B}ᶜ = 0
  rw [hs]
  exact hB

/-- The spike agrees with the actual projection on one common all-time AE
event, not only at each separately selected deterministic time. -/
theorem projectedResidueNullSpike_common_ae
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (B : Set QuenchedSpace) (r : ℝ≥0)
    (hB : independentQuenchedLaw ω start B = 0) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      projectedResidueNullSpike i F ω start B r t z =
        jointNaturalCurrentResidueProjection i F ω start t z := by
  filter_upwards [ae_not_mem_of_null_spike hB] with z hz
  intro t
  simp [projectedResidueNullSpike, hz]

/-- Fixed-time AE equality to the actual projection also gives integrability
of every spike representative. -/
theorem integrable_projectedResidueNullSpike
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (B : Set QuenchedSpace) (r : ℝ≥0)
    (hB : independentQuenchedLaw ω start B = 0) (t : ℝ≥0) :
    Integrable (projectedResidueNullSpike i F ω start B r t)
      (independentQuenchedLaw ω start) := by
  have heq := (projectedResidueNullSpike_common_ae i F ω start B r hB).mono
    (fun _ hz => hz t)
  have hp : Integrable (jointNaturalCurrentResidueProjection i F ω start t)
      (independentQuenchedLaw ω start) := integrable_condExp
  apply hp.congr
  filter_upwards [heq] with z hz
  exact hz.symm

/-- On every path in the null set, the representative has value one at `r`
and zero immediately to its right. Hence it is not right-continuous at `r`. -/
theorem not_continuousWithinAt_projectedResidueNullSpike
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (B : Set QuenchedSpace) (r : ℝ≥0) {z : QuenchedSpace} (hz : z ∈ B) :
    ¬ ContinuousWithinAt (fun u => projectedResidueNullSpike i F ω start B r u z)
      (Set.Ici r) r := by
  intro h
  have hright : Tendsto (fun u => projectedResidueNullSpike i F ω start B r u z)
      (𝓝[>] r) (𝓝 1) := by
    have hh := h.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hval : projectedResidueNullSpike i F ω start B r r z = 1 := by
      simp [projectedResidueNullSpike, hz]
    rwa [hval] at hh
  have heq : (fun u => projectedResidueNullSpike i F ω start B r u z) =ᶠ[𝓝[>] r]
      (fun _ : ℝ≥0 => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change r < u at hu
    simp [projectedResidueNullSpike, hz, ne_of_gt hu]
  have hzero : Tendsto (fun u => projectedResidueNullSpike i F ω start B r u z)
      (𝓝[>] r) (𝓝 0) := (tendsto_congr' heq).2 tendsto_const_nhds
  have heq10 := tendsto_nhds_unique hright hzero
  norm_num at heq10

end

end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedResidueVersion
