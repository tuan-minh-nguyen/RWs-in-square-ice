/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

The private generic stopped-value convergence lemma is adapted from TauCeti
PR32193 at 94ac3a4f16f080d638dee2403b3e347e22939c61. The native càdlàg,
bounded-natural-time and moment/UI arguments below are new SquareIce code.
-/
import SquareIce.Probability.CorrectedNaturalDyadicCeiling
import SquareIce.Probability.ContinuousCorrectedFiniteFamilyFourth

/-!
# Moment budgets at arbitrary bounded corrected-natural optional times

Dyadic ceilings reduce stopped-value measurability to the existing
countable-range optional-sampling interface. Right continuity of the actual
continuous corrected càdlàg path identifies the pointwise limit. The common
terminal realized-Poisson/corrector/occupied-drift majorant then gives fourth
and second moment budgets and uniform integrability at every pointwise bounded
optional time, not merely at countable-range times.

These are moment and measurability statements only. No conditional expectation
identity, stopped martingale, unbounded-time, class-DL, maximal-path or tightness
statement is made. The unfinished-current correction remains in the sampled
process throughout.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

/-- Bounded optional times of the actual corrected natural filtration, with no
countable-range restriction. The bound is deliberately pointwise. -/
def CorrectedNaturalBoundedStoppingTime
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) : Type :=
  { τ : QuenchedSpace → WithTop ℝ≥0 //
    IsStoppingTime (correctedNaturalFiltration i F ω start) τ ∧
      ∀ z, τ z ≤ (T : WithTop ℝ≥0) }

/-- Right-continuous stopped values converge along random times tending from
above to a finite random time. Adapted from TauCeti PR32193; only the
`WithTop.untopA` finite-value convention is used. -/
private theorem tendsto_stoppedValue_of_tendsto_from_above
    {α Ω E : Type*} [TopologicalSpace E]
    (X : ℝ≥0 → Ω → E) {l : Filter α} {σ : α → Ω → WithTop ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hτ : τ ω ≠ ⊤)
    (hσ : Tendsto (fun a => σ a ω) l (𝓝 (τ ω)))
    (hle : ∀ᶠ a in l, τ ω ≤ σ a ω)
    (hX : ContinuousWithinAt (fun t => X t ω) (Ici (τ ω).untopA) (τ ω).untopA) :
    Tendsto (fun a => stoppedValue X (σ a) ω) l (𝓝 (stoppedValue X τ ω)) := by
  have h : Tendsto (fun a => (σ a ω).untopA) l (𝓝[≥] (τ ω).untopA) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(WithTop.tendsto_untopA hτ).comp hσ, ?_⟩
    filter_upwards [hσ.eventually (eventually_ne_nhds hτ), hle] with a ha hle
    exact WithTop.untopA_mono ha hle
  simpa only [stoppedValue, Function.comp_def] using hX.tendsto.comp h

/-- The actual corrected càdlàg path, including the unfinished-current term,
has convergent stopped values along its packaged dyadic ceilings. -/
theorem tendsto_stoppedValue_realizedContinuousCorrectedProcess_dyadicCeiling
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    Tendsto (fun n => stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ))
      (correctedNaturalDyadicCeiling i F ω start hτ hτT n).1 z)
      atTop (𝓝 (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z)) := by
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let Y : ℝ → ℂ := fun t =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 t
  have hfinite : τ z ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT z)
  have hright : ContinuousWithinAt Y (Ici (((τ z).untopA : ℝ≥0) : ℝ))
      (((τ z).untopA : ℝ≥0) : ℝ) := by
    have hIoi := (isCadlagPath_continuousCorrectedProcess
      (realizedJumpClock z.1) i F ω start z.2).1 (((τ z).untopA : ℝ≥0) : ℝ)
    have hset : Ici (((τ z).untopA : ℝ≥0) : ℝ) =
        insert ((((τ z).untopA : ℝ≥0) : ℝ))
          (Ioi (((τ z).untopA : ℝ≥0) : ℝ)) := by
      ext t
      simp [le_iff_lt_or_eq, eq_comm]
    rw [hset, continuousWithinAt_insert]
    exact hIoi
  have hX : ContinuousWithinAt (fun t => X t z) (Ici (τ z).untopA) (τ z).untopA := by
    apply hright.comp NNReal.continuous_coe.continuousAt.continuousWithinAt
    intro t ht
    exact_mod_cast ht
  exact tendsto_stoppedValue_of_tendsto_from_above X hfinite
    (tendsto_correctedNaturalDyadicCeiling i F ω start hτ hτT z)
    (Eventually.of_forall fun n => le_correctedNaturalDyadicCeiling
      i F ω start hτ hτT n z) hX

/-- A stopped value at an arbitrary pointwise bounded natural optional time is
almost-everywhere strongly measurable. Countable-range measurability is used
only for its dyadic ceilings. -/
theorem aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    AEStronglyMeasurable (stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let σ : ℕ → CorrectedNaturalCountableStoppingTime i F ω start (T + 1) :=
    fun n => correctedNaturalDyadicCeiling i F ω start hτ hτT n
  change AEStronglyMeasurable (stoppedValue X τ) P
  apply aestronglyMeasurable_of_tendsto_ae (μ := P)
    (f := fun n => stoppedValue X (σ n).1) (g := stoppedValue X τ) atTop
  · intro n
    exact (memLp_stoppedValue_realizedContinuousCorrectedProcess_two
      (τ := (σ n).1) (T := T + 1) i F ω start
      (σ n).2.1 (σ n).2.2.1 (σ n).2.2.2).aestronglyMeasurable
  · filter_upwards with z
    exact tendsto_stoppedValue_realizedContinuousCorrectedProcess_dyadicCeiling
      i F ω start hτ hτT z

private lemma integrable_terminalFourthMajorant_arbitrary
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    Integrable (continuousCorrectedTerminalFourthMajorant F T)
      (independentQuenchedLaw ω start) := by
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) (independentQuenchedLaw ω start) :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  exact (((hN.const_mul 8).add (integrable_const _)).add (integrable_const _))

private lemma integral_terminalFourthMajorant_arbitrary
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

/-- The fourth power at an arbitrary bounded optional time is integrable. -/
theorem integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    Integrable (fun z => ‖stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z‖ ^ 4) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have hmeas0 : AEStronglyMeasurable (stoppedValue X τ) P :=
    aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
      i F ω start hτ hτT
  have hmeas : AEStronglyMeasurable (fun z => ‖stoppedValue X τ z‖ ^ 4) P :=
    (continuous_norm.pow 4).comp_aestronglyMeasurable hmeas0
  apply (integrable_terminalFourthMajorant_arbitrary F ω start T).mono' hmeas
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
    i F ω start hτT z

/-- Exact terminal fourth-moment budget at every pointwise bounded optional
time. Countable range is not required. -/
theorem integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, ‖stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z‖ ^ 4 ∂independentQuenchedLaw ω start) ≤
      continuousCorrectedFourthMomentBudget F T := by
  let P := independentQuenchedLaw ω start
  calc
    (∫ z, ‖stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z‖ ^ 4 ∂P) ≤
        ∫ z, continuousCorrectedTerminalFourthMajorant F T z ∂P :=
      integral_mono
        (integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
          i F ω start hτ hτT)
        (integrable_terminalFourthMajorant_arbitrary F ω start T)
        (norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
          i F ω start hτT)
    _ = continuousCorrectedFourthMomentBudget F T :=
      integral_terminalFourthMajorant_arbitrary F ω start T

private lemma normSq_stoppedValue_le_one_add_majorant
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    Complex.normSq (stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z) ≤
      1 + continuousCorrectedTerminalFourthMajorant F T z := by
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have hsquare : ‖stoppedValue X τ z‖ ^ 2 ≤ 1 + ‖stoppedValue X τ z‖ ^ 4 := by
    nlinarith [sq_nonneg (‖stoppedValue X τ z‖ ^ 2 - 1)]
  rw [Complex.normSq_eq_norm_sq]
  exact hsquare.trans (add_le_add le_rfl
    (norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
      i F ω start hτT z))

/-- The stopped squared corrected coordinate is integrable without a
countable-range hypothesis. -/
theorem integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    Integrable (fun z => Complex.normSq (stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z)) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have hmeas0 : AEStronglyMeasurable (stoppedValue X τ) P :=
    aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
      i F ω start hτ hτT
  have hmeas : AEStronglyMeasurable (fun z => Complex.normSq (stoppedValue X τ z)) P :=
    Complex.continuous_normSq.comp_aestronglyMeasurable hmeas0
  apply ((integrable_const 1).add
    (integrable_terminalFourthMajorant_arbitrary F ω start T)).mono' hmeas
  filter_upwards with z
  rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
  exact normSq_stoppedValue_le_one_add_majorant i F ω start hτT z

/-- Explicit second-moment consequence of the same terminal fourth budget. -/
theorem integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, Complex.normSq (stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z) ∂independentQuenchedLaw ω start) ≤
      1 + continuousCorrectedFourthMomentBudget F T := by
  let P := independentQuenchedLaw ω start
  calc
    (∫ z, Complex.normSq (stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z) ∂P) ≤
        ∫ z, (1 + continuousCorrectedTerminalFourthMajorant F T z) ∂P :=
      integral_mono
        (integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq
          i F ω start hτ hτT)
        ((integrable_const 1).add (integrable_terminalFourthMajorant_arbitrary F ω start T))
        (normSq_stoppedValue_le_one_add_majorant i F ω start hτT)
    _ = 1 + continuousCorrectedFourthMomentBudget F T := by
      rw [integral_add (integrable_const 1)
        (integrable_terminalFourthMajorant_arbitrary F ω start T),
        integral_terminalFourthMajorant_arbitrary]
      simp

private lemma uniformIntegrable_real_of_integrable_norm_bound_arbitrary
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ι → Ω → ℝ) (g : Ω → ℝ)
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

/-- Fourth-power UI over every optional time pointwise bounded by `T`; unlike
the earlier theorem, the index subtype has no countable-range field. -/
theorem uniformIntegrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    UniformIntegrable
      (fun (τ : CorrectedNaturalBoundedStoppingTime i F ω start T)
        (z : QuenchedSpace) => ‖stoppedValue
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) τ.1 z‖ ^ 4)
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let f : CorrectedNaturalBoundedStoppingTime i F ω start T → QuenchedSpace → ℝ :=
    fun τ z => ‖stoppedValue X τ.1 z‖ ^ 4
  change UniformIntegrable f 1 P
  refine uniformIntegrable_real_of_integrable_norm_bound_arbitrary f
    (continuousCorrectedTerminalFourthMajorant F T) ?_
    (integrable_terminalFourthMajorant_arbitrary F ω start T) ?_
  · intro τ
    have h := integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
      (τ := τ.1) i F ω start τ.2.1 τ.2.2
    simpa only [f, X, P] using h.aestronglyMeasurable
  · intro τ z
    change ‖‖stoppedValue X τ.1 z‖ ^ 4‖ ≤
      continuousCorrectedTerminalFourthMajorant F T z
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [X] using
      (norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
        (τ := τ.1) (T := T) i F ω start τ.2.2 z)

/-- Square UI on the same arbitrary bounded-time family. -/
theorem uniformIntegrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_sq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    UniformIntegrable
      (fun (τ : CorrectedNaturalBoundedStoppingTime i F ω start T)
        (z : QuenchedSpace) => Complex.normSq (stoppedValue
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) τ.1 z))
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let f : CorrectedNaturalBoundedStoppingTime i F ω start T → QuenchedSpace → ℝ :=
    fun τ z => Complex.normSq (stoppedValue X τ.1 z)
  change UniformIntegrable f 1 P
  refine uniformIntegrable_real_of_integrable_norm_bound_arbitrary f
    (fun z => 1 + continuousCorrectedTerminalFourthMajorant F T z) ?_
    ((integrable_const 1).add (integrable_terminalFourthMajorant_arbitrary F ω start T)) ?_
  · intro τ
    have h := integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq
      (τ := τ.1) i F ω start τ.2.1 τ.2.2
    simpa only [f, X, P] using h.aestronglyMeasurable
  · intro τ z
    change ‖Complex.normSq (stoppedValue X τ.1 z)‖ ≤
      1 + continuousCorrectedTerminalFourthMajorant F T z
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    simpa only [X] using normSq_stoppedValue_le_one_add_majorant
      (τ := τ.1) (T := T) i F ω start τ.2.2 z

/-- Dominated convergence of the actual fourth moments along dyadic ceilings.
The common integrable dominant is at `T + 1`, the common ceiling horizon. -/
theorem tendsto_integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    Tendsto (fun n => ∫ z, ‖stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ))
      (correctedNaturalDyadicCeiling i F ω start hτ hτT n).1 z‖ ^ 4
      ∂independentQuenchedLaw ω start) atTop
      (𝓝 (∫ z, ‖stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z‖ ^ 4
        ∂independentQuenchedLaw ω start)) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let σ : ℕ → CorrectedNaturalCountableStoppingTime i F ω start (T + 1) :=
    fun n => correctedNaturalDyadicCeiling i F ω start hτ hτT n
  apply tendsto_integral_of_dominated_convergence
    (continuousCorrectedTerminalFourthMajorant F (T + 1))
  · intro n
    exact (integrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
      (τ := (σ n).1) (T := T + 1) i F ω start
      (σ n).2.1 (σ n).2.2.1 (σ n).2.2.2).aestronglyMeasurable
  · exact integrable_terminalFourthMajorant_arbitrary F ω start (T + 1)
  · intro n
    filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
      (τ := (σ n).1) (T := T + 1) i F ω start (σ n).2.2.1 z
  · filter_upwards with z
    exact (continuous_norm.pow 4).continuousAt.tendsto.comp
      (tendsto_stoppedValue_realizedContinuousCorrectedProcess_dyadicCeiling
        i F ω start hτ hτT z)

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
