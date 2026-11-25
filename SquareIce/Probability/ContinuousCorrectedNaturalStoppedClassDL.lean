/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The normed-space domination helper generalizes the private real-valued helper
in `CorrectedNaturalArbitraryStoppedFourth` at the verified native baseline.
The bounded-horizon optional-UI argument is new SquareIce code. It combines
only the native arbitrary-range optional moments and stopped-process theorem.
-/
import SquareIce.Probability.CorrectedNaturalArbitraryStoppedFourth
import SquareIce.Probability.ContinuousCorrectedNaturalStoppedMartingale

/-!
# Bounded-horizon class-DL families for arbitrarily stopped corrected paths

For an arbitrary corrected-natural stopping time `τ`, possibly unbounded or
`⊤`, the stopped corrected process is sampled at a second stopping time `σ`
bounded by a deterministic horizon `T`. The identity with sampling the
original process at `σ ⊓ τ` transports the exact terminal fourth-moment
budget. A common integrable dominant proves uniform integrability of the
complex stopped values at exponent one.

The index is the entire `CorrectedNaturalBoundedStoppingTime ... T` subtype.
The deterministic time `T` is only the common bound; all observations `σ` are
random optional times. This is class DL on each fixed bounded horizon, not
all-time UI, an infinite-time value, optional sampling at unbounded `τ`, or a
tightness assertion. The unfinished-current correction is unchanged.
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

private lemma integrable_terminalFourthMajorant_stoppedClassDL
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    Integrable (continuousCorrectedTerminalFourthMajorant F T)
      (independentQuenchedLaw ω start) := by
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) (independentQuenchedLaw ω start) :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  exact (((hN.const_mul 8).add (integrable_const _)).add (integrable_const _))

private lemma le_two_add_of_pow_four_le_stoppedClassDL
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ^ 4 ≤ y) : x ≤ 2 + y := by
  have hy : 0 ≤ y := (pow_nonneg hx 4).trans hxy
  have hsq : x ^ 2 ≤ 1 + x ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hxself : x ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (x - 1 / 2)]
  nlinarith

/-- A family dominated in norm by one integrable real function is uniformly
integrable at exponent one. This is used for complex, not merely real, values. -/
private lemma uniformIntegrable_of_integrable_norm_bound_stoppedClassDL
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

/-- Sampling the stopped corrected process at a bounded optional time `σ` is
sampling the original corrected process at `σ ⊓ τ`. No finiteness hypothesis
on `τ` is used. -/
theorem stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ) σ z =
    stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) (fun z => min (σ z) (τ z)) z := by
  exact stoppedValue_stoppedProcess_apply
    (ne_top_of_le_ne_top WithTop.coe_ne_top (hσT z))

/-- The capped optional time retains the fourth-power terminal dominant. -/
private lemma norm_stoppedValue_stoppedProcess_pow_four_le_terminal
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    ‖stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ) σ z‖ ^ 4 ≤
      continuousCorrectedTerminalFourthMajorant F T z := by
  rw [stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
    i F ω start hσT]
  exact norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
    i F ω start (fun z => (min_le_left (σ z) (τ z)).trans (hσT z)) z

/-- Stopped-process values at arbitrary optional times bounded by `T` are AE
strongly measurable. The outer stopping time `τ` may be unbounded. -/
theorem aestronglyMeasurable_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) :
    AEStronglyMeasurable (stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ) σ) (independentQuenchedLaw ω start) := by
  have hmeas := aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
    (τ := fun z => min (σ z) (τ z)) i F ω start (hσ.min hτ)
    (fun z => (min_le_left (σ z) (τ z)).trans (hσT z))
  exact hmeas.congr (Eventually.of_forall fun z =>
    (stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
      i F ω start hσT z).symm)

/-- Fourth-power integrability at a random observation `σ ≤ T` of the process
stopped at an arbitrary, possibly unbounded, optional time `τ`. -/
theorem integrable_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) :
    Integrable (fun z => ‖stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ) σ z‖ ^ 4)
      (independentQuenchedLaw ω start) := by
  have hmeas := (aestronglyMeasurable_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess
    i F ω start hσ hτ hσT).norm.pow 4
  apply (integrable_terminalFourthMajorant_stoppedClassDL F ω start T).mono' hmeas
  filter_upwards with z
  simp only [Pi.pow_apply]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  exact norm_stoppedValue_stoppedProcess_pow_four_le_terminal i F ω start hσT z

/-- The exact deterministic-horizon fourth budget holds at every random
observation of every arbitrarily stopped corrected path. -/
theorem integral_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_fourth_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, ‖stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ) σ z‖ ^ 4
      ∂independentQuenchedLaw ω start) ≤ continuousCorrectedFourthMomentBudget F T := by
  calc
    (∫ z, ‖stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ) σ z‖ ^ 4
      ∂independentQuenchedLaw ω start) =
        ∫ z, ‖stoppedValue
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) (fun z => min (σ z) (τ z)) z‖ ^ 4
          ∂independentQuenchedLaw ω start := by
      apply integral_congr_ae
      filter_upwards with z
      rw [stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
        i F ω start hσT]
    _ ≤ continuousCorrectedFourthMomentBudget F T :=
      integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth_le
        i F ω start (hσ.min hτ)
        (fun z => (min_le_left (σ z) (τ z)).trans (hσT z))

/-- Fixed-horizon optional class-DL UI for an arbitrarily stopped corrected
path. The family is indexed by *all* corrected-natural stopping times `σ ≤ T`;
there is no countable-range condition and no deterministic-time index here. -/
theorem uniformIntegrable_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ) (T : ℝ≥0) :
    UniformIntegrable
      (fun (σ : CorrectedNaturalBoundedStoppingTime i F ω start T)
        (z : QuenchedSpace) => stoppedValue (stoppedProcess
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) τ) σ.1 z)
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let f : CorrectedNaturalBoundedStoppingTime i F ω start T → QuenchedSpace → ℂ :=
    fun σ => stoppedValue (stoppedProcess X τ) σ.1
  change UniformIntegrable f 1 P
  refine uniformIntegrable_of_integrable_norm_bound_stoppedClassDL f
    (fun z => 2 + continuousCorrectedTerminalFourthMajorant F T z) ?_
    ((integrable_const 2).add
      (integrable_terminalFourthMajorant_stoppedClassDL F ω start T)) ?_
  · intro σ
    exact aestronglyMeasurable_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess
      i F ω start σ.2.1 hτ σ.2.2
  · intro σ z
    exact le_two_add_of_pow_four_le_stoppedClassDL (norm_nonneg _)
      (norm_stoppedValue_stoppedProcess_pow_four_le_terminal
        i F ω start σ.2.2 z)

/-- The arbitrary-range stopped corrected process is a martingale and its
values at all optional times bounded by any fixed `T` are UI. The second
conjunct is precisely bounded-horizon class DL, with random observation times. -/
theorem martingale_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary_and_classDL
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ) (T : ℝ≥0) :
    Martingale
      (stoppedProcess (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ)
      (correctedNaturalFiltration i F ω start) (independentQuenchedLaw ω start) ∧
    UniformIntegrable
      (fun (σ : CorrectedNaturalBoundedStoppingTime i F ω start T)
        (z : QuenchedSpace) => stoppedValue (stoppedProcess
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) τ) σ.1 z)
      1 (independentQuenchedLaw ω start) := by
  exact ⟨martingale_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
      i F ω start hτ,
    uniformIntegrable_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess
      i F ω start hτ T⟩

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
