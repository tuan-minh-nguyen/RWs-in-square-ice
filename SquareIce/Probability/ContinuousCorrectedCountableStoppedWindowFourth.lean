/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalArbitraryStoppedFourth
import SquareIce.Probability.ContinuousCorrectedCountablePathMaxFourth

set_option maxHeartbeats 1000000

/-!
# Countable families of arbitrary corrected-natural stopping windows

The terminal fourth-moment path bound controls a whole countable family of
ordered stopping windows simultaneously. Both endpoints of every window are
arbitrary bounded corrected-natural optional times; in particular, neither
endpoint is required to have countable range. Countability is imposed only
on the family of windows, which makes the pointwise running maximum
measurable.

The estimate retains the literal unfinished-current correction and the exact
terminal realized-Poisson/corrector/occupied-drift budget. Its constant `16`
comes solely from the triangle inequality for an increment. There is no
family-cardinality factor. The bound is not lag-sensitive and does not imply
an Aldous modulus, all-time control, `J₁` tightness, corrector removal or QIP.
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

/-- The running norm of all increments in a countable family of bounded
corrected-natural stopping windows. Each `τ q` and `σ q` is a genuine
arbitrary stopping time bounded by the same deterministic horizon `T`.
Order `τ q ≤ σ q` is retained as a hypothesis of the estimates below. -/
noncomputable def correctedCountableStoppedWindowMaxNorm
    {ι : Type*} (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (T : ℝ≥0)
    (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (z : QuenchedSpace) : ℝ :=
  ⨆ q, ‖stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) (σ q).1 z -
    stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) (τ q).1 z‖

private lemma le_two_add_of_pow_four_le_stoppedWindow
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ^ 4 ≤ y) : x ≤ 2 + y := by
  have hy : 0 ≤ y := (pow_nonneg hx 4).trans hxy
  have hsq : x ^ 2 ≤ 1 + x ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hxself : x ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (x - 1 / 2)]
  nlinarith

private lemma bddAbove_correctedPathNorm_stoppedWindow
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    BddAbove (Set.range (fun t : Set.Iic T =>
      ‖continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 ((t : ℝ≥0) : ℝ)‖)) := by
  refine ⟨2 + continuousCorrectedTerminalFourthMajorant F T z, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact le_two_add_of_pow_four_le_stoppedWindow (norm_nonneg _)
    (norm_realizedContinuousCorrectedProcess_pow_four_le_terminal_of_le
      i F ω start t.property z)

private lemma norm_stoppedValue_le_boundedPathMax_stoppedWindow
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    ‖stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z‖ ≤
      continuousCorrectedBoundedPathMaxNorm i F ω start T z := by
  rw [continuousCorrectedBoundedPathMaxNorm_eq_iSup]
  exact le_ciSup (bddAbove_correctedPathNorm_stoppedWindow i F ω start T z)
    ⟨(τ z).untopA, WithTop.untopA_le (hτT z)⟩

private lemma correctedStoppedWindowNorm_le_two_mul_boundedPathMax
    {ι : Type*} (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (T : ℝ≥0)
    (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (q : ι) (z : QuenchedSpace) :
    ‖stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) (σ q).1 z -
      stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) (τ q).1 z‖ ≤
      2 * continuousCorrectedBoundedPathMaxNorm i F ω start T z := by
  calc
    _ ≤ ‖stoppedValue
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) (σ q).1 z‖ +
        ‖stoppedValue
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) (τ q).1 z‖ := norm_sub_le _ _
    _ ≤ continuousCorrectedBoundedPathMaxNorm i F ω start T z +
        continuousCorrectedBoundedPathMaxNorm i F ω start T z :=
      add_le_add
        (norm_stoppedValue_le_boundedPathMax_stoppedWindow
          i F ω start (σ q).2.2 z)
        (norm_stoppedValue_le_boundedPathMax_stoppedWindow
          i F ω start (τ q).2.2 z)
    _ = 2 * continuousCorrectedBoundedPathMaxNorm i F ω start T z := by ring

/-- Every individual stopped window is below the common running maximum. -/
theorem correctedStoppedWindowNorm_le_countableMax
    {ι : Type*} (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (T : ℝ≥0)
    (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (q : ι) (z : QuenchedSpace) :
    ‖stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) (σ q).1 z -
      stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) (τ q).1 z‖ ≤
      correctedCountableStoppedWindowMaxNorm i F ω start T τ σ z := by
  apply le_ciSup _ q
  exact ⟨2 * continuousCorrectedBoundedPathMaxNorm i F ω start T z,
    by rintro _ ⟨q, rfl⟩
       exact correctedStoppedWindowNorm_le_two_mul_boundedPathMax
         i F ω start T τ σ q z⟩

/-- The running maximum is nonnegative, independently of any selection or
attainment hypothesis on the countable family. -/
theorem correctedCountableStoppedWindowMaxNorm_nonneg
    {ι : Type*} (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (T : ℝ≥0)
    (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (z : QuenchedSpace) :
    0 ≤ correctedCountableStoppedWindowMaxNorm i F ω start T τ σ z := by
  exact Real.iSup_nonneg fun q => norm_nonneg _

/-- The whole countable stopped-window maximum is dominated by twice the
literal bounded-horizon corrected path maximum. -/
theorem correctedCountableStoppedWindowMaxNorm_le_two_mul_boundedPathMax
    {ι : Type*} [Nonempty ι]
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (hτσ : ∀ q z, (τ q).1 z ≤ (σ q).1 z) (z : QuenchedSpace) :
    correctedCountableStoppedWindowMaxNorm i F ω start T τ σ z ≤
      2 * continuousCorrectedBoundedPathMaxNorm i F ω start T z := by
  have _ := hτσ
  exact ciSup_le fun q =>
    correctedStoppedWindowNorm_le_two_mul_boundedPathMax i F ω start T τ σ q z

/-- Pointwise fourth-power budget for the complete countable stopped-window
maximum, retaining the terminal realized-Poisson/corrector/drift majorant
through the deterministic path maximum. -/
theorem correctedCountableStoppedWindowMaxNorm_pow_four_le
    {ι : Type*} [Nonempty ι]
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (hτσ : ∀ q z, (τ q).1 z ≤ (σ q).1 z) (z : QuenchedSpace) :
    (correctedCountableStoppedWindowMaxNorm i F ω start T τ σ z) ^ 4 ≤
      16 * (continuousCorrectedBoundedPathMaxNorm i F ω start T z) ^ 4 := by
  have hmax := correctedCountableStoppedWindowMaxNorm_le_two_mul_boundedPathMax
    i F ω start T τ σ hτσ z
  have hnonneg := correctedCountableStoppedWindowMaxNorm_nonneg
    i F ω start T τ σ z
  calc
    _ ≤ (2 * continuousCorrectedBoundedPathMaxNorm i F ω start T z) ^ 4 :=
      pow_le_pow_left₀ hnonneg hmax 4
    _ = _ := by ring

/-- Countability of the family, rather than countable range of its optional
endpoints, gives almost-everywhere measurability of the running maximum. -/
theorem aemeasurable_correctedCountableStoppedWindowMaxNorm
    {ι : Type*} [Countable ι]
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T) :
    AEMeasurable (correctedCountableStoppedWindowMaxNorm i F ω start T τ σ)
      (independentQuenchedLaw ω start) := by
  apply AEMeasurable.iSup
  intro q
  have hσ := aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
    i F ω start (σ q).2.1 (σ q).2.2
  have hτ := aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
    i F ω start (τ q).2.1 (τ q).2.2
  exact (hσ.sub hτ).norm.aemeasurable

/-- The fourth power of the entire countable stopped-window maximum is
integrable with one common terminal budget. -/
theorem integrable_correctedCountableStoppedWindowMaxNorm_fourth
    {ι : Type*} [Countable ι] [Nonempty ι]
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (hτσ : ∀ q z, (τ q).1 z ≤ (σ q).1 z) :
    Integrable (fun z =>
      (correctedCountableStoppedWindowMaxNorm i F ω start T τ σ z) ^ 4)
      (independentQuenchedLaw ω start) := by
  apply ((integrable_continuousCorrectedBoundedPathMaxNorm_fourth
    i F ω start T).const_mul 16).mono'
    ((aemeasurable_correctedCountableStoppedWindowMaxNorm
      i F ω start T τ σ).pow_const 4).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (pow_nonneg
    (correctedCountableStoppedWindowMaxNorm_nonneg i F ω start T τ σ z) 4)]
  exact correctedCountableStoppedWindowMaxNorm_pow_four_le
    i F ω start T τ σ hτσ z

/-- **Countable maximal stopped-window fourth moment.** Arbitrary bounded
real optional endpoints are allowed and no family-cardinality factor occurs. -/
theorem integral_correctedCountableStoppedWindowMaxNorm_fourth_le
    {ι : Type*} [Countable ι] [Nonempty ι]
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (hτσ : ∀ q z, (τ q).1 z ≤ (σ q).1 z) :
    (∫ z, (correctedCountableStoppedWindowMaxNorm i F ω start T τ σ z) ^ 4
      ∂independentQuenchedLaw ω start) ≤
      16 * continuousCorrectedFourthMomentBudget F T := by
  calc
    _ ≤ ∫ z, 16 * (continuousCorrectedBoundedPathMaxNorm
        i F ω start T z) ^ 4 ∂independentQuenchedLaw ω start :=
      integral_mono
        (integrable_correctedCountableStoppedWindowMaxNorm_fourth
          i F ω start T τ σ hτσ)
        ((integrable_continuousCorrectedBoundedPathMaxNorm_fourth
          i F ω start T).const_mul 16)
        (correctedCountableStoppedWindowMaxNorm_pow_four_le
          i F ω start T τ σ hτσ)
    _ = 16 * ∫ z, (continuousCorrectedBoundedPathMaxNorm
        i F ω start T z) ^ 4 ∂independentQuenchedLaw ω start := by
      rw [integral_const_mul]
    _ ≤ 16 * continuousCorrectedFourthMomentBudget F T :=
      mul_le_mul_of_nonneg_left
        (integral_continuousCorrectedBoundedPathMaxNorm_fourth_le i F ω start T)
        (by norm_num)

/-- The same arbitrary-stopping-window maximum after deterministic amplitude
normalization, keeping ordinary inverse-zero division on both sides. -/
theorem integral_correctedCountableStoppedWindowMaxNorm_fourth_div_le
    {ι : Type*} [Countable ι] [Nonempty ι]
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (τ σ : ι → CorrectedNaturalBoundedStoppingTime i F ω start T)
    (hτσ : ∀ q z, (τ q).1 z ≤ (σ q).1 z) (a : ℝ) :
    (∫ z, (correctedCountableStoppedWindowMaxNorm i F ω start T τ σ z) ^ 4 / a ^ 4
      ∂independentQuenchedLaw ω start) ≤
      16 * continuousCorrectedFourthMomentBudget F T / a ^ 4 := by
  rw [integral_div]
  exact div_le_div_of_nonneg_right
    (integral_correctedCountableStoppedWindowMaxNorm_fourth_le
      i F ω start T τ σ hτσ) (by positivity)

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
