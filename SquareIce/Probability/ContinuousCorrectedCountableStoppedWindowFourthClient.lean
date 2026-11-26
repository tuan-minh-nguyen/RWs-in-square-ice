/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ContinuousCorrectedCountableStoppedWindowFourth
import SquareIce.Probability.FiniteGridCorrectedStopping

/-!
# Spatial-hitting client of the countable optional maximum

The window starts at the literal corrected finite-grid hitting time of a
nontrivial closed spatial ball and ends after a deterministic delay of `1/2`.
Both endpoints are packaged with their actual natural-filtration stopping
proofs. Instantiating the countable maximum on this genuine spatial window
retains the common fourth-moment budget on horizon two.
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

/-- A concrete spatial optional window on horizon two: the natural stopping
rule hits `closedBall 0 1` on grid `{1/2,1}` and is then delayed by `1/2`. -/
theorem finiteGridHitting_delayed_fourth_client
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)
    let hit : QuenchedSpace → WithTop ℝ≥0 :=
      correctedFiniteGridHittingTime i F ω start (Metric.closedBall 0 1)
        1 {1 / 2, 1}
    (∫ z, ‖stoppedValue X (fun z =>
        hit z + ((1 / 2 : ℝ≥0) : WithTop ℝ≥0)) z -
      stoppedValue X hit z‖ ^ 4 ∂independentQuenchedLaw ω start) ≤
      16 * continuousCorrectedFourthMomentBudget F 2 := by
  let N := correctedNaturalFiltration i F ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)
  let hit : QuenchedSpace → WithTop ℝ≥0 :=
    correctedFiniteGridHittingTime i F ω start (Metric.closedBall 0 1)
      1 {1 / 2, 1}
  have hA : MeasurableSet (Metric.closedBall (0 : ℂ) 1) :=
    Metric.isClosed_closedBall.measurableSet
  have hhit : IsStoppingTime N hit := by
    exact isStoppingTime_correctedFiniteGridHittingTime
      i F ω start (Metric.closedBall 0 1) hA 1 {1 / 2, 1}
  have hhit_one : ∀ z, hit z ≤ (1 : WithTop ℝ≥0) := by
    intro z
    exact correctedFiniteGridHittingTime_le
      i F ω start (Metric.closedBall 0 1) 1 {1 / 2, 1} z
  have hhit_two : ∀ z, hit z ≤ (2 : WithTop ℝ≥0) := by
    intro z
    exact (hhit_one z).trans (by exact_mod_cast (show (1 : ℝ≥0) ≤ 2 by norm_num))
  have hdelayed : IsStoppingTime N
      (fun z => hit z + ((1 / 2 : ℝ≥0) : WithTop ℝ≥0)) :=
    hhit.add_nnreal (1 / 2)
  have hdelayed_two : ∀ z, hit z + ((1 / 2 : ℝ≥0) : WithTop ℝ≥0) ≤
      (2 : WithTop ℝ≥0) := by
    intro z
    calc
      hit z + ((1 / 2 : ℝ≥0) : WithTop ℝ≥0) ≤ hit z + (1 : WithTop ℝ≥0) := by
        gcongr
        exact_mod_cast (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)
      _ ≤ (1 : WithTop ℝ≥0) + (1 : WithTop ℝ≥0) :=
        add_le_add_left (hhit_one z) _
      _ = (2 : WithTop ℝ≥0) := by norm_num
  let spatial : CorrectedNaturalBoundedStoppingTime i F ω start 2 :=
    ⟨hit, hhit, hhit_two⟩
  let delayed : CorrectedNaturalBoundedStoppingTime i F ω start 2 :=
    ⟨fun z => hit z + ((1 / 2 : ℝ≥0) : WithTop ℝ≥0), hdelayed, hdelayed_two⟩
  let τ : Unit → CorrectedNaturalBoundedStoppingTime i F ω start 2 :=
    fun _ => spatial
  let σ : Unit → CorrectedNaturalBoundedStoppingTime i F ω start 2 :=
    fun _ => delayed
  have hτσ : ∀ q z, (τ q).1 z ≤ (σ q).1 z := by
    intro q z
    exact le_add_of_nonneg_right (by exact zero_le)
  have h := integral_correctedCountableStoppedWindowMaxNorm_fourth_le
    i F ω start 2 τ σ hτσ
  change (∫ z, ‖stoppedValue X (fun z =>
      hit z + ((1 / 2 : ℝ≥0) : WithTop ℝ≥0)) z -
    stoppedValue X hit z‖ ^ 4 ∂independentQuenchedLaw ω start) ≤ _
  simpa [correctedCountableStoppedWindowMaxNorm, τ, σ, spatial, delayed, X] using h

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
