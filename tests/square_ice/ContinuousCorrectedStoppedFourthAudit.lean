import SquareIce.Probability.ContinuousCorrectedStoppedFourth
import SquareIce.Probability.FiniteGridCorrectedStopping

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

#check @CorrectedNaturalCountableStoppingTime
#print axioms CorrectedNaturalCountableStoppingTime
#check @continuousCorrectedTerminalFourthMajorant
#print axioms continuousCorrectedTerminalFourthMajorant
#check @realizedCount_stopped_le_terminal
#print axioms realizedCount_stopped_le_terminal
#check @norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
#print axioms norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
#check @integrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
#print axioms integrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
#check @integral_stoppedValue_realizedContinuousCorrectedProcess_fourth_le
#print axioms integral_stoppedValue_realizedContinuousCorrectedProcess_fourth_le
#check @uniformIntegrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
#print axioms uniformIntegrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
#check @uniformIntegrable_stoppedValue_realizedContinuousCorrectedProcess_sq
#print axioms uniformIntegrable_stoppedValue_realizedContinuousCorrectedProcess_sq

/-- Direct client at the actual path-dependent finite-grid hitting time. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0) :
    (∫ z, ‖stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ))
      (correctedFiniteGridHittingTime i F ω start A T grid) z‖ ^ 4
      ∂independentQuenchedLaw ω start) ≤
      8 * ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ)) +
      64 * (2 * F.bound) ^ 4 +
      64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4 := by
  exact integral_stoppedValue_realizedContinuousCorrectedProcess_fourth_le
    (τ := correctedFiniteGridHittingTime i F ω start A T grid) i F ω start
    (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
    (correctedFiniteGridHittingTime_le i F ω start A T grid)
    (countable_range_correctedFiniteGridHittingTime i F ω start A T grid)

/-- The constant-time boundary case is definitionally the fixed-time budget. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    (∫ z, ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (T : ℝ)‖ ^ 4 ∂independentQuenchedLaw ω start) ≤
      8 * ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ)) +
      64 * (2 * F.bound) ^ 4 +
      64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4 := by
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun _ => (T : WithTop ℝ≥0)
  have h := integral_stoppedValue_realizedContinuousCorrectedProcess_fourth_le
    (τ := τ) i F ω start (isStoppingTime_const _ T) (fun _ => le_rfl) (by
      apply (Set.countable_singleton (T : WithTop ℝ≥0)).mono
      exact Set.range_const_subset)
  simpa only [τ, stoppedValue_const] using h

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
