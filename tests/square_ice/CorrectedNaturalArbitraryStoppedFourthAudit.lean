import SquareIce.Probability.CorrectedNaturalArbitraryStoppedFourth
import SquareIce.Probability.FiniteGridCorrectedStopping

open Filter Function MeasurableSpace MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

#check @CorrectedNaturalBoundedStoppingTime
#print axioms CorrectedNaturalBoundedStoppingTime
#check @tendsto_stoppedValue_realizedContinuousCorrectedProcess_dyadicCeiling
#print axioms tendsto_stoppedValue_realizedContinuousCorrectedProcess_dyadicCeiling
#check @aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
#print axioms aestronglyMeasurable_stoppedValue_realizedContinuousCorrectedProcess
#check @integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
#print axioms integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
#check @integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth_le
#print axioms integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth_le
#check @integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq
#print axioms integrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq
#check @integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq_le
#print axioms integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_normSq_le
#check @uniformIntegrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
#print axioms uniformIntegrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
#check @uniformIntegrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_sq
#print axioms uniformIntegrable_arbitraryStoppedValue_realizedContinuousCorrectedProcess_sq
#check @tendsto_integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
#print axioms tendsto_integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth

/-- The actual finite-grid hitting time belongs to the enlarged carrier.  The
client supplies no countable-range proof to this constructor. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0) :
    CorrectedNaturalBoundedStoppingTime i F ω start T :=
  ⟨correctedFiniteGridHittingTime i F ω start A T grid,
    isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid,
    correctedFiniteGridHittingTime_le i F ω start A T grid⟩

/-- Pathwise stopped-value convergence at the actual natural hitting time. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0)
    (z : QuenchedSpace) :
    Tendsto (fun n => stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ))
      (correctedNaturalDyadicCeiling i F ω start
        (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
        (correctedFiniteGridHittingTime_le i F ω start A T grid) n).1 z)
      atTop (𝓝 (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ))
        (correctedFiniteGridHittingTime i F ω start A T grid) z)) := by
  exact tendsto_stoppedValue_realizedContinuousCorrectedProcess_dyadicCeiling
    i F ω start
    (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
    (correctedFiniteGridHittingTime_le i F ω start A T grid) z

/-- Exact terminal fourth budget for the actual hitting time, with no
countability argument supplied to the new theorem. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0) :
    (∫ z, ‖stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ))
      (correctedFiniteGridHittingTime i F ω start A T grid) z‖ ^ 4
      ∂independentQuenchedLaw ω start) ≤
      continuousCorrectedFourthMomentBudget F T := by
  exact integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth_le
    i F ω start
    (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
    (correctedFiniteGridHittingTime_le i F ω start A T grid)

/-- The dominated fourth-moment limit also specializes to that native client. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0) :
    Tendsto (fun n => ∫ z, ‖stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ))
      (correctedNaturalDyadicCeiling i F ω start
        (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
        (correctedFiniteGridHittingTime_le i F ω start A T grid) n).1 z‖ ^ 4
      ∂independentQuenchedLaw ω start) atTop
      (𝓝 (∫ z, ‖stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ))
        (correctedFiniteGridHittingTime i F ω start A T grid) z‖ ^ 4
        ∂independentQuenchedLaw ω start)) := by
  exact tendsto_integral_arbitraryStoppedValue_realizedContinuousCorrectedProcess_fourth
    i F ω start
    (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
    (correctedFiniteGridHittingTime_le i F ω start A T grid)

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
