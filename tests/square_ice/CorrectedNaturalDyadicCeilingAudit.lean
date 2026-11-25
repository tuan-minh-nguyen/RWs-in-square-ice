import SquareIce.Probability.CorrectedNaturalDyadicCeiling
import SquareIce.Probability.FiniteGridCorrectedStopping

open Filter Function MeasurableSpace MeasureTheory Set Topology
open scoped NNReal

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

#check @dyadicCeiling
#print axioms dyadicCeiling
#check @dyadicFloor
#print axioms dyadicFloor
#check @le_dyadicCeiling
#print axioms le_dyadicCeiling
#check @dyadicFloor_le
#print axioms dyadicFloor_le
#check @dyadicCeiling_le_add
#print axioms dyadicCeiling_le_add
#check @dyadicCeiling_le_iff
#print axioms dyadicCeiling_le_iff
#check @antitone_dyadicCeiling
#print axioms antitone_dyadicCeiling
#check @tendsto_dyadicCeiling
#print axioms tendsto_dyadicCeiling
#check @dyadicGrid
#print axioms dyadicGrid
#check @dyadicCeilingIndex
#print axioms dyadicCeilingIndex
#check @dyadicGrid_ceilingIndex
#print axioms dyadicGrid_ceilingIndex
#check @monotone_dyadicGrid
#print axioms monotone_dyadicGrid
#check @strictMono_dyadicGrid
#print axioms strictMono_dyadicGrid
#check @countable_range_dyadicCeiling
#print axioms countable_range_dyadicCeiling
#check @countable_range_dyadicCeiling_comp
#print axioms countable_range_dyadicCeiling_comp
#check @le_dyadicCeiling_comp
#print axioms le_dyadicCeiling_comp
#check @tendsto_dyadicCeiling_comp
#print axioms tendsto_dyadicCeiling_comp
#check @isStoppingTime_dyadicCeiling
#print axioms isStoppingTime_dyadicCeiling
#check @withTopDyadicCeiling
#print axioms withTopDyadicCeiling
#check @le_withTopDyadicCeiling
#print axioms le_withTopDyadicCeiling
#check @withTopDyadicCeiling_le_add
#print axioms withTopDyadicCeiling_le_add
#check @antitone_withTopDyadicCeiling
#print axioms antitone_withTopDyadicCeiling
#check @tendsto_withTopDyadicCeiling
#print axioms tendsto_withTopDyadicCeiling
#check @countable_range_withTopDyadicCeiling_comp
#print axioms countable_range_withTopDyadicCeiling_comp
#check @isStoppingTime_withTopDyadicCeiling
#print axioms isStoppingTime_withTopDyadicCeiling
#check @withTopDyadicCeiling_le_add_one
#print axioms withTopDyadicCeiling_le_add_one
#check @correctedNaturalDyadicCeiling
#print axioms correctedNaturalDyadicCeiling
#check @correctedNaturalDyadicCeiling_apply
#print axioms correctedNaturalDyadicCeiling_apply
#check @le_correctedNaturalDyadicCeiling
#print axioms le_correctedNaturalDyadicCeiling
#check @antitone_correctedNaturalDyadicCeiling
#print axioms antitone_correctedNaturalDyadicCeiling
#check @tendsto_correctedNaturalDyadicCeiling
#print axioms tendsto_correctedNaturalDyadicCeiling

/-- The zero-time boundary calculation is exact at every dyadic level. -/
example (n : ℕ) : dyadicCeiling n 0 = 0 := by
  apply NNReal.eq
  change (⌈(2 ^ n : ℝ) * (0 : ℝ)⌉₊ : ℝ) / 2 ^ n = 0
  norm_num

/-- A genuine actual-grid hitting time has a ceiling in the fixed-horizon
countable-stopping family, with the enlarged horizon exactly `T + 1`. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0) (n : ℕ) :
    CorrectedNaturalCountableStoppingTime i F ω start (T + 1) := by
  exact correctedNaturalDyadicCeiling i F ω start
    (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
    (correctedFiniteGridHittingTime_le i F ω start A T grid) n

/-- The same actual-grid family decreases pointwise to its original optional
time. This client makes no claim about convergence of stopped path values. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (T : ℝ≥0) (grid : Finset ℝ≥0)
    (z : QuenchedSpace) :
    Tendsto (fun n =>
      (correctedNaturalDyadicCeiling i F ω start
        (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
        (correctedFiniteGridHittingTime_le i F ω start A T grid) n).1 z)
      atTop (𝓝 (correctedFiniteGridHittingTime i F ω start A T grid z)) := by
  exact tendsto_correctedNaturalDyadicCeiling i F ω start
    (isStoppingTime_correctedFiniteGridHittingTime i F ω start A hA T grid)
    (correctedFiniteGridHittingTime_le i F ω start A T grid) z

/-- The exact grid-step estimate remains visible in `WithTop ℝ≥0`. -/
example (t : WithTop ℝ≥0) (T : ℝ≥0) (ht : t ≤ (T : WithTop ℝ≥0)) (n : ℕ) :
    withTopDyadicCeiling n t ≤ t + (↑((2 ^ n : ℝ≥0)⁻¹) : WithTop ℝ≥0) := by
  exact withTopDyadicCeiling_le_add ht n

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
