/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedArrivalCountStoppingObstruction
import SquareIce.Probability.ObservedPhysicalCadlagClient

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# Evaluated unit-gap client of the arrival-count stopping obstruction

The fast path in the general obstruction is exactly the unit-gap common
physical observation used by `ObservedPhysicalCadlagClient`. At real time one
it has one arrival, while the constant-two-gap path with the same initial
observed state has no arrival. Hence the two paths really are a nonempty
computed counterexample on the native càdlàg observation carrier.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.StoppingObstruction.Client

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.Client
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.StoppingObstruction

/-- The fast counterexample path is the existing unit-gap physical client. -/
theorem unitPhysicalSegment_eq_observedCounterexampleSegment_one :
    unitPhysicalSegment = observedCounterexampleSegment 1 := rfl

/-- Exact time-one pair of native arrival-count evaluations. -/
theorem observedFullArrivalCount_time_one_client :
    observedFullArrivalCount 1 unitPhysicalSegment = 1 ∧
      observedFullArrivalCount 1 (observedCounterexampleSegment 2) = 0 := by
  constructor
  · rw [unitPhysicalSegment_eq_observedCounterexampleSegment_one]
    exact observedFullArrivalCount_counterexample_self (by norm_num)
  · convert observedFullArrivalCount_counterexample_add_one (by norm_num : (0 : ℝ) < 1) using 1
    all_goals norm_num

/-- The evaluated fast and slow paths cannot be separated by their common
zero-stage observation. -/
theorem observedFullPrefix_zero_time_one_client :
    observedFullPrefix 0 unitPhysicalSegment =
      observedFullPrefix 0 (observedCounterexampleSegment 2) := by
  rw [unitPhysicalSegment_eq_observedCounterexampleSegment_one]
  convert observedFullPrefix_zero_counterexample 1 using 1
  all_goals norm_num

/-- Evaluated form of the native stopping-time obstruction. -/
theorem not_isStoppingTime_observedFullArrivalCount_time_one :
    ¬ IsStoppingTime observedFullFiltration
      (fun z : ObservedFullSegment ↦ (observedFullArrivalCount 1 z : WithTop ℕ)) := by
  exact not_isStoppingTime_observedFullArrivalCount (by norm_num)

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.StoppingObstruction.Client
