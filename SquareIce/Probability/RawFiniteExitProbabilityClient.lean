import SquareIce.Probability.RawFiniteExitProbability

/-!
# Numerical client for the unit-radius raw-exit probability

At deterministic time `1/2`, the actual independent quenched product assigns
probability `1 - exp (-1)` to the literal raw exit by that time.  The same
probability is strictly positive and vanishes at time zero.  These are direct
specializations of the exact formula, not asymptotic or Brownian assertions.
-/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SquareIce.FullPlaneWalk.RawFiniteExitProbabilityClient

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RawFiniteExitProbability
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

noncomputable section

/-- Exact unit-radius finite-exit probability at the positive real horizon
`1/2`, for every actual environment and start. -/
theorem halfTime_unitRadiusExit_probability
    (ω : Environment) (start : Lattice) :
    (independentQuenchedLaw ω start).real
        (realizedRawExitEvent (1 : ℝ) start (1 / 2 : ℝ≥0)) =
      1 - Real.exp (-1) := by
  rw [measureReal_realizedRawExitEvent_one]
  norm_num

/-- The numerical probability above is strictly positive. -/
theorem halfTime_unitRadiusExit_probability_pos
    (ω : Environment) (start : Lattice) :
    0 < (independentQuenchedLaw ω start).real
      (realizedRawExitEvent (1 : ℝ) start (1 / 2 : ℝ≥0)) :=
  measureReal_realizedRawExitEvent_one_pos ω start (by norm_num)

/-- At zero horizon there is no unit-radius exit: the initial displacement is
zero and the raw first exit requires one skeleton step. -/
theorem zeroTime_unitRadiusExit_probability
    (ω : Environment) (start : Lattice) :
    (independentQuenchedLaw ω start).real
        (realizedRawExitEvent (1 : ℝ) start 0) = 0 := by
  rw [measureReal_realizedRawExitEvent_one]
  norm_num

end
end SquareIce.FullPlaneWalk.RawFiniteExitProbabilityClient
