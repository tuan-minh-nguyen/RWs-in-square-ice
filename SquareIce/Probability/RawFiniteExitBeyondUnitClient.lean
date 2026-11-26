import SquareIce.Probability.RawFiniteExitBeyondUnit

/-!
# Numerical beyond-unit exit client

At time `1/2`, exactly two arrivals have probability `exp (-1) / 2`; requiring
also equal first two choices contributes the additional exact factor `1/2`.
The actual radius-`3/2` realized exit probability is therefore at least
`exp (-1) / 4`, and in particular is nonzero.
-/

open Function MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnitClient

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnit
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient

noncomputable section

/-- Explicit positive finite-horizon lower bound beyond unit radius. -/
theorem halfTime_threeHalvesExit_lower (start : Lattice) :
    Real.exp (-1) / 4 ≤
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start).real
        (realizedRawExitEvent (3 / 2 : ℝ) start (1 / 2 : ℝ≥0)) := by
  have h := measureReal_realizedRawExitEvent_threeHalves_lower
    start (1 / 2 : ℝ≥0)
  norm_num at h ⊢
  simpa [div_eq_mul_inv] using h

/-- The numerical beyond-unit exit probability is nonzero. -/
theorem halfTime_threeHalvesExit_pos (start : Lattice) :
    0 < (independentQuenchedLaw exitVisibilityDiagonalEnvironment start).real
      (realizedRawExitEvent (3 / 2 : ℝ) start (1 / 2 : ℝ≥0)) := by
  exact measureReal_realizedRawExitEvent_threeHalves_pos start (by norm_num)

end
end SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnitClient
