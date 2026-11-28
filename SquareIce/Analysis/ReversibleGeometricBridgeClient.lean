import SquareIce.Analysis.ReversibleGeometricBridge

/-!
# Exact finite-path and stopped-walk clients for the law bridge
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleGeometricBridgeClient

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.Analysis.ReversibleHeightResolvent
open SquareIce.Analysis.ReversibleHeightResolvent.SimpleWalk
open SquareIce.Analysis.ReversibleGeometricBridge

noncomputable section

/-- At time two, both representations have second moment exactly two. -/
theorem path_and_law_second_moment_two :
    walkExpectation sqNorm 2 = 2 ∧
      (∫ z, sqNorm z ∂(simpleWalkLaw 2).toMeasure) = 2 := by
  constructor
  · simpa using walkExpectation_sqNorm 2
  · simpa using simpleWalk_second_moment 2

/-- At unit mass, the normalized geometric finite-path second moment is two. -/
theorem geometric_path_second_moment_one :
    (1 - geometricRatio 1) *
        ∑' n : ℕ, geometricRatio 1 ^ n * walkExpectation sqNorm n = 2 := by
  simpa using geometric_walkExpectation_sqNorm (lambda := 1) (by norm_num)

/-- The ratio used by that numerical client is exactly two-thirds. -/
theorem geometric_ratio_one : geometricRatio 1 = 2 / 3 := by
  norm_num [geometricRatio]

end

end SquareIce.Analysis.ReversibleGeometricBridgeClient
