import SquareIce.Analysis.ReversibleWalkRepresentation
import SquareIce.Analysis.ReversibleHeightSource

/-!
# Canonical-height clients of the finite-path representation bridge
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleWalkRepresentation.Client

open SquareIce SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
open SquareIce.Analysis.ReversibleHeightResolvent
open SquareIce.Analysis.ReversibleWalkRepresentation

noncomputable section

/-- The canonical normalized-height second moment has the same finite-time
expectation in the integrated and frozen path representations. -/
theorem actualHeight_walkExpectation_eq_walkExpected
    (D : StationaryModel) (n : ℕ) :
    ReversibleHeightResolvent.SimpleWalk.walkExpectation (V D) n =
      ReversibleSimpleWalk.walkExpected (V D) n := by
  exact walkExpectation_eq_walkExpected (V D) n

/-- The complete geometric-time height moment is likewise unchanged.  This is
only a path-law identity; it is not a logarithmic height-growth assertion. -/
theorem actualHeight_geometric_walkExpectation_eq_walkExpected
    (D : StationaryModel) (lambda : ℝ) :
    (1 - geometricRatio lambda) *
        ∑' n : ℕ, geometricRatio lambda ^ n *
          ReversibleHeightResolvent.SimpleWalk.walkExpectation (V D) n =
      (1 - geometricRatio lambda) *
        ∑' n : ℕ, geometricRatio lambda ^ n *
          ReversibleSimpleWalk.walkExpected (V D) n := by
  congr 1
  apply tsum_congr
  intro n
  rw [actualHeight_walkExpectation_eq_walkExpected]

end

end SquareIce.Analysis.ReversibleWalkRepresentation.Client
