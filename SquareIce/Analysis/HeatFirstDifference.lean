import SquareIce.Analysis.HeatCenter

/-! The concrete first-difference estimate after proving the classical walk's
summability, symmetry, nonnegative monotonicity and center normalizations. -/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce.MassiveHeat

/-- The four first differences of the actual two-dimensional classical walk
kernel obey the first massive-heat estimate.  No remaining probabilistic or
Bessel-series hypothesis is left in this specialization. -/
theorem classicalWalkKernel_firstDifference_le {s : ℝ} (hs : 0 ≤ s)
    (a : CardinalDirection) :
    ∑' z : ℤ × ℤ, |difference (directionVector a)
      (productKernel (classicalWalkKernel s)) z| ≤ 4 / √(1 + s) :=
  tsum_abs_product_difference_direction_le hs
    (summable_classicalWalkKernel s) (classicalWalkKernel_neg s)
    (classicalWalkKernel_succ_le_nat hs) (classicalWalkKernel_nonneg hs)
    (tsum_classicalWalkKernel s) (classicalWalkKernel_zero_eq_returnAmplitude s) a

#print axioms classicalWalkKernel_firstDifference_le

end SquareIce.MassiveHeat
