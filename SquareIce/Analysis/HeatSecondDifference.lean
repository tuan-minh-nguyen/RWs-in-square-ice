import SquareIce.Analysis.BesselSemigroup
import SquareIce.Analysis.HeatCenter

/-! The actual classical-walk second-difference estimate, after the order,
center and half-time convolution identities are proved rather than assumed. -/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce.MassiveHeat

/-- For all sixteen ordered coordinate directions, second differences of the
actual classical-walk product kernel are absolutely summable and obey the
second massive-heat estimate at nonnegative time. -/
theorem classicalWalkKernel_secondDifference_le {s : ℝ} (hs : 0 ≤ s)
    (a b : CardinalDirection) :
    Summable (fun z : ℤ × ℤ => |difference (directionVector b)
        (difference (directionVector a) (productKernel (classicalWalkKernel s))) z|) ∧
      (∑' z : ℤ × ℤ, |difference (directionVector b)
        (difference (directionVector a) (productKernel (classicalWalkKernel s))) z|) ≤
          32 / (1 + s) :=
  summable_and_tsum_abs_double_product_difference_classicalWalkKernel_of_center hs
    (classicalWalkKernel_zero_eq_returnAmplitude (s / 2)) a b

#print axioms classicalWalkKernel_secondDifference_le

end SquareIce.MassiveHeat
