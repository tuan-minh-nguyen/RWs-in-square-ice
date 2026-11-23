import SquareIce.TorusLimit.BalancedConditioning

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.balanced_iff_base
#print axioms SquareIce.TorusLimit.zeroHorizontalWinding_iff_base
#print axioms SquareIce.TorusLimit.balanced_iff_vertical_period
#print axioms SquareIce.TorusLimit.zeroWinding_iff_balanced_and_horizontal_period
#print axioms SquareIce.TorusLimit.uniformPmfMeasure_map_subtype
#print axioms SquareIce.TorusLimit.zeroWindingMeasure_map_val
#print axioms SquareIce.TorusLimit.balancedMeasure_map_val
#print axioms SquareIce.TorusLimit.zeroWindingFiniteVolumeMeasure_eq_cond
#print axioms SquareIce.TorusLimit.balancedFiniteVolumeMeasure_eq_cond
#print axioms SquareIce.TorusLimit.uniformMeasure_cond_balanced_cond_zeroHorizontalWinding
#print axioms SquareIce.TorusLimit.zeroWindingFiniteVolumeMeasure_eq_balanced_then_horizontal_cond

-- The positive even instances used by the existing zero-winding sequence and
-- the new balanced sequence are both available without fresh assumptions.
#check (inferInstance : Nonempty (ZeroWindingEnvironment (2 * (3 + 1))))
#check (inferInstance : Nonempty (BalancedEnvironment (2 * (3 + 1))))
#check (inferInstance : IsProbabilityMeasure
  (balancedFiniteVolumeMeasure (2 * (3 + 1))))
