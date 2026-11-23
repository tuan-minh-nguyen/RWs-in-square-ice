import SquareIce.TorusLimit.AbsoluteHeightWiredFKG

#print axioms SquareIce.TorusLimit.abs_height_sub_height
#print axioms SquareIce.TorusLimit.unisignedHeightEquiv
#print axioms SquareIce.TorusLimit.sum_unisigned_abs
#print axioms SquareIce.TorusLimit.nonnegativeTorusHeight_fkg_sum
#print axioms SquareIce.TorusLimit.unisignedHeight_abs_fkg_sum
#print axioms SquareIce.TorusLimit.unisignedZeroWinding_abs_fkg_sum
#print axioms SquareIce.TorusLimit.unisignedZeroWindingMeasure_abs_fkg

open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.TorusLimit

example (k : ℕ) : Nonempty (UnisignedZeroWindingEnvironment (2 * (k + 1))) := by
  infer_instance

example (k : ℕ) : IsProbabilityMeasure
    (unisignedZeroWindingMeasure (2 * (k + 1))) := by
  infer_instance
