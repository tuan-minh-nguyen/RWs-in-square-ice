import SquareIce.TorusLimit.TorusMomentEstimator

#print axioms SquareIce.TorusLimit.integral_unisigned_eq_expect
#print axioms SquareIce.TorusLimit.unisignedAbsoluteHeight_eq_wiredAbsHeight
#print axioms SquareIce.TorusLimit.wired_abs_firstMoment_mul_le
#print axioms SquareIce.TorusLimit.wired_twoSite_secondMoment_lower
#print axioms SquareIce.TorusLimit.wiredHeight_sq_le
#print axioms SquareIce.TorusLimit.wiredHeightSecondMoment_le
#print axioms SquareIce.TorusLimit.wiredAbsHeight_one_zero
#print axioms SquareIce.TorusLimit.wiredFirstAbsMoment_one_zero
#print axioms SquareIce.TorusLimit.wiredHeightSecondMoment_one_zero
#print axioms SquareIce.TorusLimit.wired_secondMoment_lower_from_neighbour
#print axioms SquareIce.TorusLimit.wired_firstAbsMoment_sq_le_secondMoment
#print axioms SquareIce.TorusLimit.wired_secondMoment_twoSided_estimator
#print axioms SquareIce.TorusLimit.wired_secondMoment_pos_of_firstAbsMoment_gt_half
#print axioms SquareIce.TorusLimit.mem_nonnegativeExteriorBoundaryFinset
#print axioms SquareIce.TorusLimit.nonnegativeExteriorSecondMoment_le_of_ordered

open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.TorusLimit

-- The actual positive even zero-winding tori used by the paper satisfy all
-- nonemptiness instances in the estimator, with no extra assumption.
example (k : ℕ) : Nonempty (UnisignedZeroWindingEnvironment (2 * (k + 1))) := by
  infer_instance

example (k : ℕ) : IsProbabilityMeasure
    (unisignedZeroWindingMeasure (2 * (k + 1))) := by
  infer_instance
