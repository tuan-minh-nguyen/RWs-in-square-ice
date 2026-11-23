import SquareIce.Analysis.RankOneKernel
import Mathlib.Data.Real.Basic

open Matrix Finset
open scoped BigOperators

namespace SquareIce.ZeroMode

/-- A non-`Fin`, non-rational smoke instance: the zero endomorphism of a
one-dimensional real function space has the expected one-dimensional kernel. -/
theorem unit_zero_kernel :
    LinearMap.ker (0 : Matrix Unit Unit ℝ).mulVecLin =
      Submodule.span ℝ {fun _ => (1 : ℝ)} := by
  apply kernel_eq_span_of_left_defect
    (B := (0 : Matrix Unit Unit ℝ)) (ell := fun _ => (1 : ℝ))
  · ext i
    simp
  · ext i j
    cases i
    cases j
    norm_num [defectProjection_apply, dotProduct]

end SquareIce.ZeroMode

#check @SquareIce.ZeroMode.defectProjection
#check @SquareIce.ZeroMode.defectProjection_apply
#check @SquareIce.ZeroMode.defectProjection_mulVec
#check @SquareIce.ZeroMode.defectProjection_mul_self
#check @SquareIce.ZeroMode.defectProjection_mulVec_u
#check @SquareIce.ZeroMode.eq_normalized_smul_of_mulVec_eq_zero
#check @SquareIce.ZeroMode.kernel_eq_span_of_left_defect
#check @SquareIce.ZeroMode.rightVector_ne_zero
#check @SquareIce.ZeroMode.finrank_kernel_eq_one_of_left_defect
#check @SquareIce.ZeroMode.rank_add_one_of_left_defect
#check @SquareIce.ZeroMode.unit_zero_kernel

#print axioms SquareIce.ZeroMode.defectProjection
#print axioms SquareIce.ZeroMode.defectProjection_apply
#print axioms SquareIce.ZeroMode.defectProjection_mulVec
#print axioms SquareIce.ZeroMode.defectProjection_mul_self
#print axioms SquareIce.ZeroMode.defectProjection_mulVec_u
#print axioms SquareIce.ZeroMode.eq_normalized_smul_of_mulVec_eq_zero
#print axioms SquareIce.ZeroMode.kernel_eq_span_of_left_defect
#print axioms SquareIce.ZeroMode.rightVector_ne_zero
#print axioms SquareIce.ZeroMode.finrank_kernel_eq_one_of_left_defect
#print axioms SquareIce.ZeroMode.rank_add_one_of_left_defect
#print axioms SquareIce.ZeroMode.unit_zero_kernel
