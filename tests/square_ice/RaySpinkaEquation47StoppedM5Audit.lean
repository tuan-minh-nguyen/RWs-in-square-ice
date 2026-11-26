import SquareIce.Probability.RaySpinkaEquation47StoppedM5Client

namespace SquareIce.RaySpinka.Equation47M5

#check @integral_exp_mul_deriv
#check @integral_exp_mul_Ioi_zero
#check @lintegral_exp_sub_one_le_of_tail
#check @integrable_exp_mul_and_mgf_le_of_tail
#check @real_tail_of_nat_odd_threshold
#check @integrable_exp_mul_and_mgf_le_of_nat_odd_threshold
#check @BoundedKernelMGF
#check @BoundedKernelMGF.mk
#check @BoundedKernelMGF.measurable_X
#check @BoundedKernelMGF.nonneg_B
#check @BoundedKernelMGF.integrable_exp_mul
#check @BoundedKernelMGF.mgf_le
#check @BoundedKernelMGF.ae_integrable_exp_mul
#check @BoundedKernelMGF.ae_integrable_exp_add_compProd
#check @BoundedKernelMGF.integrable_exp_add_compProd
#check @BoundedKernelMGF.add_compProd
#check @BoundedKernelMGF.prodMkLeft_compProd
#check @BoundedKernelMGF.add_comp
#check @HasMGFBound
#check @HasMGFBound.mk
#check @HasMGFBound.measurable_X
#check @HasMGFBound.nonneg_B
#check @HasMGFBound.integrable_exp_mul
#check @HasMGFBound.mgf_le
#check @hasMGFBound_iff_kernel
#check @HasMGFBound.of_map
#check @HasMGFBound.trim
#check @HasMGFBound.zero
#check @HasCondMGFBound
#check @HasMGFBound.add_of_hasCondMGFBound
#check @HasMGFBound.sum_of_hasCondMGFBound
#check @HasMGFBound.measureReal_sum_ge_le_of_hasCondMGFBound
#check @vertexAnnulus
#check @DyadicSixLoop
#check @large_dyadic_loss_or_no_sixLoop
#check @measureReal_large_dyadic_loss_le
#check @measureReal_large_dyadic_loss_le_two_mul_exp
#check @condExpKernel_large_dyadic_loss_le_two_mul_exp
#check @hasCondMGFBound_of_nat_odd_threshold
#check @hasCondMGFBound_dyadic_loss_of_annulus_estimates
#check @shiftedLoss
#check @shiftedCap
#check @shiftedLoss_stronglyAdapted
#check @sum_range_shiftedLoss
#check @prod_range_shiftedCap
#check @measureReal_sum_loss_le_exp_mul_pow
#check @exp_neg_mul_pow_le_exp_of_nat_le
#check @measureReal_sum_loss_le_exp_of_nat_le
#check @measureReal_dyadic_loss_le_exp_of_annulus_estimates
#check @StoppedStepSpec
#check @StoppedStepSpec.noFirst
#check @StoppedStepSpec.noSecond
#check @StoppedStepSpec.next
#check @StoppedStepSpec.stopped
#check @stoppedDyadicLoss
#check @stopped_exponent_sub_eq_cast_loss
#check @stopped_exponent_sub_eq_stopped_loss
#check @stopped_large_dyadic_loss_or_no_sixLoop
#check @measureReal_stopped_large_loss_le_two_mul_exp
#check @hasCondMGFBound_stopped_loss_of_annulus_estimates
#check @stopped_sum_cast_loss_eq_exponent_sub
#check @stopped_sum_cast_loss_eq_initial_add_one_of_failure
#check @stopped_real_sum_eq_initial_add_one_of_failure
#check @measureReal_stopped_failure_le_exp_of_annulus_estimates
#check @measureReal_two_loss_le_exp_mul_sq
#print axioms integral_exp_mul_deriv
#print axioms integral_exp_mul_Ioi_zero
#print axioms lintegral_exp_sub_one_le_of_tail
#print axioms integrable_exp_mul_and_mgf_le_of_tail
#print axioms real_tail_of_nat_odd_threshold
#print axioms integrable_exp_mul_and_mgf_le_of_nat_odd_threshold
#print axioms BoundedKernelMGF
#print axioms BoundedKernelMGF.mk
#print axioms BoundedKernelMGF.measurable_X
#print axioms BoundedKernelMGF.nonneg_B
#print axioms BoundedKernelMGF.integrable_exp_mul
#print axioms BoundedKernelMGF.mgf_le
#print axioms BoundedKernelMGF.ae_integrable_exp_mul
#print axioms BoundedKernelMGF.ae_integrable_exp_add_compProd
#print axioms BoundedKernelMGF.integrable_exp_add_compProd
#print axioms BoundedKernelMGF.add_compProd
#print axioms BoundedKernelMGF.prodMkLeft_compProd
#print axioms BoundedKernelMGF.add_comp
#print axioms HasMGFBound
#print axioms HasMGFBound.mk
#print axioms HasMGFBound.measurable_X
#print axioms HasMGFBound.nonneg_B
#print axioms HasMGFBound.integrable_exp_mul
#print axioms HasMGFBound.mgf_le
#print axioms hasMGFBound_iff_kernel
#print axioms HasMGFBound.of_map
#print axioms HasMGFBound.trim
#print axioms HasMGFBound.zero
#print axioms HasCondMGFBound
#print axioms HasMGFBound.add_of_hasCondMGFBound
#print axioms HasMGFBound.sum_of_hasCondMGFBound
#print axioms HasMGFBound.measureReal_sum_ge_le_of_hasCondMGFBound
#print axioms vertexAnnulus
#print axioms DyadicSixLoop
#print axioms large_dyadic_loss_or_no_sixLoop
#print axioms measureReal_large_dyadic_loss_le
#print axioms measureReal_large_dyadic_loss_le_two_mul_exp
#print axioms condExpKernel_large_dyadic_loss_le_two_mul_exp
#print axioms hasCondMGFBound_of_nat_odd_threshold
#print axioms hasCondMGFBound_dyadic_loss_of_annulus_estimates
#print axioms shiftedLoss
#print axioms shiftedCap
#print axioms shiftedLoss_stronglyAdapted
#print axioms sum_range_shiftedLoss
#print axioms prod_range_shiftedCap
#print axioms measureReal_sum_loss_le_exp_mul_pow
#print axioms exp_neg_mul_pow_le_exp_of_nat_le
#print axioms measureReal_sum_loss_le_exp_of_nat_le
#print axioms measureReal_dyadic_loss_le_exp_of_annulus_estimates
#print axioms StoppedStepSpec
#print axioms StoppedStepSpec.noFirst
#print axioms StoppedStepSpec.noSecond
#print axioms StoppedStepSpec.next
#print axioms StoppedStepSpec.stopped
#print axioms stoppedDyadicLoss
#print axioms stopped_exponent_sub_eq_cast_loss
#print axioms stopped_exponent_sub_eq_stopped_loss
#print axioms stopped_large_dyadic_loss_or_no_sixLoop
#print axioms measureReal_stopped_large_loss_le_two_mul_exp
#print axioms hasCondMGFBound_stopped_loss_of_annulus_estimates
#print axioms stopped_sum_cast_loss_eq_exponent_sub
#print axioms stopped_sum_cast_loss_eq_initial_add_one_of_failure
#print axioms stopped_real_sum_eq_initial_add_one_of_failure
#print axioms measureReal_stopped_failure_le_exp_of_annulus_estimates
#print axioms measureReal_two_loss_le_exp_mul_sq

end SquareIce.RaySpinka.Equation47M5
