import SquareIce.Analysis.PlanarDriftOffset
import SquareIce.Analysis.PlanarLocalLimit
import SquareIce.Analysis.PlanarCorrectorRemoval

set_option autoImplicit false
set_option warningAsError true

-- PlanarDriftOffset
#print axioms SquareIce.FiniteCell.ShortInterval.bounded_planarDriftCurrent

-- PlanarOccupationScales
#print axioms SquareIce.FiniteCell.ShortInterval.summable_occupationScale_rpow

-- PlanarCommonStationary
#print axioms SquareIce.FiniteCell.ShortInterval.stationary_arrows_of_integral
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_commonState

-- PlanarDivergenceMoment
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonDivergence
#print axioms SquareIce.FiniteCell.ShortInterval.common_divergence_second_moment
#print axioms SquareIce.FiniteCell.ShortInterval.common_divergence_probability

-- PlanarDivergenceEstimate
#print axioms SquareIce.FiniteCell.ShortInterval.commonDensity_integrable
#print axioms SquareIce.FiniteCell.ShortInterval.common_drift_current_integral_le
#print axioms SquareIce.FiniteCell.ShortInterval.exists_common_divergence_bound

-- PlanarOmittedSummability
#print axioms SquareIce.FiniteCell.ShortInterval.commonOccupation_eighth_probability
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_omitted_forcing

-- PlanarBracketBound
#print axioms SquareIce.FiniteCell.ShortInterval.commonBracketDensity_nonneg
#print axioms SquareIce.FiniteCell.ShortInterval.commonDensity_nonneg
#print axioms SquareIce.FiniteCell.ShortInterval.commonBracketError_le
#print axioms SquareIce.FiniteCell.ShortInterval.monotone_commonOccupation
#print axioms SquareIce.FiniteCell.ShortInterval.commonOccupation_bracket_le

-- PlanarBracketSummability
#print axioms SquareIce.FiniteCell.ShortInterval.common_bracket_fixed
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_bracket_cell_error
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_bracket_error

-- PlanarBracketQuenched
#print axioms SquareIce.FiniteCell.ShortInterval.ae_summable_commonQuenchedLaw
#print axioms SquareIce.FiniteCell.ShortInterval.ae_summable_common_deviation
#print axioms SquareIce.FiniteCell.ShortInterval.norm_sq_occupationDirection
#print axioms SquareIce.FiniteCell.ShortInterval.summable_bracket_polarization
#print axioms SquareIce.FiniteCell.ShortInterval.ae_summable_planar_brackets

-- PlanarJumpStationary
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_commonStepState
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_jumpCount
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_sum_jumpCount
#print axioms SquareIce.FiniteCell.ShortInterval.lintegral_commonStepState_sum

-- PlanarJumpSum
#print axioms SquareIce.FiniteCell.ShortInterval.commonSignedJump_sq_sum
#print axioms SquareIce.FiniteCell.ShortInterval.commonJumpDrift_eq
#print axioms SquareIce.FiniteCell.ShortInterval.commonSignedJump_eq
#print axioms SquareIce.FiniteCell.ShortInterval.commonJumpSum_eq
#print axioms SquareIce.FiniteCell.ShortInterval.common_qmart

-- PlanarJumpFourth
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonSignedJump
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonJumpDrift
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonStepJump
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonCompensatedSum
#print axioms SquareIce.FiniteCell.ShortInterval.commonCompensatedPath_jump
#print axioms SquareIce.FiniteCell.ShortInterval.commonCompensatedPath_no_jump
#print axioms SquareIce.FiniteCell.ShortInterval.commonJumpSquare_eq
#print axioms SquareIce.FiniteCell.ShortInterval.commonJumpSquare_nonneg
#print axioms SquareIce.FiniteCell.ShortInterval.commonFourthJumpSum_nonneg
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonJumpSquare
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonFourthJumpSum
#print axioms SquareIce.FiniteCell.ShortInterval.integrable_commonFourthJumpSum
#print axioms SquareIce.FiniteCell.ShortInterval.integral_commonFourthJumpSum_le

-- PlanarJumpSummability
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonMaxJumpSquare
#print axioms SquareIce.FiniteCell.ShortInterval.commonMaxJumpSquare_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.planarJumpFourth_nonneg
#print axioms SquareIce.FiniteCell.ShortInterval.planarJumpMaximum_nonneg
#print axioms SquareIce.FiniteCell.ShortInterval.planarJumpMaximum_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.integrable_planarJumpFourth
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_fourth_jump
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_jump_limit
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_jump_limit_all

-- PlanarCovarianceMoments
#print axioms SquareIce.FiniteCell.ShortInterval.integral_of_nonneg_bound
#print axioms SquareIce.FiniteCell.ShortInterval.integral_commonPotential_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.exists_commonOmittedForcing_second
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_bracket_density
#print axioms SquareIce.FiniteCell.ShortInterval.common_bracket_mean_bound

-- PlanarCovarianceIsometry
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_bounded_doubledGradient
#print axioms SquareIce.FiniteCell.ShortInterval.commonBracketDensity_eq_doubledGradient
#print axioms SquareIce.FiniteCell.ShortInterval.commonCompensatedSum_eq_doubledGradient
#print axioms SquareIce.FiniteCell.ShortInterval.integral_commonCompensatedSum_sq

-- PlanarCovarianceComparison
#print axioms SquareIce.FiniteCell.ShortInterval.projectedPosition_second_bound

-- PlanarCovariance
#print axioms SquareIce.FiniteCell.ShortInterval.planar_normalized_identity_covariance

-- PlanarLocalLimit
#print axioms SquareIce.FiniteCell.ShortInterval.rectangular_annealed_second_moments

-- PlanarCorrectorMaximum
#print axioms SquareIce.FiniteCell.ShortInterval.commonCorrectorEvent_le

-- PlanarCorrectorSummability
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_corrector_event
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_corrector_maximum

-- PlanarCorrectorExit
#print axioms SquareIce.FiniteCell.ShortInterval.commonVector_qmart
#print axioms SquareIce.FiniteCell.ShortInterval.common_exit_subset
#print axioms SquareIce.FiniteCell.ShortInterval.common_walk_comparison

-- PlanarCorrectorComparison
#print axioms SquareIce.FiniteCell.ShortInterval.eventually_one_le_planarSpatialScale
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_walk_comparison
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_remove_corrector

-- PlanarCurrentClock
#print axioms SquareIce.FiniteCell.ShortInterval.currentScore_at_time
#print axioms SquareIce.FiniteCell.ShortInterval.exists_currentScore_of_forward_excess

-- PlanarCurrentExponential
#print axioms SquareIce.FiniteCell.ShortInterval.current_exponential_step
#print axioms SquareIce.FiniteCell.ShortInterval.currentScore_one_le

-- PlanarCurrentMaximal
#print axioms SquareIce.FiniteCell.ShortInterval.currentScore_crossing_le

-- PlanarCurrentReversal
#print axioms SquareIce.FiniteCell.ShortInterval.lintegral_backward_endpoint_bracket_le_adjoint
#print axioms SquareIce.FiniteCell.ShortInterval.backward_bracket_crossing_le
#print axioms SquareIce.FiniteCell.ShortInterval.divergence_bracket_crossing_le

-- PlanarCurrentCrossing
#print axioms SquareIce.FiniteCell.ShortInterval.forward_current_exponential_le
#print axioms SquareIce.FiniteCell.ShortInterval.divergence_bracket_exponential_le
#print axioms SquareIce.FiniteCell.ShortInterval.planar_qfreed

-- PlanarCurrentCommon
#print axioms SquareIce.FiniteCell.ShortInterval.common_qfreed

-- PlanarCurrentTruncation
#print axioms SquareIce.FiniteCell.ShortInterval.lintegral_commonOccupation
#print axioms SquareIce.FiniteCell.ShortInterval.common_occupation_max_le
#print axioms SquareIce.FiniteCell.ShortInterval.common_truncation_probability
#print axioms SquareIce.FiniteCell.ShortInterval.common_clipped_energy_le
#print axioms SquareIce.FiniteCell.ShortInterval.common_clipped_energy_probability

-- PlanarCurrentSummability
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_current_tails

-- PlanarCurrentDecay
#print axioms SquareIce.FiniteCell.ShortInterval.summable_occupationScale_exp_neg
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_qfreed
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_qfreed_energy

-- PlanarDriftMaximal
#print axioms SquareIce.FiniteCell.ShortInterval.common_clipped_divergence_probability
#print axioms SquareIce.FiniteCell.ShortInterval.common_drift_max_probability

-- PlanarDriftSummability
#print axioms SquareIce.FiniteCell.ShortInterval.commonJumpDrift_coordinate
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_drift

-- PlanarDriftQuenched
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_vector_drift
#print axioms SquareIce.FiniteCell.ShortInterval.ae_summable_planar_drift

-- PlanarCompensatedMaximum
#print axioms SquareIce.FiniteCell.ShortInterval.common_compensated_exponential_le
#print axioms SquareIce.FiniteCell.ShortInterval.common_compensated_maximum_le
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_compensated_maximum

-- PlanarUniformApproximation
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_uniform_approximation

-- PlanarCompensatedPath
#print axioms SquareIce.FiniteCell.ShortInterval.continuous_add_drift
#print axioms SquareIce.FiniteCell.ShortInterval.scaledCompensatedPath_apply
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_occupation_on_walk
#print axioms SquareIce.FiniteCell.ShortInterval.stronglyMeasurable_scaledCompensatedPath

-- PlanarPathMapping
#print axioms SquareIce.FiniteCell.ShortInterval.tendstoInDistribution_of_pathwise

-- PlanarPathRescaling
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_scaledSquareIcePath_rescaled

-- PlanarDyadicTransfer
#print axioms SquareIce.FiniteCell.ShortInterval.quenchedLocalJ1_of_dyadic

-- PlanarQipTransfer
#print axioms SquareIce.FiniteCell.ShortInterval.qip_of_ae_dyadic

-- PlanarCorrectorRemoval
#print axioms SquareIce.FiniteCell.ShortInterval.qip_of_compensated_limit

#print axioms SquareIce.FiniteCell.ShortInterval.measurable_clock_count
#print axioms SquareIce.FiniteCell.ShortInterval.phaseOffsetMap_surjective
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_phaseOffsetMap

-- Exponential holding times and first crossings
#print axioms SquareIce.Probability.expMeasure_laplace
#print axioms SquareIce.Probability.stoppedExponential_step
#print axioms SquareIce.Probability.exponential_crossing_le
