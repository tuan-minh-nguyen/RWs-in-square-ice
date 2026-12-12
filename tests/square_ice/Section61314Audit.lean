import SquareIce.Analysis.PlanarLocalLimit
import SquareIce.Analysis.PlanarNormalization
import SquareIce.Analysis.PlanarCommonBracket
import SquareIce.Analysis.PlanarCommonStationary
import SquareIce.Analysis.PlanarOccupationMeasurable

set_option autoImplicit false
set_option warningAsError true

-- PlanarMassiveTail
#print axioms SquareIce.FiniteCell.ShortInterval.lpNorm_fourth_pow
#print axioms SquareIce.FiniteCell.ShortInterval.exists_lpNorm_planar_massive_tail

-- PlanarRateComparison
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_common_rate_bound_large
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_rate_one_large

-- PlanarRateLimit
#print axioms SquareIce.FiniteCell.ShortInterval.rectangular_section_six_inputs

-- PlanarOccupationScalesBase
#print axioms SquareIce.FiniteCell.ShortInterval.occupationSide_isLeast
#print axioms SquareIce.FiniteCell.ShortInterval.occupationSide_pos
#print axioms SquareIce.FiniteCell.ShortInterval.occupationSide_odd
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_real_energy_bounds
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_planar_amplitude
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_occupation_radius
#print axioms SquareIce.FiniteCell.ShortInterval.eventually_occupationSide_bounds
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_occupationSide
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_occupationIndex
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_occupationScale
#print axioms SquareIce.FiniteCell.ShortInterval.exists_occupation_energy_error
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_occupationScale_ratio
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_occupationSpatialScale_ratio

-- PlanarOccupationScales
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_occupation_scales
#print axioms SquareIce.FiniteCell.ShortInterval.summable_occupationScale_neg_twelve
#print axioms SquareIce.FiniteCell.ShortInterval.exists_occupation_log_decay

-- PlanarOccupationScalesSpacing
#print axioms SquareIce.FiniteCell.ShortInterval.exists_occupation_spacing

-- PlanarOccupationMixing
#print axioms SquareIce.FiniteCell.ShortInterval.exists_occupation_covariance_bound

-- PlanarOccupationAverage
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.avg_mono
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.avg_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.abs_avg_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.avg_sub_const
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.avg_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.measurable_avg
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_avg
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.sq_int
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.avg_sq_integral_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_avg_sq_le_of_offdiag
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.measurable_shiftAverage
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.abs_shiftAverage_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_shiftAverage_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.offsetCast_offsetPoint
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_shiftAverage_offset
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.offset_local

-- PlanarLocalGradient
#print axioms SquareIce.FiniteCell.ShortInterval.tiledGradientData_eq_augmentedPotential

-- PlanarLocalBracketIncidence
#print axioms SquareIce.FiniteCell.ShortInterval.incidentEdgeSum_sq
#print axioms SquareIce.FiniteCell.ShortInterval.incidentEdgeSum_difference_sq_le

-- PlanarLocalBracket
#print axioms SquareIce.FiniteCell.ShortInterval.extended_densities_eq_incident
#print axioms SquareIce.FiniteCell.ShortInterval.augmented_residual_incident_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.augmented_localGradient_sq
#print axioms SquareIce.FiniteCell.ShortInterval.planar_qbrack
#print axioms SquareIce.FiniteCell.ShortInterval.planar_bracket_translate

-- PlanarDriftHeight
#print axioms SquareIce.FiniteCell.ShortInterval.omittedHeight_translate
#print axioms SquareIce.FiniteCell.ShortInterval.eventual_omitted_cell_zero

-- PlanarDriftCurrent
#print axioms SquareIce.FiniteCell.ShortInterval.centeredOmittedHeight_translate
#print axioms SquareIce.FiniteCell.ShortInterval.planarDriftCurrent_translate
#print axioms SquareIce.FiniteCell.ShortInterval.planar_drift_decomposition

-- PlanarDriftTail
#print axioms SquareIce.FiniteCell.ShortInterval.omittedCellMap_sub_le
#print axioms SquareIce.FiniteCell.ShortInterval.exists_omittedCell_lpNorm_bound

-- PlanarOccupationGrid
#print axioms SquareIce.FiniteCell.ShortInterval.occupation_grid_le
#print axioms SquareIce.FiniteCell.ShortInterval.eventually_occupation_grid
#print axioms SquareIce.FiniteCell.ShortInterval.occupation_grid_cost

-- PlanarOccupationVariance
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.samplePoint_separated
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.exists_spatial_variance_bound

-- PlanarOccupationTruncation
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.occupation_fixed_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.occupation_uniform_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.abs_clip_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.clip_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.abs_sub_clip_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.measurable_clip
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_abs_sub_clip_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_clip_sq_le

-- PlanarOccupationOffset
#print axioms SquareIce.FiniteCell.ShortInterval.phaseOffsetMap_arrows
#print axioms SquareIce.FiniteCell.ShortInterval.phaseOffsetMap_translate
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_phaseOffsetMap

-- PlanarLocalObservables
#print axioms SquareIce.FiniteCell.ShortInterval.planar_vertex_measurable_bounded
#print axioms SquareIce.FiniteCell.ShortInterval.planar_edge_measurable_bounded
#print axioms SquareIce.FiniteCell.ShortInterval.planar_densities_nonneg
#print axioms SquareIce.FiniteCell.ShortInterval.cellPotential_linear
#print axioms SquareIce.FiniteCell.ShortInterval.augmentedTiledPotential_eq_sum

-- PlanarOccupationDensities
#print axioms SquareIce.FiniteCell.ShortInterval.occupationDensity_means
#print axioms SquareIce.FiniteCell.ShortInterval.occupationDensity_estimates

-- PlanarDriftOffset
#print axioms SquareIce.FiniteCell.ShortInterval.planarDriftCurrent_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_planarDriftCurrent
#print axioms SquareIce.FiniteCell.ShortInterval.integral_planarDriftCurrent_sq_le

-- PlanarDriftEnergy
#print axioms SquareIce.FiniteCell.ShortInterval.exists_integral_planarDriftCurrent_sq_bound

-- PlanarOccupationScalar
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.pathIntegral_add
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.pathIntegral_const
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.pathIntegral_mono
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.pathIntegral_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.pathIntegral_integrable
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_pathIntegral
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.scalar_second_moment
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.scalar_abs_moment

-- PlanarOccupationCurrent
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_add_sq_le
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.divergence_second_moment
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.integral_of_divergence

-- PlanarOccupationTransport
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.segmentSum_sub
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.segmentSum_measurable
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.segmentSum_abs
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.segmentSum_sq
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.exists_transport_current

-- PlanarOccupationBound
#print axioms SquareIce.FiniteCell.ShortInterval.Occupation.exists_local_occupation_bound

-- PlanarOccupationParameters
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_occupation_parameters

-- PlanarCommonEnvironment
#print axioms SquareIce.FiniteCell.ShortInterval.commonTranslate_zero
#print axioms SquareIce.FiniteCell.ShortInterval.commonTranslate_add
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_commonOffsets
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_commonTranslate
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_commonProjection
#print axioms SquareIce.FiniteCell.ShortInterval.commonProjection_translate
#print axioms SquareIce.FiniteCell.ShortInterval.commonWalk_apply
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_walkProjection
#print axioms SquareIce.FiniteCell.ShortInterval.singleWalk_apply
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_commonProjectionPath
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_phaseOffsetPath

-- PlanarCommonOccupation
#print axioms SquareIce.FiniteCell.ShortInterval.measure_phaseOffsetPath
#print axioms SquareIce.FiniteCell.ShortInterval.commonDensity_mean
#print axioms SquareIce.FiniteCell.ShortInterval.common_projection_occupation
#print axioms SquareIce.FiniteCell.ShortInterval.common_occupation_le
#print axioms SquareIce.FiniteCell.ShortInterval.commonDensity_bounds
#print axioms SquareIce.FiniteCell.ShortInterval.common_occupation_good

-- PlanarOccupationEstimate
#print axioms SquareIce.FiniteCell.ShortInterval.planar_occupation_estimate

-- PlanarDriftScales
#print axioms SquareIce.FiniteCell.ShortInterval.one_le_log_two_add_scale
#print axioms SquareIce.FiniteCell.ShortInterval.exists_drift_scales

-- PlanarDriftBand
#print axioms SquareIce.FiniteCell.ShortInterval.drift_lpNorm_eighth
#print axioms SquareIce.FiniteCell.ShortInterval.driftBand_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.exists_driftBand_bound

-- PlanarDriftIncrement
#print axioms SquareIce.FiniteCell.ShortInterval.omittedIncrement_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.exists_omittedIncrement_bound

-- PlanarDriftAverages
#print axioms SquareIce.FiniteCell.ShortInterval.planarOmittedForcing_eq_average
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planarOmittedForcing_decomposition

-- PlanarDriftEighth
#print axioms SquareIce.FiniteCell.ShortInterval.exists_phase_occupation_eighth
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_planarOmittedForcing
#print axioms SquareIce.FiniteCell.ShortInterval.planarOmittedForcing_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planarOmittedForcing_eighth

-- PlanarCommonPhase
#print axioms SquareIce.FiniteCell.ShortInterval.common_phase_eighth

-- PlanarOccupationSimultaneous
#print axioms SquareIce.FiniteCell.ShortInterval.norm_occupationDirection_le
#print axioms SquareIce.FiniteCell.ShortInterval.PlanarOccupationEstimate.simultaneous

-- PlanarCommonDrift
#print axioms SquareIce.FiniteCell.ShortInterval.commonPotential_eq_sum
#print axioms SquareIce.FiniteCell.ShortInterval.commonPotential_translate
#print axioms SquareIce.FiniteCell.ShortInterval.commonResidual_eq_edge
#print axioms SquareIce.FiniteCell.ShortInterval.commonResidual_translate
#print axioms SquareIce.FiniteCell.ShortInterval.commonDriftCurrent_translate
#print axioms SquareIce.FiniteCell.ShortInterval.common_corrected_drift
#print axioms SquareIce.FiniteCell.ShortInterval.common_drift_decomposition_linear
#print axioms SquareIce.FiniteCell.ShortInterval.common_drift_decomposition
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonProjection
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonPotential
#print axioms SquareIce.FiniteCell.ShortInterval.commonPotential_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonResidual
#print axioms SquareIce.FiniteCell.ShortInterval.commonResidual_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonDriftCurrent
#print axioms SquareIce.FiniteCell.ShortInterval.commonDriftCurrent_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.integral_commonDriftCurrent_sq
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonOmittedForcing
#print axioms SquareIce.FiniteCell.ShortInterval.commonOmittedForcing_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.exists_commonDriftCurrent_bound

-- PlanarDriftEstimate
#print axioms SquareIce.FiniteCell.ShortInterval.planar_drift_estimate

-- PlanarOccupationAndDrift
#print axioms SquareIce.FiniteCell.ShortInterval.planar_occupation_and_drift

-- PlanarCommonBracket
#print axioms SquareIce.FiniteCell.ShortInterval.commonGradient_eq_potential
#print axioms SquareIce.FiniteCell.ShortInterval.commonGradient_translate
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonGradient
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonBracketCurrent
#print axioms SquareIce.FiniteCell.ShortInterval.commonBracketCurrent_sq
#print axioms SquareIce.FiniteCell.ShortInterval.commonBracketCurrent_memLp
#print axioms SquareIce.FiniteCell.ShortInterval.common_qz
#print axioms SquareIce.FiniteCell.ShortInterval.commonBracket_translate
#print axioms SquareIce.FiniteCell.ShortInterval.common_qbrack
#print axioms SquareIce.FiniteCell.ShortInterval.integral_commonBracketCurrent_sq_sum_le
#print axioms SquareIce.FiniteCell.ShortInterval.integral_commonResidual_fourth_sum_le

-- PlanarNormalization
#print axioms SquareIce.FiniteCell.ShortInterval.paperSpatialScale_planarAmplitude
#print axioms SquareIce.FiniteCell.ShortInterval.planarSpatialScale_eq
#print axioms SquareIce.FiniteCell.ShortInterval.eventually_planarSpatialScale_eq
#print axioms SquareIce.FiniteCell.ShortInterval.planarSpatialScale_of_lt
#print axioms SquareIce.FiniteCell.ShortInterval.planarSpatialScale_of_le
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_spatial_scale
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_planar_energy
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_planar_energy_ratio
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_planarSpatialScale_ratio
#print axioms SquareIce.FiniteCell.ShortInterval.tendstoUniformlyOn_planarSpatialScale_ratio
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_planarSpatialScale_height
#print axioms SquareIce.FiniteCell.ShortInterval.tendsto_planarSpatialScale_dyadic
#print axioms SquareIce.FiniteCell.ShortInterval.tendstoUniformlyOn_planarSpatialScale_dyadic

-- PlanarCommonStationary
#print axioms SquareIce.FiniteCell.ShortInterval.measurePreserving_commonTimeState

-- PlanarOccupationMeasurable
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_commonOccupation
#print axioms SquareIce.FiniteCell.ShortInterval.continuousOn_commonOccupation
#print axioms SquareIce.FiniteCell.ShortInterval.measurableSet_occupationEvent

-- PlanarLocalLimit
#print axioms SquareIce.FiniteCell.ShortInterval.exists_rectangular_occupation_and_drift
#print axioms SquareIce.FiniteCell.ShortInterval.exists_rectangular_normalization
