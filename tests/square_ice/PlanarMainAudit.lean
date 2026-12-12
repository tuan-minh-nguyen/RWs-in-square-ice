import SquareIce.Analysis.PlanarDriftOffset
import SquareIce.Analysis.PlanarLocalLimit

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

-- PlanarDriftMaximal
#print axioms SquareIce.FiniteCell.ShortInterval.common_clipped_divergence_probability
#print axioms SquareIce.FiniteCell.ShortInterval.common_drift_max_probability

-- PlanarCurrentSummability
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_current_tails

-- PlanarCurrentDecay
#print axioms SquareIce.FiniteCell.ShortInterval.summable_occupationScale_exp_neg
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_qfreed
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_qfreed_energy

-- PlanarDriftSummability
#print axioms SquareIce.FiniteCell.ShortInterval.commonJumpDrift_coordinate
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_drift

-- PlanarCorrectorExit
#print axioms SquareIce.FiniteCell.ShortInterval.commonVector_qmart
#print axioms SquareIce.FiniteCell.ShortInterval.common_exit_subset
#print axioms SquareIce.FiniteCell.ShortInterval.common_walk_comparison

-- PlanarCorrectorMaximum
#print axioms SquareIce.FiniteCell.ShortInterval.commonCorrectorEvent_le

-- PlanarCorrectorSummability
#print axioms SquareIce.FiniteCell.ShortInterval.summable_planar_corrector_event
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_corrector_maximum

-- PlanarCorrectorComparison
#print axioms SquareIce.FiniteCell.ShortInterval.eventually_one_le_planarSpatialScale
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_walk_comparison
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_remove_corrector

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

-- PlanarCompensatedAdd
#print axioms SquareIce.FiniteCell.ShortInterval.commonGradient_add
#print axioms SquareIce.FiniteCell.ShortInterval.commonSignedJump_add
#print axioms SquareIce.FiniteCell.ShortInterval.commonJumpDrift_add
#print axioms SquareIce.FiniteCell.ShortInterval.commonCompensatedSum_add
#print axioms SquareIce.FiniteCell.ShortInterval.diagonal_jumpDatum
#print axioms SquareIce.FiniteCell.ShortInterval.commonCompensatedSum_diagonal

-- PlanarCovariation
#print axioms SquareIce.FiniteCell.ShortInterval.continuous_dyadicCovariation
#print axioms SquareIce.FiniteCell.ShortInterval.dyadicCovariation_zero
#print axioms SquareIce.FiniteCell.ShortInterval.variation_dyadicCovariation
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_dyadicCovariation
#print axioms SquareIce.FiniteCell.ShortInterval.dyadicCovariation_jump_condition
#print axioms SquareIce.FiniteCell.ShortInterval.ae_dyadicCovariation_convergence

-- PlanarMartingalePath
#print axioms SquareIce.FiniteCell.ShortInterval.continuous_commonOccupation
#print axioms SquareIce.FiniteCell.ShortInterval.commonCompensatedPath_cadlag
#print axioms SquareIce.FiniteCell.ShortInterval.dyadicMartingale_zero
#print axioms SquareIce.FiniteCell.ShortInterval.dyadicMartingale_cadlag
#print axioms SquareIce.FiniteCell.ShortInterval.dyadicMaxJumpSquare_eq
#print axioms SquareIce.FiniteCell.ShortInterval.ae_dyadic_jump_limit_all

-- PlanarRealTimeFiltration
#print axioms SquareIce.FullPlaneWalk.realTimeStratumPast_eq_completedJump
#print axioms SquareIce.FullPlaneWalk.realTimePreStoppingMeasurableSpace_mono
#print axioms SquareIce.FullPlaneWalk.stronglyMeasurable_realTimeWalk_of_strata

-- PlanarRealTimeProjection
#print axioms SquareIce.FullPlaneWalk.martingale_realTimeWalk_of_projection

-- PlanarCurrentMartingale
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.stronglyAdapted_qfbForwardResidual
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.qfbForwardResidual_zero
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.memLp_qfbForwardResidual
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.martingale_qfbForwardResidual

-- PlanarStoppedSquare
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.integrable_qfbStoppedSquare
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.qfbStoppedSquare_eq_condExp_terminal
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.integrable_qfbForwardResidual_sq_sub
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.condExp_qfbStoppedSquare_sub

-- PlanarCurrentSquare
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.stronglyAdapted_qfbCurrentOccupation
#print axioms SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.martingale_qfbForwardResidual_sq_sub

-- PlanarMartingale
#print axioms SquareIce.FiniteCell.ShortInterval.martingale_commonCompensatedSum
#print axioms SquareIce.FiniteCell.ShortInterval.memLp_commonCompensatedSum
#print axioms SquareIce.FiniteCell.ShortInterval.martingale_commonCompensatedSum_sq_sub

-- PlanarScaledMartingale
#print axioms SquareIce.FiniteCell.ShortInterval.planarCoordinate_dyadicMartingale
#print axioms SquareIce.FiniteCell.ShortInterval.martingale_dyadicMartingale
#print axioms SquareIce.FiniteCell.ShortInterval.memLp_dyadicMartingale
#print axioms SquareIce.FiniteCell.ShortInterval.martingale_dyadicMartingale_mul_sub
#print axioms SquareIce.FiniteCell.ShortInterval.integrable_dyadicCovariation
#print axioms SquareIce.FiniteCell.ShortInterval.stronglyAdapted_dyadicCovariation

-- PlanarPredictable
#print axioms SquareIce.FullPlaneWalk.isStronglyPredictable_of_continuous

-- PlanarInvariancePrinciple
#print axioms SquareIce.FiniteCell.ShortInterval.ae_compensated_brownian_limit
#print axioms SquareIce.FiniteCell.ShortInterval.planar_invariance_principle

-- PlanarLocalLimit
#print axioms SquareIce.FiniteCell.ShortInterval.rectangular_annealed_second_moments
#print axioms SquareIce.FiniteCell.ShortInterval.rectangular_quenched_invariance_principle

#print axioms SquareIce.FiniteCell.ShortInterval.measurable_clock_count
#print axioms SquareIce.FiniteCell.ShortInterval.phaseOffsetMap_surjective
#print axioms SquareIce.FiniteCell.ShortInterval.measurable_phaseOffsetMap

-- Exponential holding times and first crossings
#print axioms SquareIce.Probability.expMeasure_laplace
#print axioms SquareIce.Probability.stoppedExponential_step
#print axioms SquareIce.Probability.exponential_crossing_le

-- Full paths and the hypotheses used on the rectangular limit
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.extendTimeChange_apply
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.extendTimeChange_of_lt
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.edist_toNNReal_horizon
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.restrict_scaledInfinitePath
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.restrict_infinitePath
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.InfinitePath.eventually_notMem_closure_restrict
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.tendstoInDistribution_of_restrictions
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.tendstoInDistribution_infinitePath
#print axioms SquareIce.FullPlaneWalk.QuenchedJ1.infiniteHorizonQIP_of_qip
#print axioms SquareIce.FiniteCell.ShortInterval.OppositeCircuitBound.signed_circuit_of_arm_bound

-- We check the conclusion of Theorem 1.1 and the entries in Corollary 1.2
-- directly with a single function of the real time parameter.
open Filter MeasureTheory Set
open SquareIce.FullPlaneWalk
open scoped NNReal Topology Matrix Matrix.Norms.L2Operator
open SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
open SquareIce.OrderedRectangleCrossings
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.RealPlanarTransverseScale SquareIce.Analysis.RealPlanarSourceNormalization
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

example
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (hlim : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    {N₀ : ℕ} {B c b : ℝ} (hN₀ : 1 ≤ N₀) (hB : 1 ≤ B) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N N₀ B c b))
    {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β)
    (hcross : ∀ (d : Fin 4) (a b w ℓ : ℝ), 2 ≤ w → w ≤ ℓ → ℓ ≤ 48 * w →
      ∀ m : ℕ, (planeSpinLaw H.law : Measure PlaneSpinState)
        {s | 2 * m ≤ realOrderedCrossingCount (planeHeight s) d a b w ℓ} ≤
        ENNReal.ofReal ((1 - p ^ (ℓ / w)) ^ m))
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
          (E ∩ {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)}) ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2)) *
          (planeSpinLaw H.law : Measure PlaneSpinState) E)
    (hWhitt : ∃ M, WhittPlanarFCLT M) :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ∃ (a : ℝ → ℝ) (C : ℝ) (M : StandardPlanarBrownianModel), 1 < C ∧
      (∀ T : ℝ, 2 ≤ T → 0 < a T ∧
        C⁻¹ * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ) ≤ a T ∧
        a T ≤ C * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ)) ∧
      (∀ᵐ ω ∂(H.law : Measure Environment), TendstoInDistribution
        (fun (T : ℝ≥0) z => scaledInfinitePath T (a T) 0 z)
        atTop M.infinitePath (fun _ => independentQuenchedLaw ω 0) M.P) ∧
      TendstoInDistribution
        (fun (T : ℝ≥0) z => scaledInfinitePath T (a T) 0 (z.1, z.2.2))
        atTop M.infinitePath (fun _ => independentAnnealedLaw D 0) M.P ∧
      ∀ i j, Tendsto (fun T : ℝ≥0 =>
        normalizedFullPlaneAnnealedSecondMomentEntry D 0 (a T) T i j)
        atTop (𝓝 (if i = j then 1 else 0)) := by
  intro D
  obtain ⟨T₀, C, _, hC, hbnd, ⟨M, hq, ha⟩, ⟨_, _, _, hcov⟩⟩ :=
    rectangular_quenched_invariance_principle H U μ hμ hlim hN₀ hB hc hb hb₁
      hexplore hp hβ hcross harm hWhitt
  refine ⟨planarSpatialScale D T₀, C, M, hC, hbnd, hq, ha, ?_⟩
  intro i j
  simpa only [paperSpatialScale_planarAmplitude] using hcov i j

end SquareIce.FiniteCell.ShortInterval
