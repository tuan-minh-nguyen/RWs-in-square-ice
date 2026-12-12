import SquareIce.FiniteVolumeGibbs
import SquareIce.Probability.FullPlaneMassiveCorrector
import SquareIce.FinitePlaquetteStream
import SquareIce.TorusLimit.RectangularLimitOddComponentFiniteness
import SquareIce.Components.RealPlanarSameScaleCount
import SquareIce.Components.PhaseLocalReconstruction
import SquareIce.InfiniteVolume.PhaseFullMassiveResponse
import SquareIce.InfiniteVolume.PhaseStreamEstimates
import SquareIce.Analysis.O3MeasurableFixedCutoffUniform
import SquareIce.Analysis.PlanarTrialEstimates
import SquareIce.Analysis.PlanarMassiveComparison
import SquareIce.Analysis.PlanarCellMaximum
import SquareIce.Analysis.PlanarLocalLimit

/-! We check the proofs of the numbered results in Sections 2–6 and the
finite-volume law and massive corrector of Section 2. -/

set_option autoImplicit false
set_option warningAsError true

-- Section 2.1. Finite-volume Gibbs measure
#print axioms SquareIce.FiniteVolume.gibbsLaw_apply
#print axioms SquareIce.FiniteVolume.gibbsLaw_one

-- Proposition 2.1
#print axioms SquareIce.TorusLimit.CommonLimitConstruction.paperHeightVariance

-- Theorem 2.2
#print axioms SquareIce.FullPlaneWalk.fullPlane_scaledLaplace_eq_massiveResponse_trace_actual

-- Section 2.3. Massive corrector
#print axioms SquareIce.FullPlaneWalk.ae_massiveCorrector_equation
#print axioms SquareIce.FullPlaneWalk.integral_massiveCorrector

-- Proposition 2.3
#print axioms SquareIce.Stream.stream_identity
#print axioms SquareIce.Stream.FinitePlaquette.stream_identity

-- Proposition 3.1
#print axioms SquareIce.TorusLimit.paperComponentSigns

-- Proposition 3.2
#print axioms SquareIce.TorusLimit.exteriorSpinOfComponent_eq_evenSpin_of_mem_externalBoundary
#print axioms SquareIce.TorusLimit.exists_unique_planarComponentPotential
#print axioms SquareIce.TorusLimit.planarComponentPotential_edge_reconstruction

-- Lemma 3.3
#print axioms SquareIce.TorusLimit.O1PhysicalNesting.exists_planarPhysicalGeometry

-- Proposition 3.4
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client.exists_crossing_and_arm_tails_of_DKKLM
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client.section3SourceInputOfDKKLM

-- Lemma 3.5
#print axioms SquareIce.UnpinnedDKKLM.measure_planarComponentRadiusGt_le_of_source

-- Lemma 3.6
#print axioms SquareIce.TorusLimit.planarSameScaleCount_le_two_add_actualOrderedCrossingZ

-- Corollary 3.7
#print axioms SquareIce.TorusLimit.exists_planarSameScaleCount_tail
#print axioms SquareIce.TorusLimit.exists_uniform_planarSameScaleCount_momentBound

-- Corollary 3.8
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.iCondIndepFun_cylinder_of_evenTorusLimit
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.ae_condExp_cylinder_eq_zero_of_evenTorusLimit
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.cylinder_sub_eq_masked_height
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.abs_cylinder_sub_le_one

-- Proposition 3.9
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.exists_planarBand_and_cutoff_moment_bounds_of_source

-- Corollary 3.10
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.planarCutoff_mul_eq_zero_of_dist_of_evenTorusLimit

-- Proposition 3.11
#print axioms SquareIce.TorusLimit.phaseProtectiveEvent_factorsThrough
#print axioms SquareIce.TorusLimit.component_eq_of_phaseArrowRecord_eq
#print axioms SquareIce.TorusLimit.measure_phaseConditional_protectiveEvent_compl_le_of_source

-- Proposition 3.12
#print axioms SquareIce.RaySpinka.ProtectedIteration.SourceProcess.conditionalLocalMixing_of_annulus_estimates

-- Proposition 4.1
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.phaseFullMassiveStreamCorrector_eq_evenLift
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.phaseFullMassiveStreamResponse_eq_two_re_inner
#print axioms SquareIce.InfiniteVolume.StationaryModel.fullMassiveResponse_eq_two_re_inner_resolvent

-- Proposition 4.2
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.phaseMassiveStreamResponse_bounds_variational
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.tendsto_planarRadiusStreamOperator
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.tendsto_planarRadiusStreamForcing
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.tendsto_planarRadiusMassiveResponse

-- Lemma 4.3
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.phaseStreamFour_first_face
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.phaseStreamFour_second
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.phaseStreamFour_eq_bounded

-- Lemma 4.4
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector.norm_correctorOne_vector_massUniform
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector.norm_correctorTwo_vector_massUniform
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.norm_streamCorrectorOne_le_of_one_lt_lt_top
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.norm_streamCorrectorTwo_le_of_one_lt_lt_top
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3.streamGradientEqMul3OneFiniteP
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3.streamGradientEqMul3TwoFiniteP

-- Proposition 5.1
#print axioms SquareIce.FiniteCell.Grid.grid_celfree
#print axioms SquareIce.FiniteCell.Grid.grid_dualCoarse_le_coarse
#print axioms SquareIce.FiniteCell.Grid.grid_celj

-- Proposition 5.2
#print axioms SquareIce.FiniteCell.Grid.exists_measurable_fixedCutoff_uniform_contraction
#print axioms SquareIce.FiniteCell.Grid.integral_dualCellEnergy_le_of_stationary
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.exists_radius_fixedCutoff_contraction

-- Proposition 5.3
#print axioms SquareIce.FiniteCell.Perturbation.celgaug
#print axioms SquareIce.CellGrid.Rect.celosc2_grid

-- Proposition 6.1
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.cellData_raw_mean_scalar
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_short_radius_comparison_of_balanced_limit

-- Proposition 6.2
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_long_radius_comparison_of_balanced_limit

-- Lemma 6.3
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.exists_planarAverages_spectralDensity
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.exists_long_planar_transverseEnergy

-- Lemma 6.4
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.exists_planar_scalar_at_width

-- Lemma 6.5
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_trial_insertion
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_scalar_and_insertion

-- Proposition 6.6
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_eventually_cell_bounds

-- Proposition 6.7
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_eventually_massive_comparison

-- Proposition 6.8
#print axioms SquareIce.Analysis.RealPlanarSourceNormalization.exists_qheight_planarCumulativeEnergy_of_source

-- Proposition 6.9
#print axioms SquareIce.FiniteCell.ShortInterval.exists_rectangular_rate_one

-- Lemma 6.10
#print axioms SquareIce.Analysis.GridComplexCellContinuation.gridDatumForm_differentiableOn
#print axioms SquareIce.Analysis.GridComplexCellContinuation.gridDatumForm_ofReal
#print axioms SquareIce.Analysis.GridComplexCellContinuation.gridCoarseContinuation_uniform_bound

-- Lemma 6.11
#print axioms SquareIce.FiniteCell.ShortInterval.cell_maximum_of_adjacent
#print axioms SquareIce.FiniteCell.ShortInterval.ae_planar_cell_maximum

-- Proposition 6.12
#print axioms SquareIce.FiniteCell.ShortInterval.planar_cell_divergence
#print axioms SquareIce.FiniteCell.ShortInterval.planar_local_divergence
#print axioms SquareIce.FiniteCell.ShortInterval.planar_local_base_agreement
#print axioms SquareIce.FiniteCell.ShortInterval.exists_rectangular_local_estimates

-- Proposition 6.13
#print axioms SquareIce.FiniteCell.ShortInterval.planar_occupation_estimate
#print axioms SquareIce.FiniteCell.ShortInterval.PlanarOccupationEstimate.simultaneous

-- Lemma 6.14
#print axioms SquareIce.FiniteCell.ShortInterval.planar_drift_estimate
#print axioms SquareIce.FiniteCell.ShortInterval.exists_rectangular_occupation_and_drift

section
open MeasureTheory SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale

-- We check the direction, integer part and factor of two in Proposition 6.8.
example {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (A : SquareIce.UnpinnedDKKLM.SourceInput D μ arrows height) (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4 ≤ r →
      |planarCumulativeEnergy D r - 2 * (∫ ω, ((SquareIce.normalizedHeight ω (⌊r⌋, 0) : ℝ) -
        SquareIce.normalizedHeight ω 0) ^ 2 ∂D.π)| ≤ C :=
  SquareIce.Analysis.RealPlanarSourceNormalization.exists_qheight_planarCumulativeEnergy_of_source A S

end
