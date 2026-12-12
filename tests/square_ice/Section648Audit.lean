import SquareIce.Analysis.PlanarTrialEstimates
import SquareIce.Analysis.PlanarMassiveComparison
import SquareIce.Analysis.RealPlanarSourceNormalization

set_option autoImplicit false
set_option warningAsError true

-- Lemma 6.4
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.integral_planar_trial_eq_pure
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.exists_long_planar_scalar_comparison_all_data
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.exists_planar_scalar_at_width

-- Lemma 6.5 and the common choice of trial fields
#print axioms SquareIce.FiniteCell.ShortInterval.lower_trials_centered
#print axioms SquareIce.FiniteCell.ShortInterval.UpperEdge.inner_zero
#print axioms SquareIce.FiniteCell.ShortInterval.UpperEdge.inner_low_operator_zero
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_long_radius_comparison_with_trials
#print axioms SquareIce.FiniteCell.ShortInterval.lower_cutoff_comparison
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_lower_trial_moment
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_trial_cutoff_comparison
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_trial_insertion
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_scalar_and_insertion

-- Proposition 6.6
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_short_radius_comparison_above
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.exists_uniform_planar_leading_bounds
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_long_radius_comparison_uniform
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_initial_mean_le
#print axioms SquareIce.FiniteCell.ScaleIteration.exists_eventually_cell_bounds_of_offset
#print axioms SquareIce.FiniteCell.ScaleIteration.exists_uniform_scale_iteration
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_eventually_cell_bounds

-- Proposition 6.7
#print axioms SquareIce.FiniteCell.ShortInterval.planar_massive_cell_energy
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_massive_cell_fourth
#print axioms SquareIce.FiniteCell.ShortInterval.exists_lpNorm_planar_massive_tail_four
#print axioms SquareIce.FiniteCell.ShortInterval.massiveCellFlux_weak
#print axioms SquareIce.FiniteCell.ShortInterval.exists_lpNorm_planar_massive_flux
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_massive_scale_bounds
#print axioms SquareIce.FiniteCell.ShortInterval.integral_massiveTest_constant_le
#print axioms SquareIce.FiniteCell.ShortInterval.exists_integral_planar_massive_corner
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_massive_resolvent
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_massive_response_bound
#print axioms SquareIce.FiniteCell.ShortInterval.integral_massiveTest_gradient
#print axioms SquareIce.FiniteCell.ShortInterval.integral_massiveTest_corner
#print axioms SquareIce.FiniteCell.ShortInterval.abs_massiveEnergy_sub_le
#print axioms SquareIce.FiniteCell.ShortInterval.massive_vertex_error_le
#print axioms SquareIce.FiniteCell.ShortInterval.massive_gradient_error_le
#print axioms SquareIce.FiniteCell.ShortInterval.massive_test_norm_le
#print axioms SquareIce.FiniteCell.ShortInterval.massive_vertex_pairing_le
#print axioms SquareIce.FiniteCell.ShortInterval.integral_massiveTest_weak
#print axioms SquareIce.FiniteCell.ShortInterval.massive_energy_difference_identity
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_massive_discrepancy
#print axioms SquareIce.FiniteCell.ShortInterval.scaledMassiveResponse_eq_fullForcing_inverse
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_massive_comparison
#print axioms SquareIce.FiniteCell.ShortInterval.exists_planar_eventually_massive_comparison

-- Proposition 6.8
#print axioms SquareIce.Analysis.RealPlanarSourceNormalization.exists_qheight_planarCumulativeEnergy_of_source

open MeasureTheory SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale

-- Check the direction, integer part and factor of two independently of the shorthand.
example {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (A : SquareIce.UnpinnedDKKLM.SourceInput D μ arrows height) (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4 ≤ r →
      |planarCumulativeEnergy D r - 2 * (∫ ω, ((SquareIce.normalizedHeight ω (⌊r⌋, 0) : ℝ) -
        SquareIce.normalizedHeight ω 0) ^ 2 ∂D.π)| ≤ C :=
  SquareIce.Analysis.RealPlanarSourceNormalization.exists_qheight_planarCumulativeEnergy_of_source A S
