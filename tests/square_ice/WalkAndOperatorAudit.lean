/- Released under Apache 2.0 as described in LICENSE. -/
import SquareIce.Analysis.AlternatingComparison
import SquareIce.Analysis.DissipativeSkewOperator
import SquareIce.Analysis.FiniteLaplace
import SquareIce.Analysis.GreenKuboBridge
import SquareIce.Analysis.MassiveResponseComparison
import SquareIce.Analysis.OperatorBounds
import SquareIce.Analysis.OperatorCompatibility
import SquareIce.Analysis.OperatorSemigroup
import SquareIce.Environment.TorusGreenKubo
import SquareIce.InfiniteVolume.Auxiliary
import SquareIce.InfiniteVolume.GreenKubo
import SquareIce.Probability.TorusTauberian
import SquareIce.Probability.TorusWalk

noncomputable section

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct

namespace SquareIce.Analysis.DissipativeSkewPairTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A nonzero skew example: multiplication by `i` on the complex Hilbert
space `ℂ`. This also checks the adjoint's star-linear scalar convention. -/
def imaginarySkewPair : DissipativeSkewPair ℂ where
  S := 0
  A := Complex.I • ContinuousLinearMap.id ℂ ℂ
  selfAdjoint_S := by simp [IsSelfAdjoint]
  nonpositive_S := by simp
  skewAdjoint_A := by
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id]
    simp

example (x : ℂ) : re ⟪imaginarySkewPair.A x, x⟫_ℂ = 0 :=
  imaginarySkewPair.re_inner_A_self x

/-- The all-zero pair checks that the abstract structure is directly inhabitable. -/
def zeroPair : DissipativeSkewPair E where
  S := 0
  A := 0
  selfAdjoint_S := by simp [IsSelfAdjoint]
  nonpositive_S := by simp
  skewAdjoint_A := by simp

example {lambda : ℝ} (hlambda : 0 < lambda) (V g : E) :
    0 ≤ (zeroPair (E := E)).resolventQuadratic hlambda V ∧
      (zeroPair (E := E)).resolventQuadratic hlambda V ≤
        (zeroPair (E := E)).hEnergy lambda g +
          (zeroPair (E := E)).hMinusEnergy hlambda
            (V - (zeroPair (E := E)).A g) :=
  (zeroPair (E := E)).variational_bound hlambda V g

example {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    lambda * ‖((zeroPair (E := E)).minusEquiv hlambda).symm V‖ ^ 2 ≤
      (zeroPair (E := E)).resolventQuadratic hlambda V :=
  (zeroPair (E := E)).resolventQuadratic_lower hlambda V

end SquareIce.Analysis.DissipativeSkewPairTest

end

noncomputable section

open MeasureTheory InnerProductSpace
open scoped InnerProduct

namespace SquareIce.Analysis

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The zero generator is a concrete value of the bundled interface. -/
def zeroGenerator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    BoundedContractionGenerator E where
  generator := 0
  semigroup_contractive := by
    intro t ht
    simp only [operatorSemigroup, smul_zero, NormedSpace.exp_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)

/-- The zero generator has the expected resolvent inverse.  Besides testing
computation of the API, this checks the normalization of the Laplace integral:
the integral of `exp (-lambda * t)` over `(0, infinity)` is `lambda⁻¹`. -/
theorem zeroGenerator_inverse_apply {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    (zeroGenerator E).inverse hlambda u = lambda⁻¹ • u := by
  rw [BoundedContractionGenerator.inverse_apply, laplaceVector]
  change (∫ t in Set.Ioi 0, dampedOrbit (0 : E →L[ℂ] E) lambda u t) = lambda⁻¹ • u
  have horbit : dampedOrbit (0 : E →L[ℂ] E) lambda u =
      fun t : ℝ => Real.exp (-lambda * t) • u := by
    funext t
    simp [dampedOrbit, operatorSemigroup]
  rw [horbit, integral_smul_const,
    integral_exp_mul_Ioi (by linarith : -lambda < 0)]
  congr 1
  field_simp
  simp

/-- The two inverse equations are directly usable at a concrete generator. -/
example {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    (zeroGenerator E).resolvent lambda ((zeroGenerator E).inverse hlambda u) = u :=
  (zeroGenerator E).resolvent_inverse hlambda u

example {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    (zeroGenerator E).inverse hlambda ((zeroGenerator E).resolvent lambda u) = u :=
  (zeroGenerator E).inverse_resolvent hlambda u

end SquareIce.Analysis

end

#print axioms SquareIce.Analysis.DissipativeSkewPair.plus_bijective
#print axioms SquareIce.Analysis.DissipativeSkewPair.minus_bijective
#print axioms SquareIce.Analysis.DissipativeSkewPair.H_bijective
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_eq_hEnergy
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_lower
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_nonneg
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_le
#print axioms SquareIce.Analysis.DissipativeSkewPair.variational_bound
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_le_hMinusEnergy
#print axioms FiniteGreenKubo.hasDerivAt_deriv_ringInverse
#print axioms FiniteGreenKubo.hasDerivAt_deriv_tiltCharacteristic
#print axioms FiniteGreenKubo.neg_deriv_deriv_markov_characteristic
#print axioms FiniteGreenKubo.greenKubo_finite_coordinates_real
#print axioms FiniteGreenKubo.FlatWalkExample.flatWalk_greenKubo
#print axioms FiniteGreenKubo.isUnit_algebraMap_sub_generator_of_boundedContractionGenerator
#print axioms SquareIce.Analysis.FinitePoisson.poissonOrbit_eq_operatorSemigroup
#print axioms SquareIce.Environment.Torus.pathCharacteristic_eq_tiltKernel_pow
#print axioms SquareIce.Environment.Torus.quenchedSecondMoment_le
#print axioms SquareIce.Environment.Torus.frozenMassLaplace_eq_integral_pathMixture
#print axioms SquareIce.Environment.Torus.resolventOperator_frozenMassLaplace
#print axioms SquareIce.InfiniteVolume.StationaryModel.G_one
#print axioms SquareIce.InfiniteVolume.StationaryModel.expectation_G
#print axioms SquareIce.InfiniteVolume.StationaryModel.mean_B_sub_C_correlation
#print axioms SquareIce.InfiniteVolume.StationaryModel.mass_two
#print axioms SquareIce.InfiniteVolume.StationaryModel.greenKubo_stationary_fullPlane
#print axioms SquareIce.InfiniteVolume.Auxiliary.augG_arrowOnly
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_isGreatest
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_mass_comparison_factors
#print axioms SquareIce.Analysis.DissipativeSkewPair.scaleSymmetric_resolventQuadratic_comparison
#print axioms SquareIce.Analysis.DissipativeSkewPair.abs_hEnergy_sub_response_le
#print axioms SquareIce.Analysis.CutoffComparison.cycle_growth_comparison
#print axioms SquareIce.Analysis.CutoffComparison.affine_contraction_iter
#print axioms SquareIce.Environment.Torus.OperatorCompatibility.tiltGenerator_eq_canonicalMultiTilt
#print axioms SquareIce.Environment.Torus.OperatorCompatibility.quenchedTiltOrbit_eq_multiTilt_semigroup
#print axioms SquareIce.Environment.Torus.OperatorCompatibility.zeroTilt_orbit_one
#print axioms SquareIce.Environment.Torus.OperatorCompatibility.greenKubo_stationary_semigroup
#print axioms SquareIce.Environment.Torus.OperatorCompatibility.expectation_one
#print axioms SquareIce.Environment.Torus.OperatorCompatibility.operatorExpectation_quenchedTiltOrbit_zero
#print axioms SquareIce.Analysis.resolventOperator_laplaceVector
#print axioms SquareIce.Analysis.laplaceVector_resolventOperator
#print axioms SquareIce.Analysis.BoundedContractionGenerator.inverse_resolvent_identity
#print axioms SquareIce.Analysis.BoundedContractionGenerator.inverse_opNorm_le
#print axioms SquareIce.Analysis.integral_inner_operatorSemigroup_eq_resolvent
#print axioms SquareIce.FiniteTorusGreenKubo.greenKubo_finite_torus_real
#print axioms SquareIce.FiniteTorusGreenKubo.multiTilt_apply
#print axioms SquareIce.FiniteTorusGreenKubo.base_resolvent_isUnit
#check SquareIce.FiniteTorusGreenKubo.greenKubo_finite_torus_real
#print axioms SquareIce.TorusWalk.continuous_annealedSecondMoment
#print axioms SquareIce.TorusWalk.intervalIntegrable_annealedSecondMoment
#print axioms SquareIce.TorusWalk.integrableOn_exp_mul_annealedSecondMoment
#print axioms SquareIce.TorusWalk.incrementPoissonLaw_map_totalCount
#print axioms SquareIce.TorusWalk.map_finiteJointLaw_last
#print axioms SquareIce.TorusWalk.map_finiteJointLaw_zero
#print axioms SquareIce.TorusWalk.annealedCylinderEndpointMoment_eq
#print axioms SquareIce.TorusWalk.annealedCylinderIncrementMoment_zero
#print axioms SquareIce.TorusWalk.sum_incrementOfPath
#print axioms SquareIce.TorusWalk.quenchedCylinderEndpointMoment_le
#print axioms SquareIce.TorusWalk.annealedSecondMoment_block_of_positive_increment_stationarity
#print axioms SquareIce.TorusWalk.annealedSecondMoment_step_of_positive_increment_stationarity
#print axioms SquareIce.TorusWalk.tauberian_inputs_of_positive_increment_stationarity
#print axioms SquareIce.TorusWalk.choiceWeight_sum
#print axioms SquareIce.TorusWalk.skeleton_mean_step
#print axioms SquareIce.TorusWalk.skeleton_renewal
#print axioms SquareIce.TorusWalk.integral_timeDisplacementLaw
#print axioms SquareIce.TorusWalk.quenched_sqNorm_le
#print axioms SquareIce.TorusWalk.finiteDisplacementLaw_isProbability
