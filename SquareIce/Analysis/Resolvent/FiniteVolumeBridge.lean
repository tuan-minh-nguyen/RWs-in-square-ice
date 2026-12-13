/-
Finite-volume Fourier/Laplace bridge for the square-ice environment walk.

This file deliberately contains only finite-torus statements.  It identifies
the two existing implementations of the tilted generator, and then identifies
the scalar Green--Kubo characteristic with the Laplace transform of the
explicit finite-path characteristic.  No infinite-volume law or displacement
bound is assumed.
-/
import SquareIce.Analysis.Resolvent.FiniteLaplace
import SquareIce.Environment.TorusGreenKubo

open scoped BigOperators

namespace FiniteGreenKubo

open SquareIce.Analysis

/-- For a positive real mass, the bounded contraction-generator construction
supplies exactly the unit premise of the resolvent-Hessian development. -/
lemma isUnit_algebraMap_sub_generator_of_boundedContractionGenerator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (𝒢 : BoundedContractionGenerator E) {lambda : ℝ} (hlambda : 0 < lambda) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) (lambda : ℂ) - 𝒢.generator) := by
  apply isUnit_algebraMap_sub_of_bijective
  simpa [SquareIce.Analysis.resolventOperator, Algebra.algebraMap_eq_smul_one] using
    resolventOperator_bijective 𝒢.generator hlambda 𝒢.semigroup_contractive

end FiniteGreenKubo

noncomputable section

open scoped BigOperators
open MeasureTheory
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.Environment.Torus

/-- The constant vectors used by the path and Green--Kubo implementations are
literally the same vector, not merely isomorphic images of one another. -/
theorem oneObservable_eq_greenKubo_one (n : ℕ) [NeZero n] :
    oneObservable n = SquareIce.FiniteTorusGreenKubo.one n := rfl

/-- Canonical generator compatibility.  In particular the factors of two,
forward/backward translations, and the signs of both phases are exactly those
of `FiniteGreenKubo.multiTilt`. -/
theorem tiltGenerator_eq_multiTilt (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) :
    tiltGenerator n p = FiniteGreenKubo.multiTilt
      (SquareIce.FiniteTorusGreenKubo.G n)
      (SquareIce.FiniteTorusGreenKubo.B n)
      (SquareIce.FiniteTorusGreenKubo.C n) p := by
  ext f ω
  rw [tiltGenerator_apply, SquareIce.FiniteTorusGreenKubo.multiTilt_apply]
  simp only [tiltGeneratorFormula, fourier, Complex.ofReal_neg, uniformData]

/-- At zero tilt this specializes to the base environment generator. -/
theorem tiltGenerator_zero_eq_G (n : ℕ) [NeZero n] :
    tiltGenerator n (fun _ => 0) = SquareIce.FiniteTorusGreenKubo.G n := by
  rw [tiltGenerator_eq_multiTilt]
  change FiniteGreenKubo.multiTilt
    (SquareIce.FiniteTorusGreenKubo.G n)
    (SquareIce.FiniteTorusGreenKubo.B n)
    (SquareIce.FiniteTorusGreenKubo.C n) 0 = _
  exact FiniteGreenKubo.multiTilt_zero
    (SquareIce.FiniteTorusGreenKubo.G n)
    (SquareIce.FiniteTorusGreenKubo.B n)
    (SquareIce.FiniteTorusGreenKubo.C n)

/-- The frozen-mass vector Laplace transform is the ordinary algebraic
resolvent, with the same `lambda I - G_p` used by `multiCharacteristic`. -/
theorem frozenMassLaplace_eq_ringInverse (n : ℕ) [NeZero n]
    (p : Fin 2 → ℝ) {lambda : ℝ} (hlambda : 0 < lambda) (f : Hilbert n) :
    frozenMassLaplace n p lambda f =
      Ring.inverse (algebraMap ℂ (Hilbert n →L[ℂ] Hilbert n) (lambda : ℂ) -
        tiltGenerator n p) f := by
  let M : Hilbert n →L[ℂ] Hilbert n :=
    algebraMap ℂ (Hilbert n →L[ℂ] Hilbert n) (lambda : ℂ) - tiltGenerator n p
  have hM : IsUnit M :=
    FiniteGreenKubo.isUnit_algebraMap_sub_generator_of_boundedContractionGenerator
      (boundedTiltGenerator n p) hlambda
  have hMeq : M = SquareIce.Analysis.resolventOperator (tiltGenerator n p) lambda := by
    ext g
    simp [M, SquareIce.Analysis.resolventOperator, Algebra.algebraMap_eq_smul_one]
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hM).1
  have hleft : M (frozenMassLaplace n p lambda f) = f := by
    rw [hMeq]
    exact resolventOperator_frozenMassLaplace n p hlambda f
  rw [hleft]
  symm
  change (M * Ring.inverse M) f = f
  rw [Ring.mul_inverse_cancel M hM]
  rfl

/-- The finite-volume annealed Fourier/Laplace characteristic.  The uniform
measure is the actual stationary torus measure constructed in `Environment.Finite`. -/
def finiteF (n : ℕ) [NeZero n] (lambda : ℝ) (p : Fin 2 → ℝ) : ℂ :=
  SquareIce.FiniteTorusGreenKubo.mu n (frozenMassLaplace n p lambda (oneObservable n))

/-- **Resolvent/path compatibility.**  No synonymous replacement of generators
is involved: this uses the pointwise generator equality and invertibility of
the actual positive-mass resolvent. -/
theorem multiCharacteristic_eq_finiteF (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) :
    FiniteGreenKubo.multiCharacteristic
      (FiniteGreenKubo.operatorExpectation
        (SquareIce.FiniteTorusGreenKubo.mu n)
        (SquareIce.FiniteTorusGreenKubo.one n)) (lambda : ℂ)
      (SquareIce.FiniteTorusGreenKubo.G n)
      (SquareIce.FiniteTorusGreenKubo.B n)
      (SquareIce.FiniteTorusGreenKubo.C n) p = finiteF n lambda p := by
  unfold FiniteGreenKubo.multiCharacteristic finiteF
  rw [← oneObservable_eq_greenKubo_one, ← tiltGenerator_eq_multiTilt]
  change SquareIce.FiniteTorusGreenKubo.mu n
    (Ring.inverse (algebraMap ℂ (Hilbert n →L[ℂ] Hilbert n) (lambda : ℂ) -
      tiltGenerator n p) (oneObservable n)) = _
  rw [← frozenMassLaplace_eq_ringInverse n p hlambda]

/-- Scalar Laplace transform of the annealed characteristic orbit. -/
theorem finiteF_eq_integral_quenchedOrbit (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) :
    finiteF n lambda p = ∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
      SquareIce.FiniteTorusGreenKubo.mu n (quenchedTiltOrbit n p t (oneObservable n)) := by
  rw [finiteF, frozenMassLaplace_eq_integral_quenchedOrbit]
  rw [← ContinuousLinearMap.integral_comp_comm]
  · apply integral_congr_ae
    filter_upwards with t
    exact ContinuousLinearMap.map_smul_of_tower (SquareIce.FiniteTorusGreenKubo.mu n) _ _
  · have heq : (fun t : ℝ => Real.exp (-lambda * t) •
        quenchedTiltOrbit n p t (oneObservable n)) =
        SquareIce.Analysis.dampedOrbit (tiltGenerator n p) lambda (oneObservable n) := by
      funext t
      rw [SquareIce.Analysis.dampedOrbit, quenchedTiltOrbit_eq_operatorSemigroup]
    rw [heq]
    exact SquareIce.Analysis.integrableOn_dampedOrbit (tiltGenerator n p) hlambda
      (oneObservable n) (boundedTiltGenerator n p).semigroup_contractive

/-- The same scalar transform, expanded over the explicit finite jump paths
and their independent rate-two Poisson clock. -/
theorem finiteF_eq_integral_pathMixture (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) :
    finiteF n lambda p = ∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
      (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        (∑' k : ℕ, rateTwoPoissonWeight t k •
          pathCharacteristic n k p (oneObservable n) ω)) := by
  rw [finiteF, frozenMassLaplace_eq_integral_pathMixture]
  rw [← ContinuousLinearMap.integral_comp_comm]
  · apply integral_congr_ae
    filter_upwards with t
    rw [ContinuousLinearMap.map_smul_of_tower]
    apply congrArg (fun z : ℂ => Real.exp (-lambda * t) • z)
    rfl
  · have heq : (fun t : ℝ => Real.exp (-lambda * t) •
        quenchedTiltOrbit n p t (oneObservable n)) =
        SquareIce.Analysis.dampedOrbit (tiltGenerator n p) lambda (oneObservable n) := by
      funext t
      rw [SquareIce.Analysis.dampedOrbit, quenchedTiltOrbit_eq_operatorSemigroup]
    have hint := SquareIce.Analysis.integrableOn_dampedOrbit (tiltGenerator n p) hlambda
      (oneObservable n) (boundedTiltGenerator n p).semigroup_contractive
    rw [← heq] at hint
    apply hint.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpoint : quenchedTiltOrbit n p t (oneObservable n) =
        WithLp.toLp 2 (fun ω : IceEnvironment n =>
          ∑' k : ℕ, rateTwoPoissonWeight t k •
            pathCharacteristic n k p (oneObservable n) ω) := by
      ext ω
      exact quenchedTiltOrbit_eq_clockMixture_pathCharacteristic n p ht.le _ ω
    rw [hpoint]

end SquareIce.Environment.Torus
