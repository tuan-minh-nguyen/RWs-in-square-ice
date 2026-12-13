/-
Frozen-mass Laplace identification for the constructed finite-torus walk.

All contraction premises used by the reviewed Laplace/resolvent API are
instantiated by `boundedTiltGenerator`.  The remaining differentiation-under-
the-integral problem is intentionally not asserted here.
-/
import SquareIce.Analysis.Resolvent.FiniteMoments

noncomputable section

open scoped BigOperators InnerProduct
open MeasureTheory
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.Environment.Torus

/-- The constant observable one, without introducing an auxiliary random sign. -/
def oneObservable (n : ℕ) [NeZero n] : Hilbert n :=
  WithLp.toLp 2 (fun _ : IceEnvironment n => (1 : ℂ))

/-- The untilted semigroup is Markov: it preserves the constant observable. -/
theorem quenchedTiltOrbit_zero_one (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 ≤ t)
    (ω : IceEnvironment n) :
    quenchedTiltOrbit n (fun _ => 0) t (oneObservable n) ω = 1 := by
  rw [quenchedTiltOrbit_eq_clockMixture_pathCharacteristic n (fun _ => 0) ht]
  simp_rw [oneObservable, pathCharacteristic_zero_one n]
  have h := (hasSum_rateTwoPoissonWeight t).smul_const (1 : ℂ)
  change (∑' k : ℕ, rateTwoPoissonWeight t k • (1 : ℂ)) = 1
  simpa using h.tsum_eq

/-- The frozen-mass Laplace vector of the actual tilted walk. -/
def frozenMassLaplace (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (lambda : ℝ) :
    Hilbert n → Hilbert n :=
  laplaceVector (tiltGenerator n p) lambda

/-- The frozen-mass Laplace vector is the time integral of the quenched
characteristic orbit. -/
theorem frozenMassLaplace_eq_integral_quenchedOrbit
    (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (lambda : ℝ) (f : Hilbert n) :
    frozenMassLaplace n p lambda f =
      ∫ t in Set.Ioi 0, Real.exp (-lambda * t) • quenchedTiltOrbit n p t f := by
  unfold frozenMassLaplace laplaceVector dampedOrbit
  apply integral_congr_ae
  filter_upwards with t
  rw [quenchedTiltOrbit_eq_operatorSemigroup]

/-- It is also the time integral of the explicit finite-path/Poisson formula. -/
theorem frozenMassLaplace_eq_integral_pathMixture
    (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (lambda : ℝ) (f : Hilbert n) :
    frozenMassLaplace n p lambda f =
      ∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
        (WithLp.toLp 2 (fun ω : IceEnvironment n =>
          ∑' k : ℕ, rateTwoPoissonWeight t k • pathCharacteristic n k p f ω)) := by
  rw [frozenMassLaplace_eq_integral_quenchedOrbit]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  congr 1
  ext ω
  exact quenchedTiltOrbit_eq_clockMixture_pathCharacteristic n p ht.le f ω

/-- For positive frozen mass, the vector Laplace transform is an actual
right inverse of `lambda I - G_p`; the required contraction is the one proved
from the ice jump dynamics. -/
theorem resolventOperator_frozenMassLaplace
    (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) {lambda : ℝ} (hlambda : 0 < lambda)
    (f : Hilbert n) :
    resolventOperator (tiltGenerator n p) lambda (frozenMassLaplace n p lambda f) = f := by
  exact resolventOperator_laplaceVector (tiltGenerator n p) hlambda f
    (boundedTiltGenerator n p).semigroup_contractive

/-- The corresponding left-inverse identity. -/
theorem frozenMassLaplace_resolventOperator
    (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) {lambda : ℝ} (hlambda : 0 < lambda)
    (f : Hilbert n) :
    frozenMassLaplace n p lambda (resolventOperator (tiltGenerator n p) lambda f) = f := by
  exact laplaceVector_resolventOperator (tiltGenerator n p) hlambda f
    (boundedTiltGenerator n p).semigroup_contractive

/-- The same vector is the inverse bundled by the reviewed generic API. -/
theorem frozenMassLaplace_eq_bounded_inverse
    (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) {lambda : ℝ} (hlambda : 0 < lambda)
    (f : Hilbert n) :
    frozenMassLaplace n p lambda f = (boundedTiltGenerator n p).inverse hlambda f := by
  exact (BoundedContractionGenerator.inverse_apply (boundedTiltGenerator n p) hlambda f).symm

end SquareIce.Environment.Torus
