/-
Operator-level compatibility of the finite-torus path and Green--Kubo
semigroups.

Everything below is finite volume.  The two analytic lemmas in the first
section are proved for a bounded complex generator: a vector annihilated by the
generator has constant exponential orbit, and a complex functional
annihilating the generator is invariant on every exponential orbit.  The
second section instantiates them with the actual four-jump square-ice kernel.
No inaccessible stationary law or displacement estimate is assumed.
-/
import SquareIce.Analysis.FiniteLaplace
import SquareIce.Environment.TorusGreenKubo

noncomputable section

open scoped BigOperators
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.Analysis.OperatorCompatibility

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

/-- Composition law of the bounded-generator exponential, written in the
operator order used by continuous-linear-map application. -/
theorem operatorSemigroup_add (G : E →L[ℂ] E) (s t : ℝ) :
    operatorSemigroup G (s + t) = operatorSemigroup G s * operatorSemigroup G t := by
  change NormedSpace.exp ((s + t) • G) =
    NormedSpace.exp (s • G) * NormedSpace.exp (t • G)
  rw [add_smul, NormedSpace.exp_add_of_commute
    (((Commute.refl G).smul_left s).smul_right t)]

/-- If the generator kills `u`, its whole exponential orbit is constant.
The commutation step is essential: it gives `G (T_s u) = T_s (G u) = 0`
at every time, hence the orbit has derivative zero. -/
theorem operatorSemigroup_apply_eq_self_of_generator_apply_eq_zero
    (G : E →L[ℂ] E) {u : E} (hu : G u = 0) (t : ℝ) :
    operatorSemigroup G t u = u := by
  have hderiv (s : ℝ) :
      HasDerivAt (fun r : ℝ => operatorSemigroup G r u) 0 s := by
    have h := operatorSemigroup_hasDerivAt G u s
    have hcomm : G (operatorSemigroup G s u) = operatorSemigroup G s (G u) := by
      simpa only [mul_apply_eq_comp] using
        congrArg (fun T : E →L[ℂ] E => T u)
          (generator_commutes_operatorSemigroup G s).eq
    rw [hcomm, hu, ContinuousLinearMap.map_zero] at h
    exact h
  have hdiff : Differentiable ℝ (fun r : ℝ => operatorSemigroup G r u) :=
    fun s => (hderiv s).differentiableAt
  have hzero (s : ℝ) : deriv (fun r : ℝ => operatorSemigroup G r u) s = 0 :=
    (hderiv s).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  simpa using hconst

/-- A complex functional annihilating the generator is invariant along every
exponential orbit.  No contraction, reversibility, or positivity is needed. -/
theorem operatorSemigroup_expectation_eq_of_generator_eq_zero
    (ell : E →L[ℂ] ℂ) (G : E →L[ℂ] E)
    (hell : ∀ v : E, ell (G v) = 0) (u : E) (t : ℝ) :
    ell (operatorSemigroup G t u) = ell u := by
  have hderiv (s : ℝ) :
      HasDerivAt (fun r : ℝ => ell (operatorSemigroup G r u)) 0 s := by
    have h := (ell.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (operatorSemigroup_hasDerivAt G u s)
    have h' : HasDerivAt (fun r : ℝ => ell (operatorSemigroup G r u))
        (ell (G (operatorSemigroup G s u))) s := by
      simpa only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def] using h
    rw [hell (operatorSemigroup G s u)] at h'
    exact h'
  have hdiff : Differentiable ℝ (fun r : ℝ => ell (operatorSemigroup G r u)) :=
    fun s => (hderiv s).differentiableAt
  have hzero (s : ℝ) : deriv (fun r : ℝ => ell (operatorSemigroup G r u)) s = 0 :=
    (hderiv s).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  simpa using hconst

end SquareIce.Analysis.OperatorCompatibility

namespace SquareIce.Environment.Torus.OperatorCompatibility

open SquareIce.Analysis.OperatorCompatibility

/-- Pointwise identification with the canonical Green--Kubo multi-tilt.  In
particular, this checks the rate-two normalization, the signs of both Fourier
phases, and forward/backward environment translations. -/
theorem tiltGenerator_eq_canonicalMultiTilt (n : ℕ) [NeZero n]
    (p : Fin 2 → ℝ) :
    tiltGenerator n p = FiniteGreenKubo.multiTilt
      (SquareIce.FiniteTorusGreenKubo.G n)
      (SquareIce.FiniteTorusGreenKubo.B n)
      (SquareIce.FiniteTorusGreenKubo.C n) p := by
  ext f ω
  rw [tiltGenerator_apply, SquareIce.FiniteTorusGreenKubo.multiTilt_apply]
  simp only [tiltGeneratorFormula, fourier, Complex.ofReal_neg, uniformData]

/-- At zero tilt the canonical multi-tilt is exactly the environmental
Green--Kubo generator. -/
theorem tiltGenerator_zero_eq_canonicalG (n : ℕ) [NeZero n] :
    tiltGenerator n (fun _ => 0) = SquareIce.FiniteTorusGreenKubo.G n := by
  rw [tiltGenerator_eq_canonicalMultiTilt]
  change FiniteGreenKubo.multiTilt
    (SquareIce.FiniteTorusGreenKubo.G n)
    (SquareIce.FiniteTorusGreenKubo.B n)
    (SquareIce.FiniteTorusGreenKubo.C n) 0 = _
  exact FiniteGreenKubo.multiTilt_zero
    (SquareIce.FiniteTorusGreenKubo.G n)
    (SquareIce.FiniteTorusGreenKubo.B n)
    (SquareIce.FiniteTorusGreenKubo.C n)

/-- The actual Poisson-subordinated path orbit is the exponential semigroup of
Green--Kubo's canonical multi-tilt, on the same `EuclideanSpace` (not on an
isomorphic replacement). -/
theorem quenchedTiltOrbit_eq_multiTilt_semigroup
    (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (t : ℝ) (f : Hilbert n) :
    quenchedTiltOrbit n p t f =
      operatorSemigroup (FiniteGreenKubo.multiTilt
        (SquareIce.FiniteTorusGreenKubo.G n)
        (SquareIce.FiniteTorusGreenKubo.B n)
        (SquareIce.FiniteTorusGreenKubo.C n) p) t f := by
  rw [quenchedTiltOrbit_eq_operatorSemigroup, tiltGenerator_eq_canonicalMultiTilt]

/-- Zero-tilt specialization of the operator bridge. -/
theorem quenchedTiltOrbit_zero_eq_G_semigroup
    (n : ℕ) [NeZero n] (t : ℝ) (f : Hilbert n) :
    quenchedTiltOrbit n (fun _ => 0) t f =
      operatorSemigroup (SquareIce.FiniteTorusGreenKubo.G n) t f := by
  rw [quenchedTiltOrbit_eq_operatorSemigroup, tiltGenerator_zero_eq_canonicalG]

/-- Time-zero law for the genuine Poisson/path orbit. -/
theorem quenchedTiltOrbit_time_zero (n : ℕ) [NeZero n]
    (p : Fin 2 → ℝ) (f : Hilbert n) :
    quenchedTiltOrbit n p 0 f = f := by
  rw [quenchedTiltOrbit_eq_operatorSemigroup, operatorSemigroup_zero_apply]

/-- Composition law for the genuine Poisson/path orbit. -/
theorem quenchedTiltOrbit_add (n : ℕ) [NeZero n]
    (p : Fin 2 → ℝ) (s t : ℝ) (f : Hilbert n) :
    quenchedTiltOrbit n p (s + t) f =
      quenchedTiltOrbit n p s (quenchedTiltOrbit n p t f) := by
  simp only [quenchedTiltOrbit_eq_operatorSemigroup, operatorSemigroup_add,
    mul_apply_eq_comp]

/-- Vector-level Markov normalization.  This strengthens the existing
coordinate formula for nonnegative time and transports it to Green--Kubo's
semigroup; the constant vectors are definitionally identical. -/
theorem zeroTilt_orbit_one (n : ℕ) [NeZero n] (t : ℝ) :
    quenchedTiltOrbit n (fun _ => 0) t (oneObservable n) = oneObservable n := by
  rw [quenchedTiltOrbit_zero_eq_G_semigroup]
  exact operatorSemigroup_apply_eq_self_of_generator_apply_eq_zero
    (SquareIce.FiniteTorusGreenKubo.G n)
    (SquareIce.FiniteTorusGreenKubo.generator_one n) t

/-- The Green--Kubo semigroup preserves the constant observable. -/
theorem greenKubo_semigroup_one (n : ℕ) [NeZero n] (t : ℝ) :
    operatorSemigroup (SquareIce.FiniteTorusGreenKubo.G n) t
      (SquareIce.FiniteTorusGreenKubo.one n) = SquareIce.FiniteTorusGreenKubo.one n :=
  operatorSemigroup_apply_eq_self_of_generator_apply_eq_zero
    (SquareIce.FiniteTorusGreenKubo.G n)
    (SquareIce.FiniteTorusGreenKubo.generator_one n) t

/-- The stationary torus expectation is invariant under the actual untilted
path semigroup, for every complex observable. -/
theorem stationary_quenchedTiltOrbit_zero (n : ℕ) [NeZero n]
    (t : ℝ) (f : Hilbert n) :
    SquareIce.FiniteTorusGreenKubo.mu n
      (quenchedTiltOrbit n (fun _ => 0) t f) =
        SquareIce.FiniteTorusGreenKubo.mu n f := by
  rw [quenchedTiltOrbit_zero_eq_G_semigroup]
  exact operatorSemigroup_expectation_eq_of_generator_eq_zero
    (SquareIce.FiniteTorusGreenKubo.mu n) (SquareIce.FiniteTorusGreenKubo.G n)
    (SquareIce.FiniteTorusGreenKubo.stationary n) f t

/-- The same invariance stated wholly in Green--Kubo notation. -/
theorem greenKubo_stationary_semigroup (n : ℕ) [NeZero n]
    (t : ℝ) (f : Hilbert n) :
    SquareIce.FiniteTorusGreenKubo.mu n
      (operatorSemigroup (SquareIce.FiniteTorusGreenKubo.G n) t f) =
        SquareIce.FiniteTorusGreenKubo.mu n f :=
  operatorSemigroup_expectation_eq_of_generator_eq_zero
    (SquareIce.FiniteTorusGreenKubo.mu n) (SquareIce.FiniteTorusGreenKubo.G n)
    (SquareIce.FiniteTorusGreenKubo.stationary n) f t

/-- Normalization of the actual finite uniform torus expectation. -/
theorem expectation_one (n : ℕ) [NeZero n] :
    SquareIce.FiniteTorusGreenKubo.mu n (SquareIce.FiniteTorusGreenKubo.one n) = 1 := by
  simp only [SquareIce.FiniteTorusGreenKubo.mu_apply,
    SquareIce.FiniteTorusGreenKubo.one, SquareIce.FiniteTorusGreenKubo.vec_apply,
    mul_one, ← Complex.ofReal_sum, uniformData_total_mass, Complex.ofReal_one]

/-- `operatorExpectation` is normalized by the identity operator. -/
theorem operatorExpectation_id (n : ℕ) [NeZero n] :
    FiniteGreenKubo.operatorExpectation
      (SquareIce.FiniteTorusGreenKubo.mu n) (SquareIce.FiniteTorusGreenKubo.one n)
      (ContinuousLinearMap.id ℂ (Hilbert n)) = 1 := by
  rw [FiniteGreenKubo.operatorExpectation_apply, ContinuousLinearMap.id_apply]
  exact expectation_one n

/-- Finite-torus `expectation_one` for the genuine untilted path semigroup. -/
theorem operatorExpectation_quenchedTiltOrbit_zero (n : ℕ) [NeZero n] (t : ℝ) :
    FiniteGreenKubo.operatorExpectation
      (SquareIce.FiniteTorusGreenKubo.mu n) (SquareIce.FiniteTorusGreenKubo.one n)
      (operatorSemigroup (SquareIce.FiniteTorusGreenKubo.G n) t) = 1 := by
  rw [FiniteGreenKubo.operatorExpectation_apply, greenKubo_semigroup_one]
  exact expectation_one n

/-- Path-observable form of the same normalization identity. -/
theorem expectation_quenchedTiltOrbit_zero_one (n : ℕ) [NeZero n] (t : ℝ) :
    SquareIce.FiniteTorusGreenKubo.mu n
      (quenchedTiltOrbit n (fun _ => 0) t (oneObservable n)) = 1 := by
  rw [zeroTilt_orbit_one]
  exact expectation_one n

end SquareIce.Environment.Torus.OperatorCompatibility
