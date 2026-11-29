/-
Genuine second derivatives of finite-dimensional resolvents, with a view to
Green--Kubo formulas.  All results are proved in the installed Mathlib.
-/
import Mathlib.RingTheory.Perfection
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Banach

open scoped BigOperators
open Filter Topology

namespace FiniteGreenKubo

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]
  [NormedAlgebra ℝ A]

/-- Differentiate inversion along a differentiable path in a Banach algebra. -/
lemma hasDerivAt_ringInverse_comp {a : ℝ → A} {a' : A} {t : ℝ}
    (ha : HasDerivAt a a' t) (ht : IsUnit (a t)) :
    HasDerivAt (fun s => Ring.inverse (a s))
      (-Ring.inverse (a t) * a' * Ring.inverse (a t)) t := by
  rcases ht with ⟨u, hu⟩
  have hl : HasFDerivAt (@Ring.inverse A _)
      (-(ContinuousLinearMap.mulLeftRight ℝ A) (↑u⁻¹) (↑u⁻¹)) (a t) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  simpa only [← hu, Function.comp_def, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Ring.inverse_unit, neg_mul] using
    hl.comp_hasDerivAt t ha

/--
The second derivative of a resolvent in a Banach algebra.  The hypothesis
`ha` supplies the *actual derivative at every point*, not merely an assertion
that a derivative exists or a pre-named first derivative.  Consequently the
inverse is locally differentiated twice using openness of the units.
-/
lemma hasDerivAt_deriv_ringInverse {a v : ℝ → A} {w : A}
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : HasDerivAt v w 0)
    (hu : IsUnit (a 0)) :
    HasDerivAt (deriv fun t => Ring.inverse (a t))
      (2 * Ring.inverse (a 0) * v 0 * Ring.inverse (a 0) * v 0 *
          Ring.inverse (a 0) - Ring.inverse (a 0) * w * Ring.inverse (a 0)) 0 := by
  have hu_mem : {x : A | IsUnit x} ∈ 𝓝 (a 0) := Units.isOpen.mem_nhds hu
  have hu_event : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (a t) :=
    (ha 0).continuousAt.preimage_mem_nhds hu_mem
  let R : ℝ → A := fun t => Ring.inverse (a t)
  have hR : ∀ t, IsUnit (a t) →
      HasDerivAt R (-R t * v t * R t) t := by
    intro t ht
    exact hasDerivAt_ringInverse_comp (ha t) ht
  have hR0 := hR 0 hu
  have hg : HasDerivAt (fun t => -R t * v t * R t)
      (2 * R 0 * v 0 * R 0 * v 0 * R 0 - R 0 * w * R 0) 0 := by
    convert (hR0.neg.mul hv).mul hR0 using 1
    · funext t
      rfl
    · simp only [Pi.neg_apply, Pi.mul_apply]
      noncomm_ring
  apply hg.congr_of_eventuallyEq
  filter_upwards [hu_event] with t ht
  exact (hR t ht).deriv

end FiniteGreenKubo

namespace FiniteGreenKubo

section Scalar

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]
  [NormedAlgebra ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The scalar second derivative obtained by applying a continuous linear
functional to a matrix/operator resolvent. -/
lemma hasDerivAt_deriv_clm_ringInverse (ℓ : A →L[ℝ] B) {a v : ℝ → A} {w : A}
    (ha : ∀ t, HasDerivAt a (v t) t) (hv : HasDerivAt v w 0)
    (hu : IsUnit (a 0)) :
    HasDerivAt (deriv fun t => ℓ (Ring.inverse (a t)))
      (ℓ (2 * Ring.inverse (a 0) * v 0 * Ring.inverse (a 0) * v 0 *
        Ring.inverse (a 0) - Ring.inverse (a 0) * w * Ring.inverse (a 0))) 0 := by
  have htwo := hasDerivAt_deriv_ringInverse ha hv hu
  have hu_mem : {x : A | IsUnit x} ∈ 𝓝 (a 0) := Units.isOpen.mem_nhds hu
  have hu_event : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (a t) :=
    (ha 0).continuousAt.preimage_mem_nhds hu_mem
  apply (ℓ.hasFDerivAt.comp_hasDerivAt 0 htwo).congr_of_eventuallyEq
  filter_upwards [hu_event] with t ht
  have hR := hasDerivAt_ringInverse_comp (ha t) ht
  have hs := ℓ.hasFDerivAt.comp_hasDerivAt t hR
  change deriv (⇑ℓ ∘ fun s => Ring.inverse (a s)) t =
    ℓ (deriv (fun s => Ring.inverse (a s)) t)
  rw [hs.deriv, hR.deriv]

end Scalar

section Tilt

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]
  [NormedAlgebra ℂ A]

lemma hasDerivAt_phasePlus (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp

lemma hasDerivAt_phaseMinus (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * Complex.I))
      (Complex.exp (-(t : ℂ) * Complex.I) * (-Complex.I)) t := by
  simpa using
    ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const Complex.I).cexp

/-- A single-coordinate exponential tilt of a bounded generator. -/
noncomputable def tilt (G B C : A) (t : ℝ) : A :=
  G + (Complex.exp ((t : ℂ) * Complex.I) - 1) • B +
    (Complex.exp (-(t : ℂ) * Complex.I) - 1) • C

/-- The actual first derivative of `tilt`, at every real parameter. -/
noncomputable def tiltVelocity (B C : A) (t : ℝ) : A :=
  (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) • B -
    (Complex.exp (-(t : ℂ) * Complex.I) * Complex.I) • C

omit [HasSummableGeomSeries A] in
lemma hasDerivAt_tilt (G B C : A) (t : ℝ) :
    HasDerivAt (tilt G B C) (tiltVelocity B C t) t := by
  have hB := ((hasDerivAt_phasePlus t).sub_const 1).smul_const B
  have hC := ((hasDerivAt_phaseMinus t).sub_const 1).smul_const C
  convert ((hasDerivAt_const t G).add hB).add hC using 1 <;>
    first | rfl | simp [tiltVelocity, sub_eq_add_neg]

omit [HasSummableGeomSeries A] in
lemma tilt_zero (G B C : A) : tilt G B C 0 = G := by
  simp [tilt]

omit [HasSummableGeomSeries A] in
lemma tiltVelocity_zero (B C : A) :
    tiltVelocity B C 0 = Complex.I • (B - C) := by
  simp [tiltVelocity, smul_sub]

omit [HasSummableGeomSeries A] in
lemma hasDerivAt_tiltVelocity_zero (B C : A) :
    HasDerivAt (tiltVelocity B C) (-B - C) 0 := by
  have hB := ((hasDerivAt_phasePlus 0).mul_const Complex.I).smul_const B
  have hC := ((hasDerivAt_phaseMinus 0).mul_const Complex.I).smul_const C
  convert hB.sub hC using 1 <;> first | rfl | simp [Complex.I_mul_I]

end Tilt

end FiniteGreenKubo

namespace FiniteGreenKubo

section TiltCharacteristic

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]
  [NormedAlgebra ℂ A]

/-- Laplace resolvent of one exponentially tilted coordinate. -/
noncomputable def tiltResolvent (lambda : ℂ) (G B C : A) (t : ℝ) : A :=
  Ring.inverse (algebraMap ℂ A lambda - tilt G B C t)

/-- Scalar resolvent characteristic associated with a continuous real-linear
expectation functional. -/
noncomputable def tiltCharacteristic (ell : A →L[ℝ] ℂ) (lambda : ℂ) (G B C : A)
    (t : ℝ) : ℂ :=
  ell (tiltResolvent lambda G B C t)

/-- The actual second derivative of a scalar tilted resolvent characteristic.
No analyticity of a semigroup, integration under an integral, or probabilistic
bound is being assumed: this is the finite-dimensional/bounded-operator part
of the Green--Kubo argument. -/
theorem hasDerivAt_deriv_tiltCharacteristic (ell : A →L[ℝ] ℂ) (lambda : ℂ)
    (G B C : A) (hu : IsUnit (algebraMap ℂ A lambda - G)) :
    HasDerivAt (deriv (tiltCharacteristic ell lambda G B C))
      (ell (2 * Ring.inverse (algebraMap ℂ A lambda - G) *
          (-(Complex.I • (B - C))) * Ring.inverse (algebraMap ℂ A lambda - G) *
          (-(Complex.I • (B - C))) * Ring.inverse (algebraMap ℂ A lambda - G) -
        Ring.inverse (algebraMap ℂ A lambda - G) * (B + C) *
          Ring.inverse (algebraMap ℂ A lambda - G))) 0 := by
  let a : ℝ → A := fun t => algebraMap ℂ A lambda - tilt G B C t
  let v : ℝ → A := fun t => -tiltVelocity B C t
  have ha : ∀ t, HasDerivAt a (v t) t := by
    intro t
    convert (hasDerivAt_const t (algebraMap ℂ A lambda)).sub
      (hasDerivAt_tilt G B C t) using 1 <;>
      first | rfl | simp [v, sub_eq_add_neg]
  have hv : HasDerivAt v (B + C) 0 := by
    have h := (hasDerivAt_tiltVelocity_zero B C).neg
    convert h using 1 <;> first | rfl | simp [add_comm, sub_eq_add_neg]
  have hu' : IsUnit (a 0) := by simpa only [a, tilt_zero] using hu
  have h := hasDerivAt_deriv_clm_ringInverse ell ha hv hu'
  convert h using 1 <;>
    first | rfl | simp [a, v, tilt_zero, tiltVelocity_zero]

/-- The same result in `deriv (deriv ...)` form. -/
theorem deriv_deriv_tiltCharacteristic (ell : A →L[ℝ] ℂ) (lambda : ℂ)
    (G B C : A) (hu : IsUnit (algebraMap ℂ A lambda - G)) :
    deriv (deriv (tiltCharacteristic ell lambda G B C)) 0 =
      ell (2 * Ring.inverse (algebraMap ℂ A lambda - G) *
          (-(Complex.I • (B - C))) * Ring.inverse (algebraMap ℂ A lambda - G) *
          (-(Complex.I • (B - C))) * Ring.inverse (algebraMap ℂ A lambda - G) -
        Ring.inverse (algebraMap ℂ A lambda - G) * (B + C) *
          Ring.inverse (algebraMap ℂ A lambda - G)) :=
  (hasDerivAt_deriv_tiltCharacteristic ell lambda G B C hu).deriv

end TiltCharacteristic

end FiniteGreenKubo

namespace FiniteGreenKubo

section StationaryOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Expectation of an operator applied to the constant vector.  In a finite
state space this is continuous automatically; the continuous-linear-map
formulation also works in any Banach space. -/
noncomputable def operatorExpectation (mu : E →L[ℂ] ℂ) (one : E) :
    (E →L[ℂ] E) →L[ℝ] ℂ :=
  (mu.comp (ContinuousLinearMap.apply ℂ E one)).restrictScalars ℝ

omit [CompleteSpace E] in
@[simp] lemma operatorExpectation_apply (mu : E →L[ℂ] ℂ) (one : E)
    (T : E →L[ℂ] E) : operatorExpectation mu one T = mu (T one) := rfl

/-- A conservative generator gives the constant-vector resolvent identity. -/
lemma resolvent_apply_one (lambda : ℂ) (G : E →L[ℂ] E) (one : E)
    (hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) lambda - G)) (hlambda : lambda ≠ 0)
    (hG : G one = 0) :
    Ring.inverse (algebraMap ℂ (E →L[ℂ] E) lambda - G) one = lambda⁻¹ • one := by
  let M : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) lambda - G
  have hminj : Function.Injective M := ContinuousLinearMap.isUnit_iff_bijective.mp hu |>.1
  apply hminj
  calc
    M (Ring.inverse M one) = (M * Ring.inverse M) one := by rw [mul_apply_eq_comp]
    _ = one := by rw [Ring.mul_inverse_cancel M hu]; rfl
    _ = M (lambda⁻¹ • one) := by
      simp [M, map_smul, hG, hlambda, Algebra.algebraMap_eq_smul_one]

omit [CompleteSpace E] in
/-- Stationarity of the invariant expectation gives the adjoint resolvent
normalization, without assuming self-adjointness or reversibility. -/
lemma expectation_resolvent (mu : E →L[ℂ] ℂ) (lambda : ℂ) (G : E →L[ℂ] E)
    (hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) lambda - G)) (hlambda : lambda ≠ 0)
    (hstat : ∀ v, mu (G v) = 0) (v : E) :
    mu (Ring.inverse (algebraMap ℂ (E →L[ℂ] E) lambda - G) v) = lambda⁻¹ * mu v := by
  let M : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) lambda - G
  let R : E →L[ℂ] E := Ring.inverse M
  have hMR : M (R v) = v := by
    change (M * R) v = v
    rw [Ring.mul_inverse_cancel M hu]
    rfl
  have h := congrArg mu hMR
  have heq : lambda * mu (R v) = mu v := by
    simpa [M, map_sub, map_smul, hstat, Algebra.algebraMap_eq_smul_one] using h
  exact (eq_inv_mul_iff_mul_eq₀ hlambda).2 heq

/-- Bijectivity is a clean bridge from a finite-state/contractive-semigroup
construction to the unit hypothesis used by the inverse derivative theorem. -/
lemma isUnit_algebraMap_sub_of_bijective (lambda : ℂ) (G : E →L[ℂ] E)
    (h : Function.Bijective (algebraMap ℂ (E →L[ℂ] E) lambda - G)) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) lambda - G) :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr h

end StationaryOperators

end FiniteGreenKubo

namespace FiniteGreenKubo

section MarkovGreenKubo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Evaluate the two operator products in the resolvent Hessian on the constant
vector, including the two factors of `-I`. -/
lemma tilt_hessian_apply (R V W : E →L[ℂ] E) (one : E) :
    (2 * R * (-(Complex.I • V)) * R * (-(Complex.I • V)) * R - R * W * R) one =
      (-2 : ℂ) • ((R * V * R * V * R) one) - (R * W * R) one := by
  simp only [sub_apply, mul_apply_eq_comp, neg_apply, smul_apply, map_smul, map_neg]
  simp
  simp only [smul_smul, Complex.I_mul_I]
  norm_num
  exact (Nat.cast_smul_eq_nsmul ℂ 2 _).symm

/-- **Single-coordinate Green--Kubo Hessian.**  Besides invertibility and
`lambda ≠ 0`, the hypotheses are the actual Markov identities: conservation,
stationarity, the drift on constants, and the stationary tilt-compatibility
identity `eq:G.first.mean` from the paper.  The latter is deliberately not
claimed to follow from stationarity for an arbitrary additive functional. -/
theorem neg_deriv_deriv_markov_characteristic (mu : E →L[ℂ] ℂ) (lambda : ℂ)
    (G B C : E →L[ℂ] E) (one phi : E) (corr : E →L[ℂ] (E →L[ℂ] ℂ))
    (hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) lambda - G)) (hlambda : lambda ≠ 0)
    (hG : G one = 0) (hstat : ∀ v, mu (G v) = 0)
    (hdrift : (B - C) one = phi)
    (hmean : ∀ v, mu ((B - C) v) = corr phi v) :
    -deriv (deriv (tiltCharacteristic (operatorExpectation mu one) lambda G B C)) 0 =
      (lambda ^ 2)⁻¹ * (mu ((B + C) one) + 2 * corr phi
        (Ring.inverse (algebraMap ℂ (E →L[ℂ] E) lambda - G) phi)) := by
  let M : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) lambda - G
  let R : E →L[ℂ] E := Ring.inverse M
  let V : E →L[ℂ] E := B - C
  let W : E →L[ℂ] E := B + C
  have hRone : R one = lambda⁻¹ • one := resolvent_apply_one lambda G one hu hlambda hG
  have hRmu (v : E) : mu (R v) = lambda⁻¹ * mu v :=
    expectation_resolvent mu lambda G hu hlambda hstat v
  have hsecond : mu ((R * W * R) one) = (lambda ^ 2)⁻¹ * mu (W one) := by
    calc
      mu ((R * W * R) one) = lambda⁻¹ * mu (W (R one)) := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hRmu]
      _ = lambda⁻¹ * mu (W (lambda⁻¹ • one)) := by rw [hRone]
      _ = (lambda ^ 2)⁻¹ * mu (W one) := by
        simp only [map_smul, pow_two, mul_inv]
        ring
  have hcross : mu ((R * V * R * V * R) one) = (lambda ^ 2)⁻¹ * corr phi (R phi) := by
    calc
      mu ((R * V * R * V * R) one) = lambda⁻¹ * mu (V (R (V (R one)))) := by
        simp only [mul_apply_eq_comp]
        rw [hRmu]
      _ = lambda⁻¹ * corr phi (R (V (R one))) := by rw [hmean]
      _ = lambda⁻¹ * corr phi (R (V (lambda⁻¹ • one))) := by rw [hRone]
      _ = lambda⁻¹ * corr phi (R (lambda⁻¹ • phi)) := by
        rw [map_smul]
        rw [show V one = phi from hdrift]
      _ = (lambda ^ 2)⁻¹ * corr phi (R phi) := by
        simp only [map_smul, pow_two, mul_inv]
        ring
  rw [deriv_deriv_tiltCharacteristic (operatorExpectation mu one) lambda G B C hu]
  change -mu ((2 * R * (-(Complex.I • V)) * R * (-(Complex.I • V)) * R - R * W * R) one) = _
  rw [tilt_hessian_apply, map_sub, map_smul, hsecond, hcross]
  change -((-2 : ℂ) * ((lambda ^ 2)⁻¹ * corr phi (R phi)) -
    (lambda ^ 2)⁻¹ * mu (W one)) = _
  change _ = (lambda ^ 2)⁻¹ * (mu (W one) + 2 * corr phi (R phi))
  ring

end MarkovGreenKubo

end FiniteGreenKubo

namespace FiniteGreenKubo

section MultiTilt

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]
  [NormedAlgebra ℂ A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A generator tilted in all coordinates simultaneously. -/
noncomputable def multiTilt (G : A) (B C : ι → A) (p : ι → ℝ) : A :=
  G + ∑ i, ((Complex.exp ((p i : ℂ) * Complex.I) - 1) • B i +
    (Complex.exp (-(p i : ℂ) * Complex.I) - 1) • C i)

/-- The associated common scalar characteristic function.  Coordinate
Laplace derivatives below are honest one-variable second derivatives of this
same function along the coordinate lines through zero. -/
noncomputable def multiCharacteristic (ell : A →L[ℝ] ℂ) (lambda : ℂ)
    (G : A) (B C : ι → A) (p : ι → ℝ) : ℂ :=
  ell (Ring.inverse (algebraMap ℂ A lambda - multiTilt G B C p))

omit [HasSummableGeomSeries A] [DecidableEq ι] in
lemma multiTilt_zero (G : A) (B C : ι → A) : multiTilt G B C 0 = G := by
  simp [multiTilt]

omit [HasSummableGeomSeries A] in
lemma multiTilt_update_zero (G : A) (B C : ι → A) (i : ι) (t : ℝ) :
    multiTilt G B C (Function.update 0 i t) = tilt G (B i) (C i) t := by
  have hs : (∑ j, ((Complex.exp (((Function.update (0 : ι → ℝ) i t) j : ℂ) * Complex.I) - 1) • B j +
      (Complex.exp (-((Function.update (0 : ι → ℝ) i t) j : ℂ) * Complex.I) - 1) • C j)) =
      (Complex.exp ((t : ℂ) * Complex.I) - 1) • B i +
        (Complex.exp (-(t : ℂ) * Complex.I) - 1) • C i := by
    calc
      _ = (Complex.exp (((Function.update (0 : ι → ℝ) i t) i : ℂ) * Complex.I) - 1) • B i +
          (Complex.exp (-((Function.update (0 : ι → ℝ) i t) i : ℂ) * Complex.I) - 1) • C i := by
        apply Finset.sum_eq_single i
        · intro j hj hji
          simp [Function.update, hji]
        · simp
      _ = _ := by simp
  rw [multiTilt, hs]
  simp only [tilt]
  abel

omit [HasSummableGeomSeries A] in
lemma multiCharacteristic_update_zero (ell : A →L[ℝ] ℂ) (lambda : ℂ)
    (G : A) (B C : ι → A) (i : ι) (t : ℝ) :
    multiCharacteristic ell lambda G B C (Function.update 0 i t) =
      tiltCharacteristic ell lambda G (B i) (C i) t := by
  simp only [multiCharacteristic, tiltCharacteristic, tiltResolvent,
    multiTilt_update_zero]

end MultiTilt

section FiniteCoordinateGreenKubo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Finite-coordinate Green--Kubo formula.**  If the total instantaneous
second-moment mass is `2` (for square ice this is the ice rule/total jump rate),
the negative Laplacian of the common tilted characteristic satisfies exactly
`lambda^2 D(lambda) = 2 + 2 * sum_i corr(Phi_i, R Phi_i)`. -/
theorem greenKubo_finite_coordinates (mu : E →L[ℂ] ℂ) (lambda : ℂ)
    (G : E →L[ℂ] E) (B C : ι → E →L[ℂ] E) (one : E) (phi : ι → E)
    (corr : E →L[ℂ] (E →L[ℂ] ℂ))
    (hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) lambda - G)) (hlambda : lambda ≠ 0)
    (hG : G one = 0) (hstat : ∀ v, mu (G v) = 0)
    (hdrift : ∀ i, (B i - C i) one = phi i)
    (hmean : ∀ i v, mu ((B i - C i) v) = corr (phi i) v)
    (hmass : ∑ i, mu ((B i + C i) one) = 2) :
    lambda ^ 2 * ∑ i, (-deriv (deriv fun t =>
      multiCharacteristic (operatorExpectation mu one) lambda G B C
        (Function.update 0 i t)) 0) =
      2 + 2 * ∑ i, corr (phi i)
        (Ring.inverse (algebraMap ℂ (E →L[ℂ] E) lambda - G) (phi i)) := by
  let R : E →L[ℂ] E := Ring.inverse (algebraMap ℂ (E →L[ℂ] E) lambda - G)
  have hcoord (i : ι) :
      -deriv (deriv fun t => multiCharacteristic (operatorExpectation mu one)
        lambda G B C (Function.update 0 i t)) 0 =
        (lambda ^ 2)⁻¹ * (mu ((B i + C i) one) + 2 * corr (phi i) (R (phi i))) := by
    have hfun : (fun t => multiCharacteristic (operatorExpectation mu one)
        lambda G B C (Function.update 0 i t)) =
        tiltCharacteristic (operatorExpectation mu one) lambda G (B i) (C i) := by
      funext t
      exact multiCharacteristic_update_zero (operatorExpectation mu one) lambda G B C i t
    rw [hfun]
    exact neg_deriv_deriv_markov_characteristic mu lambda G (B i) (C i) one (phi i)
      corr hu hlambda hG hstat (hdrift i) (hmean i)
  have hscaled (i : ι) :
      lambda ^ 2 * (-deriv (deriv fun t =>
        multiCharacteristic (operatorExpectation mu one) lambda G B C
          (Function.update 0 i t)) 0) =
        mu ((B i + C i) one) + 2 * corr (phi i) (R (phi i)) := by
    rw [hcoord, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hlambda), one_mul]
  calc
    lambda ^ 2 * ∑ i, (-deriv (deriv fun t =>
      multiCharacteristic (operatorExpectation mu one) lambda G B C
        (Function.update 0 i t)) 0) =
        ∑ i, lambda ^ 2 * (-deriv (deriv fun t =>
          multiCharacteristic (operatorExpectation mu one) lambda G B C
            (Function.update 0 i t)) 0) := by rw [Finset.mul_sum]
    _ = ∑ i, (mu ((B i + C i) one) + 2 * corr (phi i) (R (phi i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hscaled i
    _ = 2 + 2 * ∑ i, corr (phi i) (R (phi i)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass]

/-- Real-mass form used in the paper. Only the scalar is specialized;
all the analytic steps above are unchanged. -/
theorem greenKubo_finite_coordinates_real (mu : E →L[ℂ] ℂ) (lambda : ℝ)
    (G : E →L[ℂ] E) (B C : ι → E →L[ℂ] E) (one : E) (phi : ι → E)
    (corr : E →L[ℂ] (E →L[ℂ] ℂ)) (hlambda : 0 < lambda)
    (hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) (lambda : ℂ) - G))
    (hG : G one = 0) (hstat : ∀ v, mu (G v) = 0)
    (hdrift : ∀ i, (B i - C i) one = phi i)
    (hmean : ∀ i v, mu ((B i - C i) v) = corr (phi i) v)
    (hmass : ∑ i, mu ((B i + C i) one) = 2) :
    (lambda : ℂ) ^ 2 * ∑ i, (-deriv (deriv fun t =>
      multiCharacteristic (operatorExpectation mu one) (lambda : ℂ) G B C
        (Function.update 0 i t)) 0) =
      2 + 2 * ∑ i, corr (phi i)
        (Ring.inverse (algebraMap ℂ (E →L[ℂ] E) (lambda : ℂ) - G) (phi i)) :=
  greenKubo_finite_coordinates mu (lambda : ℂ) G B C one phi corr hu
    (Complex.ofReal_ne_zero.mpr hlambda.ne') hG hstat hdrift hmean hmass

end FiniteCoordinateGreenKubo

end FiniteGreenKubo

namespace FiniteGreenKubo
namespace FlatWalkExample

open scoped BigOperators

/-- One state, with positive and negative jumps both of rate `1/2` in each
of the two coordinates. The total jump rate is two and the drift is zero. -/
noncomputable def flatRate : ℂ →L[ℂ] ℂ := (2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ
noncomputable def flatB : Fin 2 → (ℂ →L[ℂ] ℂ) := fun _ => flatRate
noncomputable def flatMu : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
noncomputable def flatCharacteristic (lambda : ℂ) (p : Fin 2 → ℝ) : ℂ :=
  multiCharacteristic (operatorExpectation flatMu 1) lambda 0 flatB flatB p

/-- Nonvacuity test for the exact mass/two normalization. The underlying
flat walk has independent coordinates and no corrector, so `lambda^2 D = 2`. -/
theorem flatWalk_greenKubo (lambda : ℂ) (hlambda : lambda ≠ 0) :
    lambda ^ 2 * ∑ i : Fin 2, (-deriv (deriv fun t =>
      flatCharacteristic lambda (Function.update 0 i t)) 0) = 2 := by
  have hu : IsUnit (algebraMap ℂ (ℂ →L[ℂ] ℂ) lambda - 0) := by
    simpa using (isUnit_iff_ne_zero.mpr hlambda).map
      (algebraMap ℂ (ℂ →L[ℂ] ℂ))
  have h := greenKubo_finite_coordinates (ι := Fin 2) flatMu lambda 0 flatB flatB
    1 (fun _ => 0) 0 hu hlambda (by simp) (by simp) (by simp [flatB])
    (by simp [flatB, flatMu]) (by
      simp [flatB, flatRate, flatMu]
      ring)
  simpa [flatCharacteristic] using h

end FlatWalkExample
end FiniteGreenKubo
