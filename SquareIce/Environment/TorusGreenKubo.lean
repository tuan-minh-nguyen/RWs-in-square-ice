/-
The finite-torus square-ice instance of the abstract resolvent Green--Kubo
formula. The positive and backward tilt operators below are transition
operators, not their drift difference. Everything in this file is
finite-volume; no infinite-volume statement is implied.
-/
import SquareIce.Environment.Finite
import SquareIce.Analysis.FiniteResolvent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.PicardGroup

noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset

namespace SquareIce.FiniteTorusGreenKubo

open SquareIce.Environment
open SquareIce.Environment.Torus

variable (n : ℕ) [NeZero n]

/-- Complex observables on the finite six-vertex torus, with its ordinary
finite-dimensional Hilbert-space structure. The uniform probability measure
is uniformly equivalent to this reference Hilbert norm. -/
abbrev Observable := EuclideanSpace ℂ (IceEnvironment n)

/-- Embed a function into the `ℓ²` type synonym. -/
def vec (f : IceEnvironment n → ℂ) : Observable n := WithLp.toLp 2 f

@[simp] lemma vec_apply (f : IceEnvironment n → ℂ) (ω : IceEnvironment n) :
    vec n f ω = f ω := rfl

private def toCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : Observable n →ₗ[ℂ] F) : Observable n →L[ℂ] F :=
  LinearMap.toContinuousLinearMap T

/-- Complex expectation under normalized uniform torus measure. -/
def muLinear : Observable n →ₗ[ℂ] ℂ where
  toFun f := ∑ ω, ((uniformData n).mass ω : ℂ) * f ω
  map_add' f g := by
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    ring

def mu : Observable n →L[ℂ] ℂ := toCLM n (muLinear n)

@[simp] lemma mu_apply (f : Observable n) :
    mu n f = ∑ ω, ((uniformData n).mass ω : ℂ) * f ω := rfl

/-- The forward rate-weighted transition in coordinate `i`. -/
def forwardLinear (i : Fin 2) : Observable n →ₗ[ℂ] Observable n where
  toFun f := vec n (fun ω => ((uniformData n).forwardRate ω i : ℂ) *
    f ((uniformData n).step i +ᵥ ω))
  map_add' f g := by
    apply PiLp.ext
    intro ω
    simp only [vec_apply, PiLp.add_apply, mul_add]
  map_smul' c f := by
    apply PiLp.ext
    intro ω
    simp only [vec_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The backward rate-weighted transition in coordinate `i`. -/
def backwardLinear (i : Fin 2) : Observable n →ₗ[ℂ] Observable n where
  toFun f := vec n (fun ω => ((uniformData n).backwardRate ω i : ℂ) *
    f (-(uniformData n).step i +ᵥ ω))
  map_add' f g := by
    apply PiLp.ext
    intro ω
    simp only [vec_apply, PiLp.add_apply, mul_add]
  map_smul' c f := by
    apply PiLp.ext
    intro ω
    simp only [vec_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `B_i` is literally `(1+ω_i(0))/2 F(τ_{e_i}ω)`, not a drift operator. -/
def B (i : Fin 2) : Observable n →L[ℂ] Observable n :=
  toCLM n (forwardLinear n i)

/-- `C_i` is literally `(1-ω_i(-e_i))/2 F(τ_{-e_i}ω)`. -/
def C (i : Fin 2) : Observable n →L[ℂ] Observable n :=
  toCLM n (backwardLinear n i)

@[simp] lemma B_apply (i : Fin 2) (f : Observable n) (ω : IceEnvironment n) :
    B n i f ω = ((uniformData n).forwardRate ω i : ℂ) *
      f ((uniformData n).step i +ᵥ ω) := rfl

@[simp] lemma C_apply (i : Fin 2) (f : Observable n) (ω : IceEnvironment n) :
    C n i f ω = ((uniformData n).backwardRate ω i : ℂ) *
      f (-(uniformData n).step i +ᵥ ω) := rfl

/-- The actual complexified environment generator (eq:def.G). -/
def generatorLinear : Observable n →ₗ[ℂ] Observable n where
  toFun f := vec n (fun ω => ∑ i,
    (((uniformData n).forwardRate ω i : ℂ) *
        (f ((uniformData n).step i +ᵥ ω) - f ω) +
      ((uniformData n).backwardRate ω i : ℂ) *
        (f (-(uniformData n).step i +ᵥ ω) - f ω)))
  map_add' f g := by
    apply PiLp.ext
    intro ω
    simp only [vec_apply, PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' c f := by
    apply PiLp.ext
    intro ω
    simp only [vec_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def G : Observable n →L[ℂ] Observable n := toCLM n (generatorLinear n)

@[simp] lemma G_apply (f : Observable n) (ω : IceEnvironment n) :
    G n f ω = ∑ i,
      (((uniformData n).forwardRate ω i : ℂ) *
          (f ((uniformData n).step i +ᵥ ω) - f ω) +
        ((uniformData n).backwardRate ω i : ℂ) *
          (f (-(uniformData n).step i +ᵥ ω) - f ω)) := rfl

def one : Observable n := vec n (fun _ => 1)

/-- Nguyen's local drift `(ω_i(0)+ω_i(-e_i))/2`, complexified. -/
def phi (i : Fin 2) : Observable n := vec n (fun ω =>
  ((((uniformData n).arrow ω i +
      (uniformData n).arrow (-(uniformData n).step i +ᵥ ω) i) / 2 : ℝ) : ℂ))

/-- Bilinear (not sesquilinear) stationary correlation, as in the proof of
(eq:G.first.mean). -/
def correlationLinear (f : Observable n) : Observable n →ₗ[ℂ] ℂ where
  toFun g := ∑ ω, ((uniformData n).mass ω : ℂ) * f ω * g ω
  map_add' g h := by
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    ring

def correlationOuterLinear :
    Observable n →ₗ[ℂ] (Observable n →L[ℂ] ℂ) where
  toFun f := toCLM n (correlationLinear n f)
  map_add' f g := by
    ext h
    simp only [toCLM, LinearMap.coe_toContinuousLinearMap', correlationLinear,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply,
      add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  map_smul' c f := by
    ext h
    simp only [toCLM, LinearMap.coe_toContinuousLinearMap', correlationLinear,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, RingHom.id_apply,
      smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    ring

def corr : Observable n →L[ℂ] (Observable n →L[ℂ] ℂ) :=
  toCLM n (correlationOuterLinear n)

@[simp] lemma corr_apply (f g : Observable n) :
    corr n f g = ∑ ω, ((uniformData n).mass ω : ℂ) * f ω * g ω := rfl

/-- Conservation of the genuine finite-torus generator. -/
lemma generator_one : G n (one n) = 0 := by
  apply PiLp.ext
  intro ω
  simp [G_apply, one]

/-- Drift obtained from the two actual transition operators. -/
lemma drift_one (i : Fin 2) : (B n i - C n i) (one n) = phi n i := by
  apply PiLp.ext
  intro ω
  simp only [vec_apply, sub_apply, PiLp.sub_apply, B_apply, C_apply, one, phi]
  push_cast
  unfold Data.forwardRate Data.backwardRate
  push_cast
  ring


/-- Translation invariance of the complex uniform expectation. -/
lemma mu_comp_vadd (z : Vertex n) (f : Observable n) :
    mu n (vec n (fun ω => f (z +ᵥ ω))) = mu n f := by
  simp only [mu_apply, vec_apply]
  calc
    (∑ ω, ((uniformData n).mass ω : ℂ) * f (z +ᵥ ω)) =
        ∑ ω, ((uniformData n).mass (z +ᵥ ω) : ℂ) * f (z +ᵥ ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [uniformData_massInvariant]
    _ = ∑ ω, ((uniformData n).mass ω : ℂ) * f ω := by
      simpa only [AddAction.toPerm_apply] using
        (Equiv.sum_comp (AddAction.toPerm z)
          (fun ω => ((uniformData n).mass ω : ℂ) * f ω))

/-- Real part of the complex generator is the reviewed real generator. -/
lemma G_re (f : Observable n) :
    (fun ω => (G n f ω).re) =
      (uniformData n).generator (fun ω => (f ω).re) := by
  funext ω
  simp [G_apply, Data.generator, Data.jump]

/-- Imaginary part of the complex generator is the reviewed real generator. -/
lemma G_im (f : Observable n) :
    (fun ω => (G n f ω).im) =
      (uniformData n).generator (fun ω => (f ω).im) := by
  funext ω
  simp [G_apply, Data.generator, Data.jump]

/-- Infinitesimal stationarity, with no reversibility assumption. -/
lemma stationary (f : Observable n) : mu n (G n f) = 0 := by
  have hre := uniform_expectation_generator n (fun ω => (f ω).re)
  have him := uniform_expectation_generator n (fun ω => (f ω).im)
  apply Complex.ext
  · simpa [mu_apply, Data.expectation, G_apply, Data.generator, Data.jump] using hre
  · simpa [mu_apply, Data.expectation, G_apply, Data.generator, Data.jump] using him

/-- Translation-compensated first tilt mean (eq:G.first.mean). -/
lemma first_mean (i : Fin 2) (v : Observable n) :
    mu n ((B n i - C n i) v) = corr n (phi n i) v := by
  let D := uniformData n
  have hf :
      (∑ ω, (D.mass ω : ℂ) *
        ((D.forwardRate ω i : ℂ) * v (D.step i +ᵥ ω))) =
      ∑ ω, (D.mass ω : ℂ) *
        ((D.forwardRate (-D.step i +ᵥ ω) i : ℂ) * v ω) := by
    apply Fintype.sum_equiv (AddAction.toPerm (D.step i))
    intro ω
    simp only [AddAction.toPerm_apply, neg_vadd_vadd]
    rw [uniformData_massInvariant]
  have hb :
      (∑ ω, (D.mass ω : ℂ) *
        ((D.backwardRate ω i : ℂ) * v (-D.step i +ᵥ ω))) =
      ∑ ω, (D.mass ω : ℂ) *
        ((D.backwardRate (D.step i +ᵥ ω) i : ℂ) * v ω) := by
    apply Fintype.sum_equiv (AddAction.toPerm (-D.step i))
    intro ω
    simp only [AddAction.toPerm_apply, vadd_neg_vadd]
    rw [uniformData_massInvariant]
  simp only [mu_apply, sub_apply, PiLp.sub_apply, B_apply, C_apply,
    corr_apply, phi, vec_apply]
  change (∑ ω, (D.mass ω : ℂ) *
      ((D.forwardRate ω i : ℂ) * v (D.step i +ᵥ ω) -
        (D.backwardRate ω i : ℂ) * v (-D.step i +ᵥ ω))) = _
  calc
    _ = (∑ ω, (D.mass ω : ℂ) *
          ((D.forwardRate ω i : ℂ) * v (D.step i +ᵥ ω))) -
        ∑ ω, (D.mass ω : ℂ) *
          ((D.backwardRate ω i : ℂ) * v (-D.step i +ᵥ ω)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = (∑ ω, (D.mass ω : ℂ) *
          ((D.forwardRate (-D.step i +ᵥ ω) i : ℂ) * v ω)) -
        ∑ ω, (D.mass ω : ℂ) *
          ((D.backwardRate (D.step i +ᵥ ω) i : ℂ) * v ω) := by rw [hf, hb]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      dsimp [D]
      simp only [Data.forwardRate, Data.backwardRate, neg_vadd_vadd]
      push_cast
      ring

/-- The instantaneous rate in one coordinate, as a real expectation. -/
lemma coordinate_rate (i : Fin 2) :
    mu n ((B n i + C n i) (one n)) =
      (((uniformData n).expectation (fun ω =>
        (uniformData n).forwardRate ω i +
          (uniformData n).backwardRate ω i) : ℝ) : ℂ) := by
  simp only [mu_apply, add_apply, PiLp.add_apply, B_apply, C_apply,
    one, vec_apply, mul_one, Data.expectation]
  push_cast
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- The ice rule gives total instantaneous second-moment mass exactly two. -/
lemma total_mass_two :
    ∑ i, mu n ((B n i + C n i) (one n)) = 2 := by
  let D := uniformData n
  have htotal : (fun ω => ∑ i, (D.forwardRate ω i + D.backwardRate ω i)) =
      (fun _ => (2 : ℝ)) := by
    funext ω
    exact uniform_total_exit_rate n ω
  calc
    ∑ i, mu n ((B n i + C n i) (one n)) =
        (((∑ i, D.expectation (fun ω =>
          D.forwardRate ω i + D.backwardRate ω i)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact coordinate_rate n i
    _ = ((D.expectation (fun ω =>
          ∑ i, (D.forwardRate ω i + D.backwardRate ω i)) : ℝ) : ℂ) := by
      congr 1
      simp only [Data.expectation, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = 2 := by
      rw [htotal]
      simp only [Data.expectation, ← Finset.sum_mul]
      rw [show (∑ ω, D.mass ω) = 1 from uniformData_total_mass n]
      norm_num


/-- Every uniform torus weight is strictly positive. -/
lemma mass_pos (ω : IceEnvironment n) : 0 < (uniformData n).mass ω := by
  simp only [uniformData]
  exact inv_pos.mpr (by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (IceEnvironment n)))

lemma normSq_nonneg (u : IceEnvironment n → ℝ) :
    0 ≤ (uniformData n).normSq u := by
  unfold Data.normSq Data.pairing Data.expectation
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (uniformData_mass_nonneg n ω) (mul_self_nonneg _)

/-- The weighted real `L²` norm is definite on the finite state space. -/
lemma eq_zero_of_normSq_eq_zero {u : IceEnvironment n → ℝ}
    (hu : (uniformData n).normSq u = 0) : u = 0 := by
  have hsum : (∑ ω, (uniformData n).mass ω * (u ω * u ω)) = 0 := hu
  have hnonneg : ∀ ω ∈ (Finset.univ : Finset (IceEnvironment n)),
      0 ≤ (uniformData n).mass ω * (u ω * u ω) := by
    intro ω _
    exact mul_nonneg (uniformData_mass_nonneg n ω) (mul_self_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  funext ω
  have hterm := hz ω (Finset.mem_univ ω)
  have hsquare : u ω * u ω = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (mass_pos n ω))
  exact mul_self_eq_zero.mp hsquare

/-- Positive-mass real resolvent equations have trivial kernel, by the exact
Dirichlet energy identity rather than by an assumed semigroup bound. -/
lemma real_resolvent_eq_zero {lambda : ℝ} (hlambda : 0 < lambda)
    (u : IceEnvironment n → ℝ)
    (hu : (fun ω => lambda * u ω - (uniformData n).generator u ω) = 0) :
    u = 0 := by
  let D := uniformData n
  have henergy := D.resolvent_energy (uniformData_massInvariant n)
    (uniformData_iceRule n) lambda u 0 hu
  have hnonneg : 0 ≤ lambda * D.normSq u := mul_nonneg hlambda.le (normSq_nonneg n u)
  have hdir : 0 ≤ D.dirichlet u := uniform_dirichlet_nonneg n u
  have hzero : lambda * D.normSq u + D.dirichlet u = 0 := by
    simpa [Data.pairing, Data.expectation] using henergy.symm
  have hlamzero : lambda * D.normSq u = 0 := le_antisymm (by linarith) hnonneg
  apply eq_zero_of_normSq_eq_zero n
  exact (mul_eq_zero.mp hlamzero).resolve_left hlambda.ne'

/-- Complex positive-mass resolvent kernel, reduced to its real and imaginary
parts. -/
lemma complex_resolvent_eq_zero {lambda : ℝ} (hlambda : 0 < lambda)
    (f : Observable n)
    (hf : (algebraMap ℂ (Observable n →L[ℂ] Observable n) (lambda : ℂ) - G n) f = 0) :
    f = 0 := by
  let D := uniformData n
  have hreal : (fun ω => lambda * (f ω).re - D.generator (fun ω => (f ω).re) ω) = 0 := by
    funext ω
    have hω := congrArg Complex.re (congrArg (fun g : Observable n => g ω) hf)
    simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
      PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.zero_re] at hω
    change lambda * (f ω).re - D.generator (fun η => (f η).re) ω = 0
    rw [← congrFun (G_re n f) ω]
    exact hω
  have himag : (fun ω => lambda * (f ω).im - D.generator (fun ω => (f ω).im) ω) = 0 := by
    funext ω
    have hω := congrArg Complex.im (congrArg (fun g : Observable n => g ω) hf)
    simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
      PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.zero_im] at hω
    change lambda * (f ω).im - D.generator (fun η => (f η).im) ω = 0
    rw [← congrFun (G_im n f) ω]
    exact hω
  have hrzero := real_resolvent_eq_zero n hlambda _ hreal
  have hizero := real_resolvent_eq_zero n hlambda _ himag
  apply PiLp.ext
  intro ω
  apply Complex.ext
  · exact congrFun hrzero ω
  · exact congrFun hizero ω

lemma base_resolvent_injective {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Injective
      (algebraMap ℂ (Observable n →L[ℂ] Observable n) (lambda : ℂ) - G n) := by
  intro f g hfg
  have hz : f - g = 0 := by
    apply complex_resolvent_eq_zero n hlambda
    rw [map_sub, hfg, sub_self]
  exact sub_eq_zero.mp hz

lemma base_resolvent_bijective {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Bijective
      (algebraMap ℂ (Observable n →L[ℂ] Observable n) (lambda : ℂ) - G n) := by
  let M : Observable n →L[ℂ] Observable n :=
    algebraMap ℂ (Observable n →L[ℂ] Observable n) (lambda : ℂ) - G n
  have hi : Function.Injective M := base_resolvent_injective n hlambda
  have hs : Function.Surjective M.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hi
  exact ⟨hi, hs⟩

/-- The final non-algebraic premise: the actual positive-mass base resolvent
is invertible on the finite torus. -/
lemma base_resolvent_isUnit {lambda : ℝ} (hlambda : 0 < lambda) :
    IsUnit (algebraMap ℂ (Observable n →L[ℂ] Observable n) (lambda : ℂ) - G n) :=
  FiniteGreenKubo.isUnit_algebraMap_sub_of_bijective (lambda : ℂ) (G n)
    (base_resolvent_bijective n hlambda)


/-- The abstract multi-coordinate tilt is the literal complexified formula
(eq:tilted.G), with no redefinition of `B` or `C` as drift differences. -/
lemma multiTilt_apply (p : Fin 2 → ℝ) (f : Observable n) (ω : IceEnvironment n) :
    FiniteGreenKubo.multiTilt (G n) (B n) (C n) p f ω =
      ∑ i,
        (((uniformData n).forwardRate ω i : ℂ) *
            (Complex.exp ((p i : ℂ) * Complex.I) *
              f ((uniformData n).step i +ᵥ ω) - f ω) +
          ((uniformData n).backwardRate ω i : ℂ) *
            (Complex.exp (-(p i : ℂ) * Complex.I) *
              f (-(uniformData n).step i +ᵥ ω) - f ω)) := by
  simp only [FiniteGreenKubo.multiTilt, WithLp.ofLp_add, WithLp.ofLp_sum,
    _root_.sum_apply, Finset.sum_apply, G_apply, add_apply, PiLp.add_apply, Pi.add_apply, smul_apply,
    PiLp.smul_apply, B_apply, C_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Finite-torus square-ice Green--Kubo formula.**  Every model-specific
premise of `FiniteGreenKubo.greenKubo_finite_coordinates_real` is constructed
and proved above.  The only parameters are a nonzero torus period and a
positive real mass.  This theorem does not assert an infinite-volume limit. -/
theorem greenKubo_finite_torus_real {lambda : ℝ} (hlambda : 0 < lambda) :
    (lambda : ℂ) ^ 2 * ∑ i, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation (mu n) (one n)) (lambda : ℂ)
        (G n) (B n) (C n) (Function.update 0 i t)) 0) =
      2 + 2 * ∑ i, corr n (phi n i)
        (Ring.inverse
          (algebraMap ℂ (Observable n →L[ℂ] Observable n) (lambda : ℂ) - G n)
          (phi n i)) :=
  FiniteGreenKubo.greenKubo_finite_coordinates_real
    (mu n) lambda (G n) (B n) (C n) (one n) (phi n) (corr n) hlambda
    (base_resolvent_isUnit n hlambda) (generator_one n) (stationary n)
    (drift_one n) (first_mean n) (total_mass_two n)

end SquareIce.FiniteTorusGreenKubo
