/-
Laplace-time differentiation of the finite-torus annealed characteristic.
The two actual coordinate derivatives are computed from the explicit walk, and
then tied to the resolvent Green--Kubo characteristic.  Finite volume only.
-/
import SquareIce.Analysis.Resolvent.PathCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Moments.IntegrableExpMul

noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory ProbabilityTheory
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.Environment.Torus

/-- Polynomial-exponential dominators on the positive-time Laplace domain. -/
lemma integrable_time_pow_mul_exp (n : ℕ) {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-lambda * t)) (Set.Ioi 0) := by
  apply ProbabilityTheory.integrable_pow_mul_exp_of_integrable_exp_mul
    (μ := volume.restrict (Set.Ioi 0)) (X := fun t : ℝ => t)
    (v := -lambda) (t := lambda / 2) (by linarith) (n := n)
  · change IntegrableOn (fun x : ℝ => Real.exp ((-lambda + lambda / 2) * x)) (Set.Ioi 0)
    exact integrableOn_exp_mul_Ioi (by linarith) 0
  · change IntegrableOn (fun x : ℝ => Real.exp ((-lambda - lambda / 2) * x)) (Set.Ioi 0)
    exact integrableOn_exp_mul_Ioi (by linarith) 0

lemma integrable_time_exp_mul_linear {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (fun t : ℝ => Real.exp (-lambda * t) * (2 * t)) (Set.Ioi 0) := by
  have h := (integrable_time_pow_mul_exp 1 hlambda).const_mul (2 : ℝ)
  apply h.congr
  filter_upwards with t
  simp only [pow_one]
  ring

lemma integrable_time_exp_mul_quadratic {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (fun t : ℝ => Real.exp (-lambda * t) * ((2 * t) ^ 2 + 2 * t))
      (Set.Ioi 0) := by
  have h₂ := (integrable_time_pow_mul_exp 2 hlambda).const_mul (4 : ℝ)
  have h₁ := (integrable_time_pow_mul_exp 1 hlambda).const_mul (2 : ℝ)
  apply (h₂.add h₁).congr
  filter_upwards with t
  simp only [Pi.add_apply, pow_one]
  ring

lemma integrable_damped_annealedCharacteristic (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) :
    IntegrableOn (fun t : ℝ => (Real.exp (-lambda * t) : ℂ) *
      annealedCharacteristic n p t) (Set.Ioi 0) := by
  have hdom := integrableOn_exp_mul_Ioi (a := -lambda) (by linarith) 0
  apply hdom.mono'
  · have hexp : Continuous (fun t : ℝ => (Real.exp (-lambda * t) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact (hexp.mul (continuous_annealedCharacteristic n p)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos (-lambda * t))]
    simpa using mul_le_mul_of_nonneg_left (norm_annealedCharacteristic_le n ht.le p)
      (Real.exp_pos (-lambda * t)).le

lemma integrable_damped_annealedFirst (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) (i : Fin 2) :
    IntegrableOn (fun t : ℝ => (Real.exp (-lambda * t) : ℂ) *
      annealedFirst n p t i) (Set.Ioi 0) := by
  apply (integrable_time_exp_mul_linear hlambda).mono'
  · have hexp : AEMeasurable (fun t : ℝ => (Real.exp (-lambda * t) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aemeasurable
    exact (hexp.mul (aemeasurable_annealedFirst n p i)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos (-lambda * t))]
    exact mul_le_mul_of_nonneg_left (norm_annealedFirst_le n ht.le p i)
      (Real.exp_pos (-lambda * t)).le

lemma integrable_damped_annealedSecond (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) (i : Fin 2) :
    IntegrableOn (fun t : ℝ => (Real.exp (-lambda * t) : ℂ) *
      annealedSecond n p t i) (Set.Ioi 0) := by
  apply (integrable_time_exp_mul_quadratic hlambda).mono'
  · have hexp : AEMeasurable (fun t : ℝ => (Real.exp (-lambda * t) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aemeasurable
    exact (hexp.mul (aemeasurable_annealedSecond n p i)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos (-lambda * t))]
    exact mul_le_mul_of_nonneg_left (norm_annealedSecond_le n ht.le p i)
      (Real.exp_pos (-lambda * t)).le

lemma finiteF_eq_integral_annealedCharacteristic (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) :
    finiteF n lambda p = ∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
      annealedCharacteristic n p t := by
  simpa only [annealedCharacteristic, Complex.real_smul] using
    finiteF_eq_integral_quenchedOrbit n hlambda p

end SquareIce.Environment.Torus

namespace SquareIce.Environment.Torus

/-- First differentiation under the positive-time Laplace integral. -/
lemma hasDerivAt_integral_annealedCharacteristic (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
        annealedCharacteristic n (Function.update p i s) t)
      (∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
        annealedFirst n (Function.update p i u) t i) u := by
  let F : ℝ → ℝ → ℂ := fun s t => (Real.exp (-lambda * t) : ℂ) *
    annealedCharacteristic n (Function.update p i s) t
  let F' : ℝ → ℝ → ℂ := fun s t => (Real.exp (-lambda * t) : ℂ) *
    annealedFirst n (Function.update p i s) t i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (F := F) (F' := F')
    (bound := fun t : ℝ => Real.exp (-lambda * t) * (2 * t))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  · specialize h (by
      filter_upwards with s
      exact (integrable_damped_annealedCharacteristic n hlambda
        (Function.update p i s)).1)
    specialize h (integrable_damped_annealedCharacteristic n hlambda
      (Function.update p i u))
    specialize h (integrable_damped_annealedFirst n hlambda
      (Function.update p i u) i).1
    specialize h (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro s _
      dsimp [F']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos (-lambda * t))]
      exact mul_le_mul_of_nonneg_left
        (norm_annealedFirst_le n ht.le (Function.update p i s) i)
        (Real.exp_pos (-lambda * t)).le)
    specialize h (integrable_time_exp_mul_linear hlambda)
    specialize h (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro s _
      exact (hasDerivAt_annealedCharacteristic_update n ht.le p i s).const_mul _)
    exact h.2

/-- Second differentiation under the same time integral, with the exact
quadratic Poisson dominant. -/
lemma hasDerivAt_integral_annealedFirst (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
        annealedFirst n (Function.update p i s) t i)
      (∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
        annealedSecond n (Function.update p i u) t i) u := by
  let F : ℝ → ℝ → ℂ := fun s t => (Real.exp (-lambda * t) : ℂ) *
    annealedFirst n (Function.update p i s) t i
  let F' : ℝ → ℝ → ℂ := fun s t => (Real.exp (-lambda * t) : ℂ) *
    annealedSecond n (Function.update p i s) t i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (F := F) (F' := F')
    (bound := fun t : ℝ => Real.exp (-lambda * t) * ((2 * t) ^ 2 + 2 * t))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  · specialize h (by
      filter_upwards with s
      exact (integrable_damped_annealedFirst n hlambda
        (Function.update p i s) i).1)
    specialize h (integrable_damped_annealedFirst n hlambda
      (Function.update p i u) i)
    specialize h (integrable_damped_annealedSecond n hlambda
      (Function.update p i u) i).1
    specialize h (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro s _
      dsimp [F']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos (-lambda * t))]
      exact mul_le_mul_of_nonneg_left
        (norm_annealedSecond_le n ht.le (Function.update p i s) i)
        (Real.exp_pos (-lambda * t)).le)
    specialize h (integrable_time_exp_mul_quadratic hlambda)
    specialize h (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro s _
      exact (hasDerivAt_annealedFirst_update n ht.le p i s).const_mul _)
    exact h.2

lemma hasDerivAt_finiteF_update (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => finiteF n lambda (Function.update p i s))
      (∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
        annealedFirst n (Function.update p i u) t i) u := by
  apply (hasDerivAt_integral_annealedCharacteristic n hlambda p i u).congr_of_eventuallyEq
  filter_upwards with s
  exact finiteF_eq_integral_annealedCharacteristic n hlambda (Function.update p i s)

lemma hasDerivAt_deriv_finiteF_update (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (deriv fun s : ℝ => finiteF n lambda (Function.update p i s))
      (∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
        annealedSecond n (Function.update p i u) t i) u := by
  apply (hasDerivAt_integral_annealedFirst n hlambda p i u).congr_of_eventuallyEq
  filter_upwards with s
  exact (hasDerivAt_finiteF_update n hlambda p i s).deriv

/-- Genuine second coordinate derivative of the Laplace characteristic,
written with the explicit quenched path second derivative. -/
lemma deriv_deriv_finiteF_update (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    deriv (deriv fun s : ℝ => finiteF n lambda (Function.update p i s)) u =
      ∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
        annealedSecond n (Function.update p i u) t i :=
  (hasDerivAt_deriv_finiteF_update n hlambda p i u).deriv

end SquareIce.Environment.Torus

namespace SquareIce.Environment.Torus

lemma sum_neg_pathSecond_zero (n : ℕ) [NeZero n] (k : ℕ)
    (ω : IceEnvironment n) :
    ∑ i, -pathSecond n k (fun _ => 0) i ω = (pathSecondMoment n k ω : ℂ) := by
  simp_rw [neg_pathSecond_zero]
  rw [Finset.sum_comm]
  unfold pathSecondMoment
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [sqNorm, Fin.sum_univ_two, displacementCoordinate_zero,
    displacementCoordinate_one]
  push_cast
  ring

lemma summable_quenchedSecond_terms (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (ω : IceEnvironment n) :
    Summable (fun k : ℕ => rateTwoPoissonWeight t k • pathSecond n k p i ω) := by
  apply Summable.of_norm_bounded (summable_nat_sq_mul_rateTwoPoissonWeight t)
  intro k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
  nlinarith [norm_pathSecond_le n k p i ω, rateTwoPoissonWeight_nonneg ht k]

lemma sum_neg_quenchedSecond_zero (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (ω : IceEnvironment n) :
    ∑ i, -quenchedSecond n t (fun _ => 0) i ω = (quenchedSecondMoment n t ω : ℂ) := by
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Summable (fun k : ℕ =>
      -(rateTwoPoissonWeight t k • pathSecond n k (fun _ => 0) i ω)) := by
    intro i _
    exact (summable_quenchedSecond_terms n ht (fun _ => 0) i ω).neg
  unfold quenchedSecond
  simp_rw [← tsum_neg]
  rw [← Summable.tsum_finsetSum hs]
  simp_rw [← smul_neg]
  rw [quenchedSecondMoment, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [← Finset.smul_sum, sum_neg_pathSecond_zero]
  push_cast
  exact Complex.real_smul

/-- The exact real annealed second moment of the integer lattice displacement. -/
def annealedSecondMoment (n : ℕ) [NeZero n] (t : ℝ) : ℝ :=
  ∑ ω : IceEnvironment n, (uniformData n).mass ω * quenchedSecondMoment n t ω

lemma sum_neg_annealedSecond_zero (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ i, -annealedSecond n (fun _ => 0) t i = (annealedSecondMoment n t : ℂ) := by
  unfold annealedSecond annealedSecondMoment
  calc
    (∑ i, -(∑ ω, ((uniformData n).mass ω : ℂ) *
        quenchedSecond n t (fun _ => 0) i ω)) =
        ∑ i, ∑ ω, -(((uniformData n).mass ω : ℂ) *
          quenchedSecond n t (fun _ => 0) i ω) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
    _ = ∑ ω, ∑ i, ((uniformData n).mass ω : ℂ) *
        (-quenchedSecond n t (fun _ => 0) i ω) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro ω _
      rw [mul_neg]
    _ = ∑ ω, ((uniformData n).mass ω : ℂ) *
        (∑ i, -quenchedSecond n t (fun _ => 0) i ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
    _ = ((∑ ω, (uniformData n).mass ω * quenchedSecondMoment n t ω : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro ω _
      rw [sum_neg_quenchedSecond_zero n ht]
      push_cast
      rfl

lemma annealedCharacteristic_zero (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) : annealedCharacteristic n (fun _ => 0) t = 1 := by
  unfold annealedCharacteristic
  simp only [SquareIce.FiniteTorusGreenKubo.mu_apply]
  calc
    (∑ ω, ((uniformData n).mass ω : ℂ) *
        quenchedTiltOrbit n (fun _ => 0) t (oneObservable n) ω) =
        ∑ ω, ((uniformData n).mass ω : ℂ) * 1 := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [quenchedTiltOrbit_zero_one n ht]
    _ = 1 := by
      simp only [mul_one, ← Complex.ofReal_sum, uniformData_total_mass n,
        Complex.ofReal_one]

lemma mu_one (n : ℕ) [NeZero n] :
    SquareIce.FiniteTorusGreenKubo.mu n
      (SquareIce.FiniteTorusGreenKubo.one n) = 1 := by
  simp only [SquareIce.FiniteTorusGreenKubo.mu_apply,
    SquareIce.FiniteTorusGreenKubo.one, SquareIce.FiniteTorusGreenKubo.vec_apply,
    mul_one, ← Complex.ofReal_sum, uniformData_total_mass n, Complex.ofReal_one]

/-- Normalization `expectation_one` for the frozen-mass characteristic. -/
theorem finiteF_zero (n : ℕ) [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda) :
    finiteF n lambda (fun _ => 0) = (lambda : ℂ)⁻¹ := by
  unfold finiteF
  rw [frozenMassLaplace_eq_ringInverse n (fun _ => 0) hlambda,
    tiltGenerator_zero_eq_G, oneObservable_eq_greenKubo_one]
  rw [FiniteGreenKubo.resolvent_apply_one ((lambda : ℂ))
    (SquareIce.FiniteTorusGreenKubo.G n) (SquareIce.FiniteTorusGreenKubo.one n)
    (SquareIce.FiniteTorusGreenKubo.base_resolvent_isUnit n hlambda)
    (Complex.ofReal_ne_zero.mpr hlambda.ne')
    (SquareIce.FiniteTorusGreenKubo.generator_one n)]
  rw [map_smul, mu_one, smul_eq_mul, mul_one]

/-- The real finite-volume moment Laplace transform. -/
def finiteD (n : ℕ) [NeZero n] (lambda : ℝ) : ℝ :=
  ∫ t in Set.Ioi 0, Real.exp (-lambda * t) * annealedSecondMoment n t

/-- **Probabilistic finite-volume Hessian.**  The negative coordinate Laplacian
of `finiteF` is precisely the complex cast of the actual moment transform. -/
theorem neg_laplacian_finiteF (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) :
    ∑ i, (-deriv (deriv fun u : ℝ => finiteF n lambda
      (Function.update 0 i u)) 0) = (finiteD n lambda : ℂ) := by
  have hderiv (i : Fin 2) :
      deriv (deriv fun u : ℝ => finiteF n lambda (Function.update 0 i u)) 0 =
        ∫ t in Set.Ioi 0, (Real.exp (-lambda * t) : ℂ) *
          annealedSecond n (fun _ => 0) t i := by
    have h := deriv_deriv_finiteF_update n hlambda (0 : Fin 2 → ℝ) i 0
    have hu : Function.update (0 : Fin 2 → ℝ) i 0 = 0 := by
      apply Function.update_eq_self
    rw [hu] at h
    exact h
  let g : Fin 2 → ℝ → ℂ := fun i t => (Real.exp (-lambda * t) : ℂ) *
    annealedSecond n (fun _ => 0) t i
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      Integrable (g i) (volume.restrict (Set.Ioi 0)) := by
    intro i _
    exact integrable_damped_annealedSecond n hlambda (fun _ => 0) i
  simp_rw [hderiv]
  change ∑ i, -(∫ t in Set.Ioi 0, g i t) = _
  calc
    (∑ i, -(∫ t in Set.Ioi 0, g i t)) = -(∑ i, ∫ t in Set.Ioi 0, g i t) :=
      Finset.sum_neg_distrib _
    _ = -(∫ t in Set.Ioi 0, ∑ i, g i t) := by
      rw [MeasureTheory.integral_finsetSum Finset.univ hg]
    _ = ∫ t in Set.Ioi 0, -(∑ i, g i t) := (MeasureTheory.integral_neg _).symm
    _ = (finiteD n lambda : ℂ) := by
      have hcast : (finiteD n lambda : ℂ) =
          ∫ t in Set.Ioi 0,
            ((Real.exp (-lambda * t) * annealedSecondMoment n t : ℝ) : ℂ) := by
        unfold finiteD
        exact integral_ofReal.symm
      rw [hcast]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      calc
        -(∑ i, g i t) = (Real.exp (-lambda * t) : ℂ) *
            (∑ i, -annealedSecond n (fun _ => 0) t i) := by
          dsimp [g]
          rw [Finset.mul_sum]
          simp only [mul_neg]
          rw [← Finset.sum_neg_distrib]
        _ = (Real.exp (-lambda * t) : ℂ) * (annealedSecondMoment n t : ℂ) := by
          rw [sum_neg_annealedSecond_zero n ht.le]
        _ = ((Real.exp (-lambda * t) * annealedSecondMoment n t : ℝ) : ℂ) := by
          push_cast
          rfl

end SquareIce.Environment.Torus

namespace SquareIce.Environment.Torus

lemma pathSecondMoment_nonneg (n : ℕ) [NeZero n] (k : ℕ)
    (ω : IceEnvironment n) : 0 ≤ pathSecondMoment n k ω := by
  unfold pathSecondMoment
  apply Finset.sum_nonneg
  intro π _
  exact mul_nonneg (pathWeight_nonneg n _ ω) (sqNorm_nonneg _)

lemma quenchedSecondMoment_nonneg (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (ω : IceEnvironment n) : 0 ≤ quenchedSecondMoment n t ω := by
  unfold quenchedSecondMoment
  apply tsum_nonneg
  intro k
  exact mul_nonneg (rateTwoPoissonWeight_nonneg ht k) (pathSecondMoment_nonneg n k ω)

lemma annealedSecondMoment_nonneg (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ annealedSecondMoment n t := by
  unfold annealedSecondMoment
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (uniformData_mass_nonneg n ω) (quenchedSecondMoment_nonneg n ht ω)

/-- Weighted integrability of the real moment itself, recovered from the
complex second-derivative integrability and the exact zero-tilt identity. -/
lemma integrable_damped_annealedSecondMoment (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (fun t : ℝ => Real.exp (-lambda * t) * annealedSecondMoment n t)
      (Set.Ioi 0) := by
  let g : Fin 2 → ℝ → ℂ := fun i t => (Real.exp (-lambda * t) : ℂ) *
    annealedSecond n (fun _ => 0) t i
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      Integrable (g i) (volume.restrict (Set.Ioi 0)) := by
    intro i _
    exact integrable_damped_annealedSecond n hlambda (fun _ => 0) i
  have hc : Integrable (fun t : ℝ =>
      ((Real.exp (-lambda * t) * annealedSecondMoment n t : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) := by
    have hsum : Integrable (fun t => -∑ i, g i t) (volume.restrict (Set.Ioi 0)) := by
      exact (integrable_finsetSum Finset.univ hg).neg
    apply hsum.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    calc
      -(∑ i, g i t) = (Real.exp (-lambda * t) : ℂ) *
          (∑ i, -annealedSecond n (fun _ => 0) t i) := by
        dsimp [g]
        rw [Finset.mul_sum]
        simp only [mul_neg]
        rw [← Finset.sum_neg_distrib]
      _ = (Real.exp (-lambda * t) : ℂ) * (annealedSecondMoment n t : ℂ) := by
        rw [sum_neg_annealedSecond_zero n ht.le]
      _ = ((Real.exp (-lambda * t) * annealedSecondMoment n t : ℝ) : ℂ) := by
        push_cast
        rfl
  have hr := Complex.reCLM.integrable_comp hc
  change Integrable (fun t : ℝ => Real.exp (-lambda * t) * annealedSecondMoment n t)
    (volume.restrict (Set.Ioi 0))
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hr

/-- **Finite-volume probabilistic Green--Kubo formula.**  This is the exact
finite-torus moment/resolvent formula.  It asserts no infinite-volume limit and
no bound from Nguyen's main theorem. -/
theorem greenKubo_finiteD (n : ℕ) [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda) :
    (lambda : ℂ) ^ 2 * (finiteD n lambda : ℂ) =
      2 + 2 * ∑ i, SquareIce.FiniteTorusGreenKubo.corr n
        (SquareIce.FiniteTorusGreenKubo.phi n i)
        (Ring.inverse
          (algebraMap ℂ (Hilbert n →L[ℂ] Hilbert n) (lambda : ℂ) -
            SquareIce.FiniteTorusGreenKubo.G n)
          (SquareIce.FiniteTorusGreenKubo.phi n i)) := by
  rw [← neg_laplacian_finiteF n hlambda]
  have hfun (i : Fin 2) : (fun u : ℝ =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation
          (SquareIce.FiniteTorusGreenKubo.mu n)
          (SquareIce.FiniteTorusGreenKubo.one n)) (lambda : ℂ)
        (SquareIce.FiniteTorusGreenKubo.G n)
        (SquareIce.FiniteTorusGreenKubo.B n)
        (SquareIce.FiniteTorusGreenKubo.C n) (Function.update 0 i u)) =
      (fun u : ℝ => finiteF n lambda (Function.update 0 i u)) := by
    funext u
    exact multiCharacteristic_eq_finiteF n hlambda (Function.update 0 i u)
  simpa only [hfun] using
    SquareIce.FiniteTorusGreenKubo.greenKubo_finite_torus_real n hlambda

end SquareIce.Environment.Torus
