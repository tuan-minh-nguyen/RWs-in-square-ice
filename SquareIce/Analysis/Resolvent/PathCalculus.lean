/-
Coordinate calculus of the explicit finite-torus square-ice path
characteristic.  The dominants below are deterministic path-length bounds;
no monotonicity or main-theorem estimate is used.
-/
import SquareIce.Analysis.Resolvent.FiniteVolumeBridge
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.Environment.Torus

/-- An integer displacement coordinate. -/
def displacementCoordinate (i : Fin 2) (x : ℤ × ℤ) : ℤ :=
  if i = 0 then x.1 else x.2

@[simp] lemma displacementCoordinate_zero (x : ℤ × ℤ) :
    displacementCoordinate 0 x = x.1 := rfl

@[simp] lemma displacementCoordinate_one (x : ℤ × ℤ) :
    displacementCoordinate 1 x = x.2 := rfl

lemma cast_displacementCoordinate (i : Fin 2) (x : ℤ × ℤ) :
    (displacementCoordinate i x : ℝ) = if i = 0 then x.1 else x.2 := by
  fin_cases i <;> rfl

/-- The coordinate directional derivative of the exact Fourier phase. -/
lemma hasDerivAt_displacementPhase_update (p : Fin 2 → ℝ) (i : Fin 2)
    (x : ℤ × ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => displacementPhase (Function.update p i s) x)
      ((displacementCoordinate i x : ℂ) * Complex.I *
        displacementPhase (Function.update p i t) x) t := by
  fin_cases i
  · have h := ((hasDerivAt_id t).mul_const (x.1 : ℝ)).add_const (p 1 * x.2)
    have he := (h.ofReal_comp.mul_const Complex.I).cexp
    simpa [displacementPhase, displacementCoordinate, fourier, Function.update,
      mul_comm] using he
  · have h := (hasDerivAt_const t (p 0 * x.1)).add
      ((hasDerivAt_id t).mul_const (x.2 : ℝ))
    have he := (h.ofReal_comp.mul_const Complex.I).cexp
    simpa [displacementPhase, displacementCoordinate, fourier, Function.update,
      mul_comm] using he

end SquareIce.Environment.Torus

namespace SquareIce.Environment.Torus

/-- First coordinate derivative of the length-`k` path characteristic. -/
def pathFirst (n : ℕ) [NeZero n] (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (ω : IceEnvironment n) : ℂ :=
  ∑ π : (Fin k → Jump), ((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) *
    ((displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℂ) * Complex.I *
      displacementPhase p (pathDisplacement (List.ofFn π)))

/-- Second coordinate derivative of the length-`k` path characteristic. -/
def pathSecond (n : ℕ) [NeZero n] (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (ω : IceEnvironment n) : ℂ :=
  ∑ π : (Fin k → Jump), ((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) *
    (((displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℂ) * Complex.I) *
      ((displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℂ) * Complex.I) *
      displacementPhase p (pathDisplacement (List.ofFn π)))

lemma hasDerivAt_pathCharacteristic_update (n : ℕ) [NeZero n] (k : ℕ)
    (p : Fin 2 → ℝ) (i : Fin 2) (ω : IceEnvironment n) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => pathCharacteristic n k (Function.update p i s) (oneObservable n) ω)
      (pathFirst n k (Function.update p i t) i ω) t := by
  unfold pathCharacteristic pathFirst
  simp only [oneObservable, mul_one, pathPhase_eq_displacementPhase]
  apply HasDerivAt.fun_sum
  intro π _
  have h := hasDerivAt_displacementPhase_update p i
    (pathDisplacement (List.ofFn π)) t
  simpa only [mul_assoc] using h.const_mul ((pathWeight n (List.ofFn π) ω : ℝ) : ℂ)

lemma hasDerivAt_pathFirst_update (n : ℕ) [NeZero n] (k : ℕ)
    (p : Fin 2 → ℝ) (i : Fin 2) (ω : IceEnvironment n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pathFirst n k (Function.update p i s) i ω)
      (pathSecond n k (Function.update p i t) i ω) t := by
  unfold pathFirst pathSecond
  apply HasDerivAt.fun_sum
  intro π _
  have h := hasDerivAt_displacementPhase_update p i
    (pathDisplacement (List.ofFn π)) t
  have h' := h.const_mul (((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) *
    ((displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℂ) * Complex.I))
  simpa only [mul_assoc] using h'

end SquareIce.Environment.Torus

namespace SquareIce.Environment.Torus

lemma sq_cast_displacementCoordinate_le_sqNorm (i : Fin 2) (x : ℤ × ℤ) :
    (displacementCoordinate i x : ℝ) ^ 2 ≤ sqNorm x := by
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg (x.2 : ℝ))
  · exact le_add_of_nonneg_left (sq_nonneg (x.1 : ℝ))

lemma abs_cast_displacementCoordinate_le_length (i : Fin 2) (js : List Jump) :
    |(displacementCoordinate i (pathDisplacement js) : ℝ)| ≤ (js.length : ℝ) := by
  apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_pathDisplacement_le_length js)

lemma norm_pathFirst_le (n : ℕ) [NeZero n] (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (ω : IceEnvironment n) : ‖pathFirst n k p i ω‖ ≤ (k : ℝ) := by
  calc
    ‖pathFirst n k p i ω‖ ≤ ∑ π : (Fin k → Jump),
        ‖((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) *
          ((displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℂ) * Complex.I *
            displacementPhase p (pathDisplacement (List.ofFn π)))‖ :=
      norm_sum_le _ _
    _ = ∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) ω *
        |(displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℝ)| := by
      apply Finset.sum_congr rfl
      intro π _
      simp [displacementPhase, fourier, Complex.norm_exp,
        Complex.norm_intCast, Real.norm_eq_abs,
        abs_of_nonneg (pathWeight_nonneg n _ ω)]
    _ ≤ ∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) ω * (k : ℝ) := by
      apply Finset.sum_le_sum
      intro π _
      apply mul_le_mul_of_nonneg_left _ (pathWeight_nonneg n _ ω)
      simpa using abs_cast_displacementCoordinate_le_length i (List.ofFn π)
    _ = (k : ℝ) := by rw [← Finset.sum_mul, sum_pathWeight, one_mul]

lemma norm_pathSecond_le (n : ℕ) [NeZero n] (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (ω : IceEnvironment n) : ‖pathSecond n k p i ω‖ ≤ (k : ℝ) ^ 2 := by
  calc
    ‖pathSecond n k p i ω‖ ≤ ∑ π : (Fin k → Jump),
        ‖((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) *
          (((displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℂ) * Complex.I) *
            ((displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℂ) * Complex.I) *
            displacementPhase p (pathDisplacement (List.ofFn π)))‖ :=
      norm_sum_le _ _
    _ = ∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) ω *
        (displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro π _
      simp [displacementPhase, fourier, Complex.norm_exp,
        Complex.norm_intCast, Real.norm_eq_abs,
        abs_of_nonneg (pathWeight_nonneg n _ ω), pow_two]
    _ ≤ ∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) ω * (k : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro π _
      apply mul_le_mul_of_nonneg_left _ (pathWeight_nonneg n _ ω)
      simpa using (sq_cast_displacementCoordinate_le_sqNorm i
        (pathDisplacement (List.ofFn π))).trans
          (sqNorm_pathDisplacement_le_length (List.ofFn π))
    _ = (k : ℝ) ^ 2 := by rw [← Finset.sum_mul, sum_pathWeight, one_mul]

@[simp] lemma displacementPhase_zero_vector (x : ℤ × ℤ) :
    displacementPhase (fun _ => 0) x = 1 := by
  simp [displacementPhase, fourier]

/-- At zero tilt the first derivative is the genuine pathwise signed
coordinate displacement, multiplied by `I`. -/
lemma pathFirst_zero (n : ℕ) [NeZero n] (k : ℕ) (i : Fin 2)
    (ω : IceEnvironment n) :
    pathFirst n k (fun _ => 0) i ω = Complex.I *
      ∑ π : (Fin k → Jump), ((pathWeight n (List.ofFn π) ω *
        (displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℝ) : ℝ) : ℂ) := by
  unfold pathFirst
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [displacementPhase_zero_vector, mul_one]
  push_cast
  ring

/-- The negative second coordinate derivative at zero tilt is exactly the
real square of that pathwise integer coordinate. -/
lemma neg_pathSecond_zero (n : ℕ) [NeZero n] (k : ℕ) (i : Fin 2)
    (ω : IceEnvironment n) :
    -pathSecond n k (fun _ => 0) i ω =
      ∑ π : (Fin k → Jump), ((pathWeight n (List.ofFn π) ω *
        (displacementCoordinate i (pathDisplacement (List.ofFn π)) : ℝ) ^ 2 : ℝ) : ℂ) := by
  unfold pathSecond
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro π _
  simp only [displacementPhase_zero_vector, mul_one]
  push_cast
  ring_nf
  simp

end SquareIce.Environment.Torus

namespace SquareIce.Environment.Torus

lemma norm_pathCharacteristic_one_le (n : ℕ) [NeZero n] (k : ℕ)
    (p : Fin 2 → ℝ) (ω : IceEnvironment n) :
    ‖pathCharacteristic n k p (oneObservable n) ω‖ ≤ 1 := by
  calc
    ‖pathCharacteristic n k p (oneObservable n) ω‖ ≤
        ∑ π : (Fin k → Jump), ‖((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) *
          pathPhase n p (List.ofFn π) ω‖ := by
      unfold pathCharacteristic
      simpa only [oneObservable, mul_one] using norm_sum_le Finset.univ
        (fun π : (Fin k → Jump) => ((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) *
          pathPhase n p (List.ofFn π) ω * (1 : ℂ))
    _ = ∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) ω := by
      apply Finset.sum_congr rfl
      intro π _
      rw [pathPhase_eq_displacementPhase]
      simp [displacementPhase, fourier, Complex.norm_exp, Real.norm_eq_abs,
        abs_of_nonneg (pathWeight_nonneg n _ ω)]
    _ = 1 := sum_pathWeight n k ω

/-- First derivative of the exact quenched Poisson mixture. -/
def quenchedFirst (n : ℕ) [NeZero n] (t : ℝ) (p : Fin 2 → ℝ)
    (i : Fin 2) (ω : IceEnvironment n) : ℂ :=
  ∑' k : ℕ, rateTwoPoissonWeight t k • pathFirst n k p i ω

/-- Second derivative of the exact quenched Poisson mixture. -/
def quenchedSecond (n : ℕ) [NeZero n] (t : ℝ) (p : Fin 2 → ℝ)
    (i : Fin 2) (ω : IceEnvironment n) : ℂ :=
  ∑' k : ℕ, rateTwoPoissonWeight t k • pathSecond n k p i ω

lemma hasDerivAt_quenchedTiltOrbit_update (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (ω : IceEnvironment n) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ => quenchedTiltOrbit n (Function.update p i s) t (oneObservable n) ω)
      (quenchedFirst n t (Function.update p i u) i ω) u := by
  have hderiv (k : ℕ) (s : ℝ) : HasDerivAt
      (fun q : ℝ => rateTwoPoissonWeight t k •
        pathCharacteristic n k (Function.update p i q) (oneObservable n) ω)
      (rateTwoPoissonWeight t k • pathFirst n k (Function.update p i s) i ω) s :=
    by
      simpa only [Complex.real_smul] using
        (hasDerivAt_pathCharacteristic_update n k p i ω s).const_mul
          ((rateTwoPoissonWeight t k : ℝ) : ℂ)
  have hbound (k : ℕ) (s : ℝ) :
      ‖rateTwoPoissonWeight t k • pathFirst n k (Function.update p i s) i ω‖ ≤
        (k : ℝ) * rateTwoPoissonWeight t k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    nlinarith [norm_pathFirst_le n k (Function.update p i s) i ω,
      rateTwoPoissonWeight_nonneg ht k]
  have hsum : Summable (fun k : ℕ => rateTwoPoissonWeight t k •
      pathCharacteristic n k (Function.update p i u) (oneObservable n) ω) := by
    apply Summable.of_norm_bounded (summable_rateTwoPoissonWeight t)
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    simpa using mul_le_of_le_one_right (rateTwoPoissonWeight_nonneg ht k)
      (norm_pathCharacteristic_one_le n k (Function.update p i u) ω)
  have h := hasDerivAt_tsum (u := fun k : ℕ => (k : ℝ) * rateTwoPoissonWeight t k)
    (summable_nat_mul_rateTwoPoissonWeight t) hderiv hbound hsum u
  unfold quenchedFirst
  apply h.congr_of_eventuallyEq
  filter_upwards with s
  exact quenchedTiltOrbit_eq_clockMixture_pathCharacteristic n
    (Function.update p i s) ht (oneObservable n) ω

lemma hasDerivAt_quenchedFirst_update (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (ω : IceEnvironment n) (u : ℝ) :
    HasDerivAt (fun s : ℝ => quenchedFirst n t (Function.update p i s) i ω)
      (quenchedSecond n t (Function.update p i u) i ω) u := by
  have hderiv (k : ℕ) (s : ℝ) : HasDerivAt
      (fun q : ℝ => rateTwoPoissonWeight t k • pathFirst n k (Function.update p i q) i ω)
      (rateTwoPoissonWeight t k • pathSecond n k (Function.update p i s) i ω) s :=
    by
      simpa only [Complex.real_smul] using
        (hasDerivAt_pathFirst_update n k p i ω s).const_mul
          ((rateTwoPoissonWeight t k : ℝ) : ℂ)
  have hbound (k : ℕ) (s : ℝ) :
      ‖rateTwoPoissonWeight t k • pathSecond n k (Function.update p i s) i ω‖ ≤
        (k : ℝ) ^ 2 * rateTwoPoissonWeight t k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    nlinarith [norm_pathSecond_le n k (Function.update p i s) i ω,
      rateTwoPoissonWeight_nonneg ht k]
  have hsum : Summable (fun k : ℕ => rateTwoPoissonWeight t k •
      pathFirst n k (Function.update p i u) i ω) := by
    apply Summable.of_norm_bounded (summable_nat_mul_rateTwoPoissonWeight t)
    intro k
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    nlinarith [norm_pathFirst_le n k (Function.update p i u) i ω,
      rateTwoPoissonWeight_nonneg ht k]
  unfold quenchedSecond
  exact hasDerivAt_tsum (u := fun k : ℕ => (k : ℝ) ^ 2 * rateTwoPoissonWeight t k)
    (summable_nat_sq_mul_rateTwoPoissonWeight t) hderiv hbound hsum u

end SquareIce.Environment.Torus

namespace SquareIce.Environment.Torus

lemma norm_quenchedCharacteristic_le (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (ω : IceEnvironment n) :
    ‖quenchedTiltOrbit n p t (oneObservable n) ω‖ ≤ 1 := by
  rw [quenchedTiltOrbit_eq_clockMixture_pathCharacteristic n p ht]
  have hbound (k : ℕ) :
      ‖rateTwoPoissonWeight t k • pathCharacteristic n k p (oneObservable n) ω‖ ≤
        rateTwoPoissonWeight t k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    exact mul_le_of_le_one_right (rateTwoPoissonWeight_nonneg ht k)
      (norm_pathCharacteristic_one_le n k p ω)
  have hnorm : Summable (fun k : ℕ =>
      ‖rateTwoPoissonWeight t k • pathCharacteristic n k p (oneObservable n) ω‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound
      (summable_rateTwoPoissonWeight t)
  calc
    ‖∑' k : ℕ, rateTwoPoissonWeight t k •
        pathCharacteristic n k p (oneObservable n) ω‖ ≤
        ∑' k : ℕ, ‖rateTwoPoissonWeight t k •
          pathCharacteristic n k p (oneObservable n) ω‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, rateTwoPoissonWeight t k :=
      Summable.tsum_le_tsum hbound hnorm (summable_rateTwoPoissonWeight t)
    _ = 1 := tsum_rateTwoPoissonWeight t

lemma norm_quenchedFirst_le (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (ω : IceEnvironment n) :
    ‖quenchedFirst n t p i ω‖ ≤ 2 * t := by
  have hbound (k : ℕ) :
      ‖rateTwoPoissonWeight t k • pathFirst n k p i ω‖ ≤
        (k : ℝ) * rateTwoPoissonWeight t k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    nlinarith [norm_pathFirst_le n k p i ω, rateTwoPoissonWeight_nonneg ht k]
  have hnorm : Summable (fun k : ℕ => ‖rateTwoPoissonWeight t k • pathFirst n k p i ω‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound
      (summable_nat_mul_rateTwoPoissonWeight t)
  calc
    ‖quenchedFirst n t p i ω‖ ≤
        ∑' k : ℕ, ‖rateTwoPoissonWeight t k • pathFirst n k p i ω‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, (k : ℝ) * rateTwoPoissonWeight t k :=
      Summable.tsum_le_tsum hbound hnorm (summable_nat_mul_rateTwoPoissonWeight t)
    _ = 2 * t := tsum_nat_mul_rateTwoPoissonWeight t

lemma norm_quenchedSecond_le (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (ω : IceEnvironment n) :
    ‖quenchedSecond n t p i ω‖ ≤ (2 * t) ^ 2 + 2 * t := by
  have hbound (k : ℕ) :
      ‖rateTwoPoissonWeight t k • pathSecond n k p i ω‖ ≤
        (k : ℝ) ^ 2 * rateTwoPoissonWeight t k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    nlinarith [norm_pathSecond_le n k p i ω, rateTwoPoissonWeight_nonneg ht k]
  have hnorm : Summable (fun k : ℕ => ‖rateTwoPoissonWeight t k • pathSecond n k p i ω‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound
      (summable_nat_sq_mul_rateTwoPoissonWeight t)
  calc
    ‖quenchedSecond n t p i ω‖ ≤
        ∑' k : ℕ, ‖rateTwoPoissonWeight t k • pathSecond n k p i ω‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * rateTwoPoissonWeight t k :=
      Summable.tsum_le_tsum hbound hnorm (summable_nat_sq_mul_rateTwoPoissonWeight t)
    _ = (2 * t) ^ 2 + 2 * t := tsum_nat_sq_mul_rateTwoPoissonWeight t

/-- Annealed time characteristic: only the initial environment is averaged;
the displacement/path expectation remains the explicit quenched one. -/
def annealedCharacteristic (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (t : ℝ) : ℂ :=
  SquareIce.FiniteTorusGreenKubo.mu n (quenchedTiltOrbit n p t (oneObservable n))

def annealedFirst (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) : ℂ :=
  ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * quenchedFirst n t p i ω

def annealedSecond (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) : ℂ :=
  ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * quenchedSecond n t p i ω

lemma norm_uniform_sum_le (n : ℕ) [NeZero n] (z : IceEnvironment n → ℂ)
    {b : ℝ} (_hb : 0 ≤ b) (hz : ∀ ω, ‖z ω‖ ≤ b) :
    ‖∑ ω, ((uniformData n).mass ω : ℂ) * z ω‖ ≤ b := by
  calc
    ‖∑ ω, ((uniformData n).mass ω : ℂ) * z ω‖ ≤
        ∑ ω, ‖((uniformData n).mass ω : ℂ) * z ω‖ := norm_sum_le _ _
    _ = ∑ ω, (uniformData n).mass ω * ‖z ω‖ := by
      apply Finset.sum_congr rfl
      intro ω _
      simp [Real.norm_eq_abs, abs_of_nonneg (uniformData_mass_nonneg n ω)]
    _ ≤ ∑ ω, (uniformData n).mass ω * b := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hz ω) (uniformData_mass_nonneg n ω)
    _ = b := by rw [← Finset.sum_mul, uniformData_total_mass n, one_mul]

lemma norm_annealedCharacteristic_le (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) : ‖annealedCharacteristic n p t‖ ≤ 1 := by
  apply norm_uniform_sum_le n _ zero_le_one
  exact norm_quenchedCharacteristic_le n ht p

lemma norm_annealedFirst_le (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) :
    ‖annealedFirst n p t i‖ ≤ 2 * t := by
  apply norm_uniform_sum_le n _ (mul_nonneg (by norm_num) ht)
  intro ω
  exact norm_quenchedFirst_le n ht p i ω

lemma norm_annealedSecond_le (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) :
    ‖annealedSecond n p t i‖ ≤ (2 * t) ^ 2 + 2 * t := by
  apply norm_uniform_sum_le n _ (by positivity)
  intro ω
  exact norm_quenchedSecond_le n ht p i ω

lemma continuous_annealedCharacteristic (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) :
    Continuous (annealedCharacteristic n p) := by
  unfold annealedCharacteristic
  simp_rw [quenchedTiltOrbit_eq_operatorSemigroup]
  exact (SquareIce.FiniteTorusGreenKubo.mu n).continuous.comp
    (SquareIce.Analysis.continuous_operatorSemigroup_apply (tiltGenerator n p) (oneObservable n))

lemma hasDerivAt_annealedCharacteristic_update (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => annealedCharacteristic n (Function.update p i s) t)
      (annealedFirst n (Function.update p i u) t i) u := by
  unfold annealedCharacteristic annealedFirst
  simp only [SquareIce.FiniteTorusGreenKubo.mu_apply]
  apply HasDerivAt.fun_sum
  intro ω _
  exact (hasDerivAt_quenchedTiltOrbit_update n ht p i ω u).const_mul _

lemma hasDerivAt_annealedFirst_update (n : ℕ) [NeZero n] {t : ℝ}
    (ht : 0 ≤ t) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => annealedFirst n (Function.update p i s) t i)
      (annealedSecond n (Function.update p i u) t i) u := by
  unfold annealedFirst annealedSecond
  apply HasDerivAt.fun_sum
  intro ω _
  exact (hasDerivAt_quenchedFirst_update n ht p i ω u).const_mul _

/-- A one-dimensional derivative of a family of measurable time functions is
measurable on the positive-time domain: exhibit it as an almost-everywhere
limit of difference quotients. -/
lemma aemeasurable_of_hasDerivAt_update_Ioi {A : (Fin 2 → ℝ) → ℝ → ℂ}
    (D : ℝ → ℂ) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ)
    (hA : ∀ q, AEMeasurable (A q) (volume.restrict (Set.Ioi 0)))
    (hD : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (fun s : ℝ => A (Function.update p i s) t) (D t) u) :
    AEMeasurable D (volume.restrict (Set.Ioi 0)) := by
  let h : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  let Q : ℕ → ℝ → ℂ := fun m t => (h m)⁻¹ •
    (A (Function.update p i (u + h m)) t - A (Function.update p i u) t)
  have hh : Tendsto h atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards with m
    change 0 < h m
    dsimp [h]
    positivity
  apply aemeasurable_of_tendsto_metrizable_ae atTop (g := D) (f := Q)
  · intro m
    exact ((hA _).sub (hA _)).const_smul (h m)⁻¹
  · exact hD.mono fun t ht => ht.tendsto_slope_zero_right.comp hh

lemma aemeasurable_annealedFirst (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (i : Fin 2) :
    AEMeasurable (fun t => annealedFirst n p t i) (volume.restrict (Set.Ioi 0)) := by
  apply aemeasurable_of_hasDerivAt_update_Ioi
    (A := fun q t => annealedCharacteristic n q t) (fun t => annealedFirst n p t i)
    p i (p i)
  · intro q
    exact (continuous_annealedCharacteristic n q).measurable.aemeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Function.update_self, Function.update_eq_self] using
      hasDerivAt_annealedCharacteristic_update n ht.le p i (p i)

lemma aemeasurable_annealedSecond (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) (i : Fin 2) :
    AEMeasurable (fun t => annealedSecond n p t i) (volume.restrict (Set.Ioi 0)) := by
  apply aemeasurable_of_hasDerivAt_update_Ioi
    (A := fun q t => annealedFirst n q t i) (fun t => annealedSecond n p t i)
    p i (p i)
  · intro q
    exact aemeasurable_annealedFirst n q i
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Function.update_self, Function.update_eq_self] using
      hasDerivAt_annealedFirst_update n ht.le p i (p i)

end SquareIce.Environment.Torus
