/-
Second moments of delayed finite-torus skeleton increments, obtained from the
compiled delayed-characteristic law identity by dominated differentiation.
-/
import SquareIce.Probability.IncrementStationarity

noncomputable section
open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.TorusWalk
open Environment Environment.Torus

lemma delayedTiltObservable_zero_left (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (b : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    delayedTiltObservable n ω start 0 b p f = skeletonTiltObservable n ω start b p f := by
  unfold delayedTiltObservable skeletonTiltObservable
  simp only [Nat.zero_add, displacement_zero, sub_zero]

lemma measurable_delayedDisplacement (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) :
    Measurable (fun C : ℕ → Choice =>
      displacement n start C (a + b) - displacement n start C a) :=
  (measurable_snd.comp (measurable_walkState n start (a + b))).sub
    (measurable_snd.comp (measurable_walkState n start a))

lemma isUnitStepPath_delayed (n : ℕ) (start : Vertex n)
    (C : ℕ → Choice) (a : ℕ) :
    IsUnitStepPath (fun b =>
      displacement n start C (a + b) - displacement n start C a) := by
  constructor
  · simp
  · intro b
    dsimp only
    have hab : a + (b + 1) = (a + b) + 1 := by omega
    rw [hab, displacement_succ]
    have hz : displacement n start C (a + b) + integerJump (C (a + b)) -
        displacement n start C a -
        (displacement n start C (a + b) - displacement n start C a) =
        integerJump (C (a + b)) := by abel
    rw [hz, sqNorm_integerJump]

lemma sqNorm_delayed_le (n : ℕ) (start : Vertex n)
    (C : ℕ → Choice) (a b : ℕ) :
    sqNorm (displacement n start C (a + b) - displacement n start C a) ≤
      (b : ℝ) ^ 2 :=
  sqNorm_path_le (isUnitStepPath_delayed n start C a) b

lemma abs_delayedCoordinate_le (i : Fin 2) (n : ℕ) [NeZero n]
    (start : Vertex n) (C : ℕ → Choice) (a b : ℕ) :
    |(displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℝ)| ≤
      (b : ℝ) := by
  apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_delayed_le n start C a b)

/-- First coordinate derivative of the delayed characteristic. -/
noncomputable def delayedSkeletonPhaseFirst (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) : ℂ :=
  ∫ C, (displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) *
    Complex.I * displacementPhase p
      (displacement n start C (a + b) - displacement n start C a)
    ∂skeletonLaw n ω start

/-- Second coordinate derivative of the delayed characteristic. -/
noncomputable def delayedSkeletonPhaseSecond (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) : ℂ :=
  ∫ C, ((displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I) *
    ((displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I) *
    displacementPhase p (displacement n start C (a + b) - displacement n start C a)
    ∂skeletonLaw n ω start

lemma measurable_delayedSkeletonPhaseFirst (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) :
    Measurable (fun C : ℕ → Choice =>
      (displacementCoordinate i
        (displacement n start C (a + b) - displacement n start C a) : ℂ) *
      Complex.I * displacementPhase p
        (displacement n start C (a + b) - displacement n start C a)) :=
  (measurable_of_countable (fun z : ℤ × ℤ =>
    (displacementCoordinate i z : ℂ) * Complex.I * displacementPhase p z)).comp
    (measurable_delayedDisplacement n start a b)

lemma measurable_delayedSkeletonPhaseSecond (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) :
    Measurable (fun C : ℕ → Choice =>
      ((displacementCoordinate i
        (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I) *
      ((displacementCoordinate i
        (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I) *
      displacementPhase p (displacement n start C (a + b) - displacement n start C a)) :=
  (measurable_of_countable (fun z : ℤ × ℤ =>
    ((displacementCoordinate i z : ℂ) * Complex.I) *
      ((displacementCoordinate i z : ℂ) * Complex.I) * displacementPhase p z)).comp
    (measurable_delayedDisplacement n start a b)

lemma integrable_delayedSkeletonPhase (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) :
    Integrable (fun C => displacementPhase p
      (displacement n start C (a + b) - displacement n start C a))
      (skeletonLaw n ω start) := by
  apply Integrable.of_bound ((measurable_of_countable (displacementPhase p)).comp
    (measurable_delayedDisplacement n start a b)).aestronglyMeasurable 1
  filter_upwards with C
  exact (norm_fourier _).le

lemma integrable_delayedSkeletonPhaseFirst (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) :
    Integrable (fun C => (displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) *
    Complex.I * displacementPhase p
      (displacement n start C (a + b) - displacement n start C a))
      (skeletonLaw n ω start) := by
  apply Integrable.of_bound
    (measurable_delayedSkeletonPhaseFirst n start a b p i).aestronglyMeasurable (b : ℝ)
  filter_upwards with C
  rw [norm_mul, norm_mul]
  have hp : ‖displacementPhase p
      (displacement n start C (a + b) - displacement n start C a)‖ = 1 := norm_fourier _
  rw [hp, mul_one, Complex.norm_intCast, norm_I, mul_one]
  exact abs_delayedCoordinate_le i n start C a b

lemma integrable_delayedSkeletonPhaseSecond (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) :
    Integrable (fun C => ((displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I) *
    ((displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I) *
    displacementPhase p (displacement n start C (a + b) - displacement n start C a))
      (skeletonLaw n ω start) := by
  apply Integrable.of_bound
    (measurable_delayedSkeletonPhaseSecond n start a b p i).aestronglyMeasurable ((b : ℝ) ^ 2)
  filter_upwards with C
  rw [norm_mul, norm_mul, norm_mul]
  have hp : ‖displacementPhase p
      (displacement n start C (a + b) - displacement n start C a)‖ = 1 := norm_fourier _
  rw [hp, mul_one, Complex.norm_intCast, norm_I, mul_one]
  have h := abs_delayedCoordinate_le i n start C a b
  simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma hasDerivAt_integral_delayedSkeletonPhase (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ C, displacementPhase (Function.update p i s)
      (displacement n start C (a + b) - displacement n start C a) ∂skeletonLaw n ω start)
      (delayedSkeletonPhaseFirst n ω start a b (Function.update p i u) i) u := by
  let F : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    displacementPhase (Function.update p i s)
      (displacement n start C (a + b) - displacement n start C a)
  let F' : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    (displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I *
    displacementPhase (Function.update p i s)
      (displacement n start C (a + b) - displacement n start C a)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := skeletonLaw n ω start) (F := F) (F' := F')
    (bound := fun _ : ℕ → Choice => (b : ℝ))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  · specialize h (by
      filter_upwards with s
      exact ((measurable_of_countable (displacementPhase (Function.update p i s))).comp
        (measurable_delayedDisplacement n start a b)).aestronglyMeasurable)
    specialize h (integrable_delayedSkeletonPhase n ω start a b (Function.update p i u))
    specialize h (integrable_delayedSkeletonPhaseFirst n ω start a b
      (Function.update p i u) i).1
    specialize h (by
      filter_upwards with C
      intro s _
      dsimp [F']
      rw [norm_mul, norm_mul]
      have hp : ‖displacementPhase (Function.update p i s)
          (displacement n start C (a + b) - displacement n start C a)‖ = 1 := norm_fourier _
      rw [hp, mul_one, Complex.norm_intCast, norm_I, mul_one]
      exact abs_delayedCoordinate_le i n start C a b)
    specialize h (integrable_const (b : ℝ))
    specialize h (by
      filter_upwards with C
      intro s _
      exact hasDerivAt_displacementPhase_update p i
        (displacement n start C (a + b) - displacement n start C a) s)
    exact h.2

lemma hasDerivAt_delayedSkeletonPhaseFirst (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => delayedSkeletonPhaseFirst n ω start a b
      (Function.update p i s) i)
      (delayedSkeletonPhaseSecond n ω start a b (Function.update p i u) i) u := by
  let F : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    (displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I *
    displacementPhase (Function.update p i s)
      (displacement n start C (a + b) - displacement n start C a)
  let F' : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    ((displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I) *
    ((displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I) *
    displacementPhase (Function.update p i s)
      (displacement n start C (a + b) - displacement n start C a)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := skeletonLaw n ω start) (F := F) (F' := F')
    (bound := fun _ : ℕ → Choice => ((b : ℝ) ^ 2))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  · specialize h (by
      filter_upwards with s
      exact (integrable_delayedSkeletonPhaseFirst n ω start a b
        (Function.update p i s) i).1)
    specialize h (integrable_delayedSkeletonPhaseFirst n ω start a b
      (Function.update p i u) i)
    specialize h (integrable_delayedSkeletonPhaseSecond n ω start a b
      (Function.update p i u) i).1
    specialize h (by
      filter_upwards with C
      intro s _
      dsimp [F']
      rw [norm_mul, norm_mul, norm_mul]
      have hp : ‖displacementPhase (Function.update p i s)
          (displacement n start C (a + b) - displacement n start C a)‖ = 1 := norm_fourier _
      rw [hp, mul_one, Complex.norm_intCast, norm_I, mul_one]
      have hle := abs_delayedCoordinate_le i n start C a b
      simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2)
    specialize h (integrable_const ((b : ℝ) ^ 2))
    specialize h (by
      filter_upwards with C
      intro s _
      have hd := hasDerivAt_displacementPhase_update p i
        (displacement n start C (a + b) - displacement n start C a) s
      have hc := hd.const_mul
        ((displacementCoordinate i
          (displacement n start C (a + b) - displacement n start C a) : ℂ) * Complex.I)
      simpa only [F, F', mul_assoc] using hc)
    exact h.2

lemma hasDerivAt_deriv_integral_delayedSkeletonPhase (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (u : ℝ) :
    HasDerivAt (deriv fun s : ℝ => ∫ C, displacementPhase (Function.update p i s)
        (displacement n start C (a + b) - displacement n start C a) ∂skeletonLaw n ω start)
      (delayedSkeletonPhaseSecond n ω start a b (Function.update p i u) i) u := by
  apply (hasDerivAt_delayedSkeletonPhaseFirst n ω start a b p i u).congr_of_eventuallyEq
  filter_upwards with s
  exact (hasDerivAt_integral_delayedSkeletonPhase n ω start a b p i s).deriv

/-- Normalized uniform annealing of the delayed characteristic with final
observable one. -/
noncomputable def annealedDelayedCharacteristic (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) : ℂ :=
  ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
    ∫ C, displacementPhase p
      (displacement n start C (a + b) - displacement n start C a) ∂skeletonLaw n ω start

noncomputable def annealedDelayedPhaseFirst (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) : ℂ :=
  ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
    delayedSkeletonPhaseFirst n ω start a b p i

noncomputable def annealedDelayedPhaseSecond (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) : ℂ :=
  ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
    delayedSkeletonPhaseSecond n ω start a b p i

lemma hasDerivAt_annealedDelayedCharacteristic (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => annealedDelayedCharacteristic n start a b
      (Function.update p i s))
      (annealedDelayedPhaseFirst n start a b (Function.update p i u) i) u := by
  unfold annealedDelayedCharacteristic annealedDelayedPhaseFirst
  apply HasDerivAt.fun_sum
  intro ω _
  exact (hasDerivAt_integral_delayedSkeletonPhase n ω start a b p i u).const_mul
    (((uniformData n).mass ω : ℂ))

lemma hasDerivAt_annealedDelayedPhaseFirst (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => annealedDelayedPhaseFirst n start a b
      (Function.update p i s) i)
      (annealedDelayedPhaseSecond n start a b (Function.update p i u) i) u := by
  unfold annealedDelayedPhaseFirst annealedDelayedPhaseSecond
  apply HasDerivAt.fun_sum
  intro ω _
  exact (hasDerivAt_delayedSkeletonPhaseFirst n ω start a b p i u).const_mul
    (((uniformData n).mass ω : ℂ))

lemma hasDerivAt_deriv_annealedDelayedCharacteristic (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) (u : ℝ) :
    HasDerivAt (deriv fun s : ℝ => annealedDelayedCharacteristic n start a b
      (Function.update p i s))
      (annealedDelayedPhaseSecond n start a b (Function.update p i u) i) u := by
  apply (hasDerivAt_annealedDelayedPhaseFirst n start a b p i u).congr_of_eventuallyEq
  filter_upwards with s
  exact (hasDerivAt_annealedDelayedCharacteristic n start a b p i s).deriv

lemma neg_deriv_deriv_annealedDelayedCharacteristic_zero
    (n : ℕ) [NeZero n] (start : Vertex n) (a b : ℕ) (i : Fin 2) :
    -deriv (deriv fun u : ℝ => annealedDelayedCharacteristic n start a b
      (Function.update 0 i u)) 0 =
    ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
      ∫ C, (((displacementCoordinate i
        (displacement n start C (a + b) - displacement n start C a) : ℝ) ^ 2 : ℝ) : ℂ)
        ∂skeletonLaw n ω start := by
  have hd := hasDerivAt_deriv_annealedDelayedCharacteristic n start a b 0 i 0
  have hu : Function.update (0 : Fin 2 → ℝ) i 0 = 0 := by apply Function.update_eq_self
  have hd' := hd.deriv
  rw [hu] at hd'
  rw [hd']
  unfold annealedDelayedPhaseSecond delayedSkeletonPhaseSecond
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← mul_neg, ← MeasureTheory.integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with C
  push_cast
  ring_nf
  have hp : displacementPhase (0 : Fin 2 → ℝ)
      (displacement n start C (a + b) - displacement n start C a) = 1 := by
    exact displacementPhase_zero_vector _
  rw [hp, mul_one, Complex.I_sq]
  ring

/-- The characteristic law identity, written with final observable one. -/
lemma annealedDelayedCharacteristic_stationarity (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) :
    annealedDelayedCharacteristic n start a b p =
      annealedDelayedCharacteristic n start 0 b p := by
  have h := sum_mass_delayedTiltObservable n start a b p (oneObservable n)
  simpa [annealedDelayedCharacteristic, delayedTiltObservable,
    skeletonTiltObservable, oneObservable, displacement_zero] using h

lemma neg_second_coordinate_derivative_stationarity (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (i : Fin 2) :
    (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
      ∫ C, (((displacementCoordinate i
        (displacement n start C (a + b) - displacement n start C a) : ℝ) ^ 2 : ℝ) : ℂ)
        ∂skeletonLaw n ω start) =
    ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
      ∫ C, (((displacementCoordinate i (displacement n start C b) : ℝ) ^ 2 : ℝ) : ℂ)
        ∂skeletonLaw n ω start := by
  have hfun : (fun u : ℝ => annealedDelayedCharacteristic n start a b
      (Function.update 0 i u)) = fun u : ℝ =>
      annealedDelayedCharacteristic n start 0 b (Function.update 0 i u) := by
    funext u
    exact annealedDelayedCharacteristic_stationarity n start a b _
  have hd := congrArg (fun g : ℝ → ℂ => -deriv (deriv g) 0) hfun
  rw [neg_deriv_deriv_annealedDelayedCharacteristic_zero,
    neg_deriv_deriv_annealedDelayedCharacteristic_zero] at hd
  simpa only [Nat.zero_add, displacement_zero, sub_zero] using hd

lemma integrable_delayedCoordinateSq (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (i : Fin 2) :
    Integrable (fun C => (((displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℝ) ^ 2 : ℝ) : ℂ))
      (skeletonLaw n ω start) := by
  apply Integrable.of_bound ((measurable_of_countable (fun z : ℤ × ℤ =>
    (((displacementCoordinate i z : ℝ) ^ 2 : ℝ) : ℂ))).comp
      (measurable_delayedDisplacement n start a b)).aestronglyMeasurable ((b : ℝ) ^ 2)
  filter_upwards with C
  dsimp only [Function.comp_apply]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_delayed_le n start C a b)

/-- Real second-moment stationarity of every deterministic skeleton block. -/
noncomputable def annealedDelayedSkeletonSecondMoment (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) : ℝ :=
  ∑ ω : IceEnvironment n, (uniformData n).mass ω *
    ∫ C, sqNorm (displacement n start C (a + b) - displacement n start C a)
      ∂skeletonLaw n ω start

lemma cast_annealedDelayedSkeletonSecondMoment (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) :
    ((annealedDelayedSkeletonSecondMoment n start a b : ℝ) : ℂ) =
      ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        ∫ C, ((sqNorm
          (displacement n start C (a + b) - displacement n start C a) : ℝ) : ℂ)
          ∂skeletonLaw n ω start := by
  unfold annealedDelayedSkeletonSecondMoment
  push_cast
  apply Finset.sum_congr rfl
  intro ω _
  congr 1
  exact integral_ofReal.symm

/-- **Stationary annealed second moments for actual skeleton increments. -/
theorem annealedDelayedSkeletonSecondMoment_stationarity (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) :
    annealedDelayedSkeletonSecondMoment n start a b =
      annealedDelayedSkeletonSecondMoment n start 0 b := by
  apply Complex.ofReal_inj.mp
  rw [cast_annealedDelayedSkeletonSecondMoment,
    cast_annealedDelayedSkeletonSecondMoment]
  simp only [Nat.zero_add, displacement_zero, sub_zero]
  let g : Fin 2 → IceEnvironment n → (ℕ → Choice) → ℂ := fun i ω C =>
    (((displacementCoordinate i
      (displacement n start C (a + b) - displacement n start C a) : ℝ) ^ 2 : ℝ) : ℂ)
  let g₀ : Fin 2 → IceEnvironment n → (ℕ → Choice) → ℂ := fun i ω C =>
    (((displacementCoordinate i (displacement n start C b) : ℝ) ^ 2 : ℝ) : ℂ)
  have hg (i : Fin 2) (ω : IceEnvironment n) : Integrable (g i ω) (skeletonLaw n ω start) :=
    integrable_delayedCoordinateSq n ω start a b i
  have hg₀ (i : Fin 2) (ω : IceEnvironment n) : Integrable (g₀ i ω) (skeletonLaw n ω start) := by
    simpa only [g₀, Nat.zero_add, displacement_zero, sub_zero] using
      integrable_delayedCoordinateSq n ω start 0 b i
  calc
    (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        ∫ C, ((sqNorm
          (displacement n start C (a + b) - displacement n start C a) : ℝ) : ℂ)
          ∂skeletonLaw n ω start) =
      ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * ∑ i, ∫ C, g i ω C
        ∂skeletonLaw n ω start := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hg i ω)]
      congr 1
      apply integral_congr_ae
      filter_upwards with C
      dsimp [g]
      simp only [sqNorm, Fin.sum_univ_two, displacementCoordinate_zero,
        displacementCoordinate_one]
      push_cast
      rfl
    _ = ∑ i, ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * ∫ C, g i ω C
        ∂skeletonLaw n ω start := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * ∫ C, g₀ i ω C
        ∂skeletonLaw n ω start := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [g, g₀, Nat.zero_add, displacement_zero, sub_zero] using
        neg_second_coordinate_derivative_stationarity n start a b i
    _ = ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * ∑ i, ∫ C, g₀ i ω C
        ∂skeletonLaw n ω start := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        ∫ C, ((sqNorm (displacement n start C b : ℤ × ℤ) : ℝ) : ℂ)
          ∂skeletonLaw n ω start := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hg₀ i ω)]
      congr 1
      apply integral_congr_ae
      filter_upwards with C
      dsimp [g₀]
      simp only [sqNorm, Fin.sum_univ_two, displacementCoordinate_zero,
        displacementCoordinate_one]
      push_cast
      rfl

end SquareIce.TorusWalk
