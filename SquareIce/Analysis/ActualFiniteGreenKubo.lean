/-
Actual finite-torus Fourier, moment, and Green--Kubo bridge.

This module combines the exact Ionescu--Tulcea finite-cylinder compatibility
proof with the analytic second-moment identification.  It is finite volume
only: no infinite-volume law or displacement asymptotic is used.
-/
import SquareIce.Analysis.LaplaceMoments
import SquareIce.Probability.TorusWalk
import Mathlib.Probability.ProbabilityMassFunction.Integrals


noncomputable section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.TorusWalk

open Environment Environment.Torus

lemma skeletonLaw_map_frestrictLe_zero (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) :
    (skeletonLaw n ω start).map (frestrictLe 0) =
      (choicePMF n ω start).toMeasure.map (MeasurableEquiv.piUnique _).symm := by
  unfold skeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]

lemma skeletonLaw_map_zero (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) :
    (skeletonLaw n ω start).map (fun C => C 0) = (choicePMF n ω start).toMeasure := by
  have heval : (fun C : ℕ → Choice => C 0) =
      (fun h : (i : Iic 0) → Choice => h ⟨0, by simp⟩) ∘ frestrictLe 0 := rfl
  rw [heval, ← Measure.map_map (by fun_prop) (by fun_prop),
    skeletonLaw_map_frestrictLe_zero, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := (choicePMF n ω start).toMeasure) using 1
  congr 1

end SquareIce.TorusWalk

namespace SquareIce.TorusWalk

open Environment Environment.Torus

/-- Exact characteristic observable on the constructed lifted skeleton state. -/
noncomputable def skeletonTiltObservable (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) : ℂ :=
  ∫ C, displacementPhase p (displacement n start C k) *
    f ((walkState n start C k).1 +ᵥ ω) ∂skeletonLaw n ω start

lemma measurable_skeletonTilt_integrand (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    Measurable (fun C => displacementPhase p (displacement n start C k) *
      f ((walkState n start C k).1 +ᵥ ω)) := by
  exact (measurable_of_countable (fun u : Lift n => displacementPhase p u.2 *
    f (u.1 +ᵥ ω))).comp (measurable_walkState n start k)

lemma integrable_skeletonTilt_integrand (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    Integrable (fun C => displacementPhase p (displacement n start C k) *
      f ((walkState n start C k).1 +ᵥ ω)) (skeletonLaw n ω start) := by
  apply Integrable.of_bound (measurable_skeletonTilt_integrand n ω start k p f).aestronglyMeasurable
    (∑ η : IceEnvironment n, ‖f η‖)
  filter_upwards with C
  rw [norm_mul]
  have hp : ‖displacementPhase p (displacement n start C k)‖ = 1 := by
    exact norm_fourier _
  rw [hp, one_mul]
  exact Finset.single_le_sum (fun η _ => norm_nonneg (f η)) (Finset.mem_univ _)

@[simp] lemma jumpDisplacement_eq_integerJump (c : Choice) :
    jumpDisplacement c = integerJump c := rfl

@[simp] lemma jumpStep_eq_torusJump (n : ℕ) (c : Choice) :
    jumpStep n c = torusJump n c := rfl

lemma jumpRate_eq_currentRate (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (c : Choice) :
    jumpRate n (start +ᵥ ω) c = currentRate n ω start c := by
  rcases c with ⟨i, b⟩
  cases b <;> rfl

lemma skeletonTiltObservable_zero (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (p : Fin 2 → ℝ) (f : Hilbert n) :
    skeletonTiltObservable n ω start 0 p f = f (start +ᵥ ω) := by
  simp [skeletonTiltObservable, displacement_zero, displacementPhase, Torus.fourier]

lemma skeletonTiltObservable_one (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (p : Fin 2 → ℝ) (f : Hilbert n) :
    skeletonTiltObservable n ω start 1 p f = tiltKernel n p f (start +ᵥ ω) := by
  let H : Choice → ℂ := fun c => displacementPhase p (integerJump c) *
    f ((start + torusJump n c) +ᵥ ω)
  have hone : skeletonTiltObservable n ω start 1 p f =
      ∫ c, H c ∂(choicePMF n ω start).toMeasure := by
    unfold skeletonTiltObservable
    have heq : (fun C : ℕ → Choice => displacementPhase p (displacement n start C 1) *
        f ((walkState n start C 1).1 +ᵥ ω)) = fun C => H (C 0) := by
      funext C
      simp only [H, displacement_succ, displacement_zero, zero_add,
        walkState_succ, walkState_zero, advance]
    rw [heq, ← skeletonLaw_map_zero]
    rw [integral_map (measurable_pi_apply 0).aemeasurable]
    exact measurable_of_finite H |>.aestronglyMeasurable
  rw [hone, PMF.integral_eq_sum, tiltKernel_apply, tiltKernelApply]
  apply Finset.sum_congr rfl
  intro c _
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg (currentRate_nonneg n ω start c) (by norm_num))]
  change ((currentRate n ω start c / 2 : ℝ) : ℂ) * H c = _
  rw [← jumpRate_eq_currentRate n ω start c]
  simp only [H, jumpStep_eq_torusJump]
  rw [add_comm start (torusJump n c), add_vadd]
  rw [← jumpDisplacement_eq_integerJump c, ← jumpPhase_eq_displacementPhase]
  simp only [mul_assoc]

end SquareIce.TorusWalk

namespace SquareIce.TorusWalk

open Environment Environment.Torus

/-- Observable after one further choice following an `Iic a` prefix. -/
noncomputable def nextTiltSummand (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {a : ℕ}
    (h : (i : Iic a) → Choice) (p : Fin 2 → ℝ) (f : Hilbert n) (c : Choice) : ℂ :=
  displacementPhase p ((prefixState n start h).2 + integerJump c) *
    f (((prefixState n start h).1 + torusJump n c) +ᵥ ω)

lemma walkState_prefixChoices_of_le (n : ℕ) [NeZero n]
    (start : Vertex n) (C : ℕ → Choice) {a m : ℕ} (hm : m ≤ a + 1) :
    walkState n start C m = walkState n start (prefixChoices (frestrictLe a C)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [walkState_succ, walkState_succ, ih (by omega)]
      have hma : m ≤ a := by omega
      have hchoice : prefixChoices (frestrictLe a C) m = C m := by
        simp [prefixChoices, frestrictLe_apply, hma]
      rw [hchoice]

lemma walkState_eq_prefixState (n : ℕ) [NeZero n]
    (start : Vertex n) (C : ℕ → Choice) (a : ℕ) :
    walkState n start C (a + 1) = prefixState n start (frestrictLe a C) := by
  exact walkState_prefixChoices_of_le n start C le_rfl

lemma nextTiltSummand_integral (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {a : ℕ}
    (h : (i : Iic a) → Choice) (p : Fin 2 → ℝ) (f : Hilbert n) :
    ∫ c, nextTiltSummand n ω start h p f c ∂nextChoiceKernel n ω start a h =
      displacementPhase p (prefixState n start h).2 *
        tiltKernel n p f ((prefixState n start h).1 +ᵥ ω) := by
  change ∫ c, nextTiltSummand n ω start h p f c ∂
    (choicePMF n ω (prefixState n start h).1).toMeasure = _
  rw [PMF.integral_eq_sum, tiltKernel_apply, tiltKernelApply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg
    (currentRate_nonneg n ω (prefixState n start h).1 c) (by norm_num))]
  let x := prefixState n start h
  change ((currentRate n ω x.1 c / 2 : ℝ) : ℂ) * nextTiltSummand n ω start h p f c = _
  rw [← jumpRate_eq_currentRate n ω x.1 c]
  unfold nextTiltSummand
  rw [displacementPhase_add]
  rw [← jumpDisplacement_eq_integerJump c, ← jumpPhase_eq_displacementPhase]
  dsimp [x]
  rw [add_comm (prefixState n start h).1 (torusJump n c), add_vadd]
  ring

end SquareIce.TorusWalk

namespace SquareIce.TorusWalk

open Environment Environment.Torus

lemma integrable_nextTiltSummand_ofFinite (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {a : ℕ} (p : Fin 2 → ℝ)
    (f : Hilbert n) (ν : Measure (((i : Iic a) → Choice) × Choice))
    [IsFiniteMeasure ν] :
    Integrable (fun z : ((i : Iic a) → Choice) × Choice =>
      nextTiltSummand n ω start z.1 p f z.2) ν := by
  apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable
    (∑ η : IceEnvironment n, ‖f η‖)
  filter_upwards with z
  unfold nextTiltSummand
  rw [norm_mul]
  have hp : ‖displacementPhase p ((prefixState n start z.1).2 + integerJump z.2)‖ = 1 := by
    exact norm_fourier _
  rw [hp, one_mul]
  exact Finset.single_le_sum (fun η _ => norm_nonneg (f η)) (Finset.mem_univ _)

lemma skeletonTiltObservable_succ_succ (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    skeletonTiltObservable n ω start (a + 2) p f =
      skeletonTiltObservable n ω start (a + 1) p (tiltKernel n p f) := by
  let μ := skeletonLaw n ω start
  let κ := nextChoiceKernel n ω start
  let H : ((i : Iic a) → Choice) × Choice → ℂ := fun z =>
    nextTiltSummand n ω start z.1 p f z.2
  let pair : (ℕ → Choice) → ((i : Iic a) → Choice) × Choice := fun C =>
    (frestrictLe a C, C (a + 1))
  have hpair (C : ℕ → Choice) : H (pair C) =
      displacementPhase p (displacement n start C (a + 2)) *
        f ((walkState n start C (a + 2)).1 +ᵥ ω) := by
    dsimp [H, pair, nextTiltSummand]
    rw [← walkState_eq_prefixState n start C a]
    rfl
  letI : IsProbabilityMeasure (μ.map pair) :=
    Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable pair μ)
  calc
    skeletonTiltObservable n ω start (a + 2) p f = ∫ C, H (pair C) ∂μ := by
      unfold skeletonTiltObservable
      apply integral_congr_ae
      filter_upwards with C
      exact (hpair C).symm
    _ = ∫ z, H z ∂μ.map pair := by
      symm
      apply integral_map (by fun_prop : AEMeasurable pair μ)
      exact (integrable_nextTiltSummand_ofFinite n ω start p f (μ.map pair)).1
    _ = ∫ z, H z ∂(μ.map (frestrictLe a) ⊗ₘ κ a) := by
      dsimp [μ, κ, pair, skeletonLaw]
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    _ = ∫ h, ∫ c, nextTiltSummand n ω start h p f c ∂κ a h ∂μ.map (frestrictLe a) := by
      apply MeasureTheory.Measure.integral_compProd
      letI : IsProbabilityMeasure (μ.map (frestrictLe a)) :=
        Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable (frestrictLe a) μ)
      exact integrable_nextTiltSummand_ofFinite n ω start p f (μ.map (frestrictLe a) ⊗ₘ κ a)
    _ = ∫ h, displacementPhase p (prefixState n start h).2 *
        tiltKernel n p f ((prefixState n start h).1 +ᵥ ω) ∂μ.map (frestrictLe a) := by
      apply integral_congr_ae
      filter_upwards with h
      exact nextTiltSummand_integral n ω start h p f
    _ = ∫ C, displacementPhase p (displacement n start C (a + 1)) *
        tiltKernel n p f ((walkState n start C (a + 1)).1 +ᵥ ω) ∂μ := by
      rw [integral_map (by fun_prop : AEMeasurable (frestrictLe a) μ)]
      · apply integral_congr_ae
        filter_upwards with C
        rw [← walkState_eq_prefixState n start C a]
        rfl
      · exact (measurable_of_finite _).aestronglyMeasurable
    _ = skeletonTiltObservable n ω start (a + 1) p (tiltKernel n p f) := rfl

/-- The skeleton characteristic is the actual power of the finite tilt kernel. -/
theorem skeletonTiltObservable_eq_tiltKernel_pow (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    skeletonTiltObservable n ω start k p f = (tiltKernel n p ^ k) f (start +ᵥ ω) := by
  induction k generalizing f with
  | zero => exact skeletonTiltObservable_zero n ω start p f
  | succ k ih =>
    cases k with
    | zero => exact skeletonTiltObservable_one n ω start p f
    | succ a =>
      calc
        skeletonTiltObservable n ω start (a + 2) p f =
            skeletonTiltObservable n ω start (a + 1) p (tiltKernel n p f) :=
          skeletonTiltObservable_succ_succ n ω start a p f
        _ = (tiltKernel n p ^ (a + 1)) (tiltKernel n p f) (start +ᵥ ω) :=
          ih (tiltKernel n p f)
        _ = (tiltKernel n p ^ (a + 2)) f (start +ᵥ ω) := by
          rw [show tiltKernel n p ^ (a + 2) = (tiltKernel n p ^ (a + 1)) * tiltKernel n p
            from pow_succ _ _, mul_apply_eq_comp]

/-- Exact finite-cylinder compatibility: the Ionescu--Tulcea skeleton gives
precisely the explicit finite-path characteristic at the origin. -/
theorem skeletonTiltObservable_zero_start_eq_pathCharacteristic
    (n : ℕ) [NeZero n] (ω : IceEnvironment n) (k : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    skeletonTiltObservable n ω 0 k p f = pathCharacteristic n k p f ω := by
  rw [skeletonTiltObservable_eq_tiltKernel_pow, zero_vadd,
    pathCharacteristic_eq_tiltKernel_pow]

end SquareIce.TorusWalk

namespace SquareIce.TorusWalk

open Environment Environment.Torus

lemma integrable_displacementPhase_timeLaw (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (t : ℝ) (ht : 0 ≤ t)
    (p : Fin 2 → ℝ) : Integrable (displacementPhase p) (timeDisplacementLaw n ω start t ht) := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  filter_upwards with z
  exact (norm_fourier _).le

lemma skeleton_displacementPhase_eq_pathCharacteristic (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (k : ℕ) (p : Fin 2 → ℝ) :
    (∫ C, displacementPhase p (displacement n 0 C k) ∂skeletonLaw n ω 0) =
      pathCharacteristic n k p (oneObservable n) ω := by
  have h := skeletonTiltObservable_zero_start_eq_pathCharacteristic n ω k p (oneObservable n)
  simpa only [skeletonTiltObservable, oneObservable, mul_one] using h

/-- The actual Poisson-subordinated lifted displacement law has exactly the
quenched characteristic orbit used in the Laplace calculation. -/
theorem integral_displacementPhase_timeDisplacementLaw_eq_quenchedTiltOrbit
    (n : ℕ) [NeZero n] (ω : IceEnvironment n) {t : ℝ} (ht : 0 ≤ t)
    (p : Fin 2 → ℝ) :
    (∫ z, displacementPhase p z ∂timeDisplacementLaw n ω 0 t ht) =
      quenchedTiltOrbit n p t (oneObservable n) ω := by
  rw [integral_timeDisplacementLaw n ω 0 t ht (displacementPhase p)
    (integrable_displacementPhase_timeLaw n ω 0 t ht p)]
  simp_rw [skeleton_displacementPhase_eq_pathCharacteristic]
  exact (quenchedTiltOrbit_eq_clockMixture_pathCharacteristic n p ht
    (oneObservable n) ω).symm

lemma annealedCharacteristic_eq_annealed_timeDisplacementLaw (n : ℕ) [NeZero n]
    {t : ℝ} (ht : 0 ≤ t) (p : Fin 2 → ℝ) :
    annealedCharacteristic n p t =
      ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        ∫ z, displacementPhase p z ∂timeDisplacementLaw n ω 0 t ht := by
  unfold annealedCharacteristic
  simp only [SquareIce.FiniteTorusGreenKubo.mu_apply]
  apply Finset.sum_congr rfl
  intro ω _
  rw [integral_displacementPhase_timeDisplacementLaw_eq_quenchedTiltOrbit n ω ht p]

/-- Total extension of the actual displacement law, equal to it on all
nonnegative times and used only inside time-integral statements. -/
noncomputable def actualDisplacementLaw (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (t : ℝ) : Measure (ℤ × ℤ) :=
  timeDisplacementLaw n ω start (max t 0) (le_max_right _ _)

/-- The finite-volume `F_lambda`, with the expectation visibly taken under
the actual `timeDisplacementLaw` and then annealed over the initial torus law. -/
theorem finiteF_eq_integral_actualDisplacementLaw (n : ℕ) [NeZero n]
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Fin 2 → ℝ) :
    finiteF n lambda p = ∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
      (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        ∫ z, displacementPhase p z ∂actualDisplacementLaw n ω 0 t) := by
  rw [finiteF_eq_integral_quenchedOrbit n hlambda p]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  change Real.exp (-lambda * t) • annealedCharacteristic n p t = _
  rw [annealedCharacteristic_eq_annealed_timeDisplacementLaw n ht0.le p]
  simp only [actualDisplacementLaw, max_eq_left ht0.le]

end SquareIce.TorusWalk


noncomputable section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.TorusWalk

open Environment Environment.Torus

@[simp] lemma norm_I : ‖Complex.I‖ = 1 := Complex.norm_I

noncomputable def skeletonPhaseFirst (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) : ℂ :=
  ∫ C, (displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I *
    displacementPhase p (displacement n start C k) ∂skeletonLaw n ω start

noncomputable def skeletonPhaseSecond (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) : ℂ :=
  ∫ C, ((displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I) *
    ((displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I) *
    displacementPhase p (displacement n start C k) ∂skeletonLaw n ω start

lemma measurable_skeletonPhaseFirst_integrand (n : ℕ) [NeZero n]
    (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) :
    Measurable (fun C => (displacementCoordinate i (displacement n start C k) : ℂ) *
      Complex.I * displacementPhase p (displacement n start C k)) := by
  exact (measurable_of_countable (fun u : Lift n =>
    (displacementCoordinate i u.2 : ℂ) * Complex.I * displacementPhase p u.2)).comp
      (measurable_walkState n start k)

lemma measurable_skeletonPhaseSecond_integrand (n : ℕ) [NeZero n]
    (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ) (i : Fin 2) :
    Measurable (fun C => ((displacementCoordinate i (displacement n start C k) : ℂ) *
      Complex.I) * ((displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I) *
      displacementPhase p (displacement n start C k)) := by
  exact (measurable_of_countable (fun u : Lift n =>
    ((displacementCoordinate i u.2 : ℂ) * Complex.I) *
      ((displacementCoordinate i u.2 : ℂ) * Complex.I) * displacementPhase p u.2)).comp
        (measurable_walkState n start k)

lemma abs_displacementCoordinate_le (i : Fin 2) (n : ℕ) [NeZero n]
    (start : Vertex n) (C : ℕ → Choice) (k : ℕ) :
    |(displacementCoordinate i (displacement n start C k) : ℝ)| ≤ (k : ℝ) := by
  apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_path_le (isUnitStepPath_displacement n start C) k)

lemma integrable_skeletonPhaseFirst (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) : Integrable (fun C =>
      (displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I *
        displacementPhase p (displacement n start C k)) (skeletonLaw n ω start) := by
  apply Integrable.of_bound (measurable_skeletonPhaseFirst_integrand n start k p i).aestronglyMeasurable
    (k : ℝ)
  filter_upwards with C
  rw [norm_mul, norm_mul]
  have hp : ‖displacementPhase p (displacement n start C k)‖ = 1 := norm_fourier _
  rw [hp, mul_one, Complex.norm_intCast, norm_I, mul_one]
  exact abs_displacementCoordinate_le i n start C k

lemma integrable_skeletonPhaseSecond (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) : Integrable (fun C =>
      ((displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I) *
        ((displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I) *
        displacementPhase p (displacement n start C k)) (skeletonLaw n ω start) := by
  apply Integrable.of_bound (measurable_skeletonPhaseSecond_integrand n start k p i).aestronglyMeasurable
    ((k : ℝ) ^ 2)
  filter_upwards with C
  rw [norm_mul, norm_mul, norm_mul]
  have hp : ‖displacementPhase p (displacement n start C k)‖ = 1 := norm_fourier _
  rw [hp, mul_one, Complex.norm_intCast, norm_I, mul_one]
  have h := abs_displacementCoordinate_le i n start C k
  simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma integrable_skeletonPhase (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ) :
    Integrable (fun C => displacementPhase p (displacement n start C k))
      (skeletonLaw n ω start) := by
  apply Integrable.of_bound ((measurable_of_countable (fun u : Lift n =>
    displacementPhase p u.2)).comp (measurable_walkState n start k)).aestronglyMeasurable 1
  filter_upwards with C
  exact (norm_fourier _).le

lemma hasDerivAt_integral_skeletonPhase (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ C, displacementPhase (Function.update p i s)
      (displacement n start C k) ∂skeletonLaw n ω start)
      (skeletonPhaseFirst n ω start k (Function.update p i u) i) u := by
  let F : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    displacementPhase (Function.update p i s) (displacement n start C k)
  let F' : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    (displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I *
      displacementPhase (Function.update p i s) (displacement n start C k)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := skeletonLaw n ω start) (F := F) (F' := F')
    (bound := fun _ : ℕ → Choice => (k : ℝ))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  · specialize h (by
      filter_upwards with s
      exact (measurable_of_countable (fun u : Lift n =>
        displacementPhase (Function.update p i s) u.2)).comp
          (measurable_walkState n start k) |>.aestronglyMeasurable)
    specialize h (integrable_skeletonPhase n ω start k (Function.update p i u))
    specialize h (integrable_skeletonPhaseFirst n ω start k (Function.update p i u) i).1
    specialize h (by
      filter_upwards with C
      intro s _
      dsimp [F']
      rw [norm_mul, norm_mul]
      have hp : ‖displacementPhase (Function.update p i s) (displacement n start C k)‖ = 1 :=
        norm_fourier _
      rw [hp, mul_one, Complex.norm_intCast, norm_I, mul_one]
      exact abs_displacementCoordinate_le i n start C k)
    specialize h (integrable_const (k : ℝ))
    specialize h (by
      filter_upwards with C
      intro s _
      exact hasDerivAt_displacementPhase_update p i (displacement n start C k) s)
    exact h.2

lemma hasDerivAt_skeletonPhaseFirst (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (u : ℝ) :
    HasDerivAt (fun s : ℝ => skeletonPhaseFirst n ω start k (Function.update p i s) i)
      (skeletonPhaseSecond n ω start k (Function.update p i u) i) u := by
  let F : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    (displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I *
      displacementPhase (Function.update p i s) (displacement n start C k)
  let F' : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    ((displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I) *
      ((displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I) *
      displacementPhase (Function.update p i s) (displacement n start C k)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := skeletonLaw n ω start) (F := F) (F' := F')
    (bound := fun _ : ℕ → Choice => (k : ℝ) ^ 2)
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  · specialize h (by
      filter_upwards with s
      exact (integrable_skeletonPhaseFirst n ω start k (Function.update p i s) i).1)
    specialize h (integrable_skeletonPhaseFirst n ω start k (Function.update p i u) i)
    specialize h (integrable_skeletonPhaseSecond n ω start k (Function.update p i u) i).1
    specialize h (by
      filter_upwards with C
      intro s _
      dsimp [F']
      rw [norm_mul, norm_mul, norm_mul]
      have hp : ‖displacementPhase (Function.update p i s) (displacement n start C k)‖ = 1 :=
        norm_fourier _
      rw [hp, mul_one, Complex.norm_intCast, norm_I, mul_one]
      have hle := abs_displacementCoordinate_le i n start C k
      simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2)
    specialize h (integrable_const ((k : ℝ) ^ 2))
    specialize h (by
      filter_upwards with C
      intro s _
      have hd := hasDerivAt_displacementPhase_update p i (displacement n start C k) s
      have hc := hd.const_mul
        ((displacementCoordinate i (displacement n start C k) : ℂ) * Complex.I)
      simpa only [F, F', mul_assoc] using hc)
    exact h.2

lemma hasDerivAt_deriv_integral_skeletonPhase (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (p : Fin 2 → ℝ)
    (i : Fin 2) (u : ℝ) :
    HasDerivAt (deriv fun s : ℝ => ∫ C, displacementPhase (Function.update p i s)
        (displacement n start C k) ∂skeletonLaw n ω start)
      (skeletonPhaseSecond n ω start k (Function.update p i u) i) u := by
  apply (hasDerivAt_skeletonPhaseFirst n ω start k p i u).congr_of_eventuallyEq
  filter_upwards with s
  exact (hasDerivAt_integral_skeletonPhase n ω start k p i s).deriv

lemma neg_deriv_deriv_integral_skeletonPhase_zero (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (i : Fin 2) :
    -deriv (deriv fun u : ℝ => ∫ C, displacementPhase (Function.update 0 i u)
        (displacement n start C k) ∂skeletonLaw n ω start) 0 =
      ∫ C, (((displacementCoordinate i (displacement n start C k) : ℝ) ^ 2 : ℝ) : ℂ)
        ∂skeletonLaw n ω start := by
  have hd := hasDerivAt_deriv_integral_skeletonPhase n ω start k (0 : Fin 2 → ℝ) i 0
  have hu : Function.update (0 : Fin 2 → ℝ) i 0 = 0 := by apply Function.update_eq_self
  have hd' := hd.deriv
  rw [hu] at hd'
  rw [hd']
  unfold skeletonPhaseSecond
  rw [← MeasureTheory.integral_neg]
  apply integral_congr_ae
  filter_upwards with C
  push_cast
  ring_nf
  have hp : displacementPhase (0 : Fin 2 → ℝ) (displacement n start C k) = 1 := by
    exact displacementPhase_zero_vector _
  rw [hp, mul_one, Complex.I_sq]
  ring

lemma deriv_deriv_integral_skeletonPhase_eq_pathSecond (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (k : ℕ) (i : Fin 2) :
    deriv (deriv fun u : ℝ => ∫ C, displacementPhase (Function.update 0 i u)
        (displacement n 0 C k) ∂skeletonLaw n ω 0) 0 = pathSecond n k (fun _ => 0) i ω := by
  have hfun : (fun u : ℝ => ∫ C, displacementPhase (Function.update 0 i u)
      (displacement n 0 C k) ∂skeletonLaw n ω 0) =
      (fun u => pathCharacteristic n k (Function.update 0 i u) (oneObservable n) ω) := by
    funext u
    exact skeleton_displacementPhase_eq_pathCharacteristic n ω k (Function.update 0 i u)
  rw [hfun]
  have hd := hasDerivAt_pathFirst_update n k (0 : Fin 2 → ℝ) i ω 0
  have hd2 : HasDerivAt
      (deriv fun u => pathCharacteristic n k (Function.update 0 i u) (oneObservable n) ω)
      (pathSecond n k (Function.update 0 i 0) i ω) 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards with u
    exact (hasDerivAt_pathCharacteristic_update n k (0 : Fin 2 → ℝ) i ω u).deriv
  have hu : Function.update (0 : Fin 2 → ℝ) i 0 = 0 := by apply Function.update_eq_self
  have he := hd2.deriv
  rw [hu] at he
  exact he

end SquareIce.TorusWalk

namespace SquareIce.TorusWalk

open Environment Environment.Torus

lemma integrable_skeletonCoordinateSq (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (k : ℕ) (i : Fin 2) :
    Integrable (fun C => (((displacementCoordinate i (displacement n start C k) : ℝ) ^ 2 : ℝ) : ℂ))
      (skeletonLaw n ω start) := by
  apply Integrable.of_bound ((measurable_of_countable (fun u : Lift n =>
    (((displacementCoordinate i u.2 : ℝ) ^ 2 : ℝ) : ℂ))).comp
      (measurable_walkState n start k)).aestronglyMeasurable ((k : ℝ) ^ 2)
  filter_upwards with C
  change ‖(((displacementCoordinate i (displacement n start C k) : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_path_le (isUnitStepPath_displacement n start C) k)

/-- The expectation of the real squared displacement under the actual
Ionescu--Tulcea skeleton is exactly the explicit finite-path second moment. -/
theorem integral_sqNorm_skeletonLaw_eq_pathSecondMoment (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (k : ℕ) :
    (∫ C, sqNorm (displacement n 0 C k) ∂skeletonLaw n ω 0) =
      pathSecondMoment n k ω := by
  apply Complex.ofReal_inj.mp
  let g : Fin 2 → (ℕ → Choice) → ℂ := fun i C =>
    (((displacementCoordinate i (displacement n 0 C k) : ℝ) ^ 2 : ℝ) : ℂ)
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Integrable (g i) (skeletonLaw n ω 0) := by
    intro i _
    exact integrable_skeletonCoordinateSq n ω 0 k i
  calc
    (((∫ C, sqNorm (displacement n 0 C k) ∂skeletonLaw n ω 0 : ℝ) : ℂ)) =
        ∫ C, ((sqNorm (displacement n 0 C k) : ℝ) : ℂ) ∂skeletonLaw n ω 0 :=
      integral_ofReal.symm
    _ = ∫ C, ∑ i, g i C ∂skeletonLaw n ω 0 := by
      apply integral_congr_ae
      filter_upwards with C
      dsimp [g]
      simp only [sqNorm, Fin.sum_univ_two, displacementCoordinate_zero,
        displacementCoordinate_one]
      push_cast
      rfl
    _ = ∑ i, ∫ C, g i C ∂skeletonLaw n ω 0 :=
      MeasureTheory.integral_finsetSum Finset.univ hg
    _ = ∑ i, (-deriv (deriv fun u : ℝ => ∫ C, displacementPhase (Function.update 0 i u)
        (displacement n 0 C k) ∂skeletonLaw n ω 0) 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (neg_deriv_deriv_integral_skeletonPhase_zero n ω 0 k i).symm
    _ = ∑ i, -pathSecond n k (fun _ => 0) i ω := by
      apply Finset.sum_congr rfl
      intro i _
      rw [deriv_deriv_integral_skeletonPhase_eq_pathSecond]
    _ = (pathSecondMoment n k ω : ℂ) := sum_neg_pathSecond_zero n k ω

end SquareIce.TorusWalk

namespace SquareIce.TorusWalk

open Environment Environment.Torus

/-- The continuous-time second moment under the actual displacement law is the
same quenched Poisson moment used in the Hessian calculation. -/
theorem integral_sqNorm_timeDisplacementLaw_eq_quenchedSecondMoment
    (n : ℕ) [NeZero n] (ω : IceEnvironment n) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, sqNorm z ∂timeDisplacementLaw n ω 0 t ht) =
      SquareIce.Environment.Torus.quenchedSecondMoment n t ω := by
  rw [integral_sqNorm_timeDisplacementLaw n ω 0 t ht]
  simp_rw [integral_sqNorm_skeletonLaw_eq_pathSecondMoment]
  rfl

/-- Actual raw time-law annealed second moment, kept as a real expectation of
`sqNorm` on `ℤ × ℤ`. -/
noncomputable def actualTimeSecondMoment (n : ℕ) [NeZero n] (t : ℝ) : ℝ :=
  ∑ ω : IceEnvironment n, (uniformData n).mass ω *
    ∫ z, sqNorm z ∂actualDisplacementLaw n ω 0 t

lemma actualTimeSecondMoment_eq_annealedSecondMoment (n : ℕ) [NeZero n]
    {t : ℝ} (ht : 0 ≤ t) :
    actualTimeSecondMoment n t = SquareIce.Environment.Torus.annealedSecondMoment n t := by
  unfold actualTimeSecondMoment actualDisplacementLaw
  simp only [max_eq_left ht]
  unfold SquareIce.Environment.Torus.annealedSecondMoment
  apply Finset.sum_congr rfl
  intro ω _
  rw [integral_sqNorm_timeDisplacementLaw_eq_quenchedSecondMoment n ω ht]

/-- Moment Laplace transform using nothing but the raw constructed time law. -/
noncomputable def actualD (n : ℕ) [NeZero n] (lambda : ℝ) : ℝ :=
  ∫ t in Set.Ioi 0, Real.exp (-lambda * t) * actualTimeSecondMoment n t

lemma actualD_eq_finiteD (n : ℕ) [NeZero n] (lambda : ℝ) :
    actualD n lambda = finiteD n lambda := by
  unfold actualD finiteD
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [actualTimeSecondMoment_eq_annealedSecondMoment n ht0.le]

/-- The completed exact finite-torus Green--Kubo formula, with `actualD`
computed from `timeDisplacementLaw` rather than an isomorphic substitute. -/
theorem greenKubo_actualD (n : ℕ) [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda) :
    (lambda : ℂ) ^ 2 * (actualD n lambda : ℂ) =
      2 + 2 * ∑ i, SquareIce.FiniteTorusGreenKubo.corr n
        (SquareIce.FiniteTorusGreenKubo.phi n i)
        (Ring.inverse
          (algebraMap ℂ (Hilbert n →L[ℂ] Hilbert n) (lambda : ℂ) -
            SquareIce.FiniteTorusGreenKubo.G n)
          (SquareIce.FiniteTorusGreenKubo.phi n i)) := by
  rw [actualD_eq_finiteD]
  exact greenKubo_finiteD n hlambda

end SquareIce.TorusWalk
