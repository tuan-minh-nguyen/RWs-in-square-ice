/-
Annealed stationarity of delayed skeleton characteristics on a finite torus.
The prefix has zero Fourier phase; the suffix has its actual integer
increment. No full-plane environment or increment hypothesis is used.
-/
import SquareIce.Analysis.ActualFiniteGreenKubo
import SquareIce.Probability.TorusTauberian

set_option maxHeartbeats 800000

noncomputable section
open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.TorusWalk
open Environment Environment.Torus

/-- Delayed characteristic, with the final environment seen by the particle. -/
noncomputable def delayedTiltObservable (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) : ℂ :=
  ∫ C, displacementPhase p
      (displacement n start C (a + b) - displacement n start C a) *
    f ((walkState n start C (a + b)).1 +ᵥ ω) ∂skeletonLaw n ω start

lemma displacementPhase_sub (p : Fin 2 → ℝ) (x y : ℤ × ℤ) :
    displacementPhase p (x - y) = displacementPhase p x * displacementPhase p (-y) := by
  simpa only [sub_eq_add_neg] using displacementPhase_add p x (-y)

lemma measurable_delayedTilt_integrand (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    Measurable (fun C => displacementPhase p
        (displacement n start C (a + b) - displacement n start C a) *
      f ((walkState n start C (a + b)).1 +ᵥ ω)) := by
  have h₁ := measurable_skeletonTilt_integrand n ω start (a + b) p f
  have h₂ : Measurable (fun C : ℕ → Choice => displacementPhase p
      (-displacement n start C a)) :=
    (measurable_of_countable (fun u : Lift n => displacementPhase p (-u.2))).comp
      (measurable_walkState n start a)
  convert h₁.mul h₂ using 1
  ext C
  rw [displacementPhase_sub]
  simp only [Pi.mul_apply]
  ring

lemma integrable_delayedTilt_integrand (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    Integrable (fun C => displacementPhase p
        (displacement n start C (a + b) - displacement n start C a) *
      f ((walkState n start C (a + b)).1 +ᵥ ω)) (skeletonLaw n ω start) := by
  apply Integrable.of_bound
    (measurable_delayedTilt_integrand n ω start a b p f).aestronglyMeasurable
    (∑ η : IceEnvironment n, ‖f η‖)
  filter_upwards with C
  rw [norm_mul]
  have hp : ‖displacementPhase p
      (displacement n start C (a + b) - displacement n start C a)‖ = 1 :=
    norm_fourier _
  rw [hp, one_mul]
  exact Finset.single_le_sum (fun η _ => norm_nonneg (f η)) (Finset.mem_univ _)

/-- One last choice following an `Iic q` prefix. -/
noncomputable def nextDelayedTiltSummand (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a : ℕ) {q : ℕ}
    (h : (i : Iic q) → Choice) (p : Fin 2 → ℝ) (f : Hilbert n) (c : Choice) : ℂ :=
  displacementPhase p
      (((prefixState n start h).2 - displacement n start (prefixChoices h) a) +
        integerJump c) *
    f (((prefixState n start h).1 + torusJump n c) +ᵥ ω)

lemma nextDelayedTiltSummand_integral (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a : ℕ) {q : ℕ}
    (h : (i : Iic q) → Choice) (p : Fin 2 → ℝ) (f : Hilbert n) :
    ∫ c, nextDelayedTiltSummand n ω start a h p f c ∂nextChoiceKernel n ω start q h =
      displacementPhase p
        ((prefixState n start h).2 - displacement n start (prefixChoices h) a) *
      tiltKernel n p f ((prefixState n start h).1 +ᵥ ω) := by
  change ∫ c, nextDelayedTiltSummand n ω start a h p f c ∂
    (choicePMF n ω (prefixState n start h).1).toMeasure = _
  rw [PMF.integral_eq_sum, tiltKernel_apply, tiltKernelApply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg
    (currentRate_nonneg n ω (prefixState n start h).1 c) (by norm_num))]
  let x := prefixState n start h
  change ((currentRate n ω x.1 c / 2 : ℝ) : ℂ) *
    nextDelayedTiltSummand n ω start a h p f c = _
  rw [← jumpRate_eq_currentRate n ω x.1 c]
  unfold nextDelayedTiltSummand
  rw [displacementPhase_add]
  rw [← jumpDisplacement_eq_integerJump c, ← jumpPhase_eq_displacementPhase]
  dsimp [x]
  rw [add_comm (prefixState n start h).1 (torusJump n c), add_vadd]
  ring

lemma integrable_nextDelayedTiltSummand_ofFinite (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a : ℕ) {q : ℕ} (p : Fin 2 → ℝ)
    (f : Hilbert n) (ν : Measure (((i : Iic q) → Choice) × Choice))
    [IsFiniteMeasure ν] :
    Integrable (fun z : ((i : Iic q) → Choice) × Choice =>
      nextDelayedTiltSummand n ω start a z.1 p f z.2) ν := by
  apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable
    (∑ η : IceEnvironment n, ‖f η‖)
  filter_upwards with z
  unfold nextDelayedTiltSummand
  rw [norm_mul]
  have hp : ‖displacementPhase p
      (((prefixState n start z.1).2 - displacement n start (prefixChoices z.1) a) +
        integerJump z.2)‖ = 1 := norm_fourier _
  rw [hp, one_mul]
  exact Finset.single_le_sum (fun η _ => norm_nonneg (f η)) (Finset.mem_univ _)

/-- Last-jump Markov recursion when at least one choice has already occurred. -/
lemma delayedTiltObservable_succ_of_pos (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (hab : 0 < a + b)
    (p : Fin 2 → ℝ) (f : Hilbert n) :
    delayedTiltObservable n ω start a (b + 1) p f =
      delayedTiltObservable n ω start a b p (tiltKernel n p f) := by
  let q := a + b - 1
  have hq : q + 1 = a + b := by dsimp [q]; omega
  have hq₂ : q + 2 = a + (b + 1) := by dsimp [q]; omega
  let μ := skeletonLaw n ω start
  let κ := nextChoiceKernel n ω start
  let H : ((i : Iic q) → Choice) × Choice → ℂ := fun z =>
    nextDelayedTiltSummand n ω start a z.1 p f z.2
  let pair : (ℕ → Choice) → ((i : Iic q) → Choice) × Choice := fun C =>
    (frestrictLe q C, C (q + 1))
  have href (C : ℕ → Choice) :
      displacement n start (prefixChoices (frestrictLe q C)) a =
        displacement n start C a := by
    have hw := walkState_prefixChoices_of_le n start C (a := q) (m := a) (by omega)
    exact congrArg Prod.snd hw.symm
  have hpair (C : ℕ → Choice) : H (pair C) =
      displacementPhase p
        (displacement n start C (a + (b + 1)) - displacement n start C a) *
      f ((walkState n start C (a + (b + 1))).1 +ᵥ ω) := by
    dsimp [H, pair, nextDelayedTiltSummand]
    rw [← walkState_eq_prefixState n start C q, href, ← hq₂]
    simp only [walkState_succ, advance, displacement]
    congr 2 <;> abel
  letI : IsProbabilityMeasure (μ.map pair) :=
    Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable pair μ)
  calc
    delayedTiltObservable n ω start a (b + 1) p f = ∫ C, H (pair C) ∂μ := by
      unfold delayedTiltObservable
      apply integral_congr_ae
      filter_upwards with C
      exact (hpair C).symm
    _ = ∫ z, H z ∂μ.map pair := by
      symm
      apply integral_map (by fun_prop : AEMeasurable pair μ)
      exact (integrable_nextDelayedTiltSummand_ofFinite n ω start a p f (μ.map pair)).1
    _ = ∫ z, H z ∂(μ.map (frestrictLe q) ⊗ₘ κ q) := by
      dsimp [μ, κ, pair, skeletonLaw]
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    _ = ∫ h, ∫ c, nextDelayedTiltSummand n ω start a h p f c ∂κ q h
        ∂μ.map (frestrictLe q) := by
      apply MeasureTheory.Measure.integral_compProd
      letI : IsProbabilityMeasure (μ.map (frestrictLe q)) :=
        Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable (frestrictLe q) μ)
      exact integrable_nextDelayedTiltSummand_ofFinite n ω start a p f
        (μ.map (frestrictLe q) ⊗ₘ κ q)
    _ = ∫ h, displacementPhase p
        ((prefixState n start h).2 - displacement n start (prefixChoices h) a) *
        tiltKernel n p f ((prefixState n start h).1 +ᵥ ω) ∂μ.map (frestrictLe q) := by
      apply integral_congr_ae
      filter_upwards with h
      exact nextDelayedTiltSummand_integral n ω start a h p f
    _ = ∫ C, displacementPhase p
        (displacement n start C (a + b) - displacement n start C a) *
        tiltKernel n p f ((walkState n start C (a + b)).1 +ᵥ ω) ∂μ := by
      rw [integral_map (by fun_prop : AEMeasurable (frestrictLe q) μ)]
      · apply integral_congr_ae
        filter_upwards with C
        rw [← walkState_eq_prefixState n start C q, href, hq]
        rfl
      · exact (measurable_of_finite _).aestronglyMeasurable
    _ = delayedTiltObservable n ω start a b p (tiltKernel n p f) := rfl

lemma delayedTiltObservable_zero (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    delayedTiltObservable n ω start a 0 p f =
      skeletonTiltObservable n ω start a (fun _ => 0) f := by
  unfold delayedTiltObservable skeletonTiltObservable
  apply integral_congr_ae
  filter_upwards with C
  simp [displacementPhase, Torus.fourier]

lemma delayedTiltObservable_zero_one (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (p : Fin 2 → ℝ) (f : Hilbert n) :
    delayedTiltObservable n ω start 0 1 p f = skeletonTiltObservable n ω start 1 p f := by
  unfold delayedTiltObservable skeletonTiltObservable
  simp only [Nat.zero_add, displacement_zero, sub_zero]

/-- Exact delayed Markov/tilt-kernel formula. -/
theorem delayedTiltObservable_eq_kernel_pow (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) :
    delayedTiltObservable n ω start a b p f =
      (tiltKernel n (fun _ => 0) ^ a) ((tiltKernel n p ^ b) f) (start +ᵥ ω) := by
  induction b generalizing f with
  | zero =>
      rw [delayedTiltObservable_zero, skeletonTiltObservable_eq_tiltKernel_pow]
      simp
  | succ b ih =>
      by_cases hab : 0 < a + b
      · rw [delayedTiltObservable_succ_of_pos n ω start a b hab, ih, pow_succ]
        rfl
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst a
        subst b
        rw [delayedTiltObservable_zero_one, skeletonTiltObservable_one]
        simp

lemma tiltKernel_zero_re (n : ℕ) [NeZero n] (f : Hilbert n)
    (ω : IceEnvironment n) :
    (tiltKernel n (fun _ => 0) f ω).re = baseKernel n (fun η => (f η).re) ω := by
  simp [tiltKernel_apply, tiltKernelApply, baseKernel, jumpPhase, Torus.fourier,
    Complex.re_sum]

lemma tiltKernel_zero_im (n : ℕ) [NeZero n] (f : Hilbert n)
    (ω : IceEnvironment n) :
    (tiltKernel n (fun _ => 0) f ω).im = baseKernel n (fun η => (f η).im) ω := by
  simp [tiltKernel_apply, tiltKernelApply, baseKernel, jumpPhase, Torus.fourier,
    Complex.im_sum]

lemma sum_mass_baseKernel (n : ℕ) [NeZero n] (f : IceEnvironment n → ℝ) :
    (∑ ω : IceEnvironment n, (uniformData n).mass ω * baseKernel n f ω) =
      ∑ ω : IceEnvironment n, (uniformData n).mass ω * f ω := by
  have h := congrArg (fun r : ℝ => (Fintype.card (IceEnvironment n) : ℝ)⁻¹ * r)
    (baseKernel_sum n f)
  simpa only [uniformData, Finset.mul_sum] using h

/-- One uncharged skeleton step preserves normalized uniform complex mass. -/
lemma sum_mass_tiltKernel_zero (n : ℕ) [NeZero n] (f : Hilbert n) :
    (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
      tiltKernel n (fun _ => 0) f ω) =
    ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * f ω := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, tiltKernel_zero_re]
    exact sum_mass_baseKernel n (fun η => (f η).re)
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, tiltKernel_zero_im]
    exact sum_mass_baseKernel n (fun η => (f η).im)

lemma sum_mass_tiltKernel_zero_pow (n : ℕ) [NeZero n] (a : ℕ) (f : Hilbert n) :
    (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
      (tiltKernel n (fun _ => 0) ^ a) f ω) =
    ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * f ω := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
      rw [pow_succ', mul_apply_eq_comp, sum_mass_tiltKernel_zero, ih]

lemma sum_mass_comp_vadd (n : ℕ) [NeZero n] (z : Vertex n)
    (F : IceEnvironment n → ℂ) :
    (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * F (z +ᵥ ω)) =
      ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * F ω := by
  calc
    (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * F (z +ᵥ ω)) =
        ∑ ω : IceEnvironment n, ((uniformData n).mass (z +ᵥ ω) : ℂ) * F (z +ᵥ ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [uniformData_massInvariant]
    _ = ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) * F ω := by
      simpa only [AddAction.toPerm_apply] using
        (Equiv.sum_comp (AddAction.toPerm z)
          (fun ω : IceEnvironment n => ((uniformData n).mass ω : ℂ) * F ω))

/-- **Annealed delayed skeleton stationarity**, for every final environment
observable and fixed torus base point. -/
theorem sum_mass_delayedTiltObservable (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℕ) (p : Fin 2 → ℝ) (f : Hilbert n) :
    (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
      delayedTiltObservable n ω start a b p f) =
    ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
      skeletonTiltObservable n ω start b p f := by
  simp_rw [delayedTiltObservable_eq_kernel_pow,
    skeletonTiltObservable_eq_tiltKernel_pow]
  calc
    (∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        (tiltKernel n (fun _ => 0) ^ a) ((tiltKernel n p ^ b) f) (start +ᵥ ω)) =
      ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        (tiltKernel n (fun _ => 0) ^ a) ((tiltKernel n p ^ b) f) ω :=
      sum_mass_comp_vadd n start _
    _ = ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        (tiltKernel n p ^ b) f ω := sum_mass_tiltKernel_zero_pow n a _
    _ = ∑ ω : IceEnvironment n, ((uniformData n).mass ω : ℂ) *
        (tiltKernel n p ^ b) f (start +ᵥ ω) := (sum_mass_comp_vadd n start _).symm

end SquareIce.TorusWalk
