import SquareIce.Probability.FullPlaneLaplaceResolvent
import SquareIce.Probability.FullPlaneTiltMoments
import SquareIce.Probability.FullPlaneContinuousMoments
import SquareIce.Analysis.LaplaceMoments
import SquareIce.Probability.FullPlaneTauberianAssembly

/-!
# Nonzero-tilt Laplace bridge for the actual full-plane walk

The phase-charged expectations below use the same outgoing clock and skeleton
as `FullPlaneWalk.timeCharacteristic`. A bounded observable is propagated by
the actual phase-weighted outgoing kernel. Its uniformized generator is the
existing `FiniteGreenKubo.multiTilt D.G D.B D.C`, not a replacement process.
-/

set_option maxHeartbeats 800000

noncomputable section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal InnerProduct ComplexConjugate

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

/-- The constant bounded observable used for the scalar characteristic. -/
def boundedOne : BoundedObservable where
  toFun _ := 1
  measurable := measurable_const
  bound := 1
  norm_le _ := by simp

@[simp] lemma boundedOne_toFun (ω : Environment) : boundedOne.toFun ω = 1 := rfl

/-- One step of the genuinely phase-weighted outgoing kernel. -/
noncomputable def phaseKernelObservable (p : Fin 2 → ℝ)
    (F : BoundedObservable) : BoundedObservable where
  toFun ω := ∑ c : Choice,
    (((currentRate ω 0 c / 2 : ℝ) : ℂ) * jumpPhase p c *
      F.toFun (translate (spatialJump c) ω))
  measurable := by
    apply Finset.measurable_sum
    intro c _
    exact (((Complex.measurable_ofReal.comp
      ((measurable_currentRate 0 c).div_const 2)).mul
      measurable_const).mul
      (F.measurable.comp (measurable_translate (spatialJump c))))
  bound := F.bound
  norm_le ω := by
    have hbound : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le ω)
    calc
      ‖∑ c : Choice, (((currentRate ω 0 c / 2 : ℝ) : ℂ) * jumpPhase p c *
          F.toFun (translate (spatialJump c) ω))‖ ≤
          ∑ c : Choice, ‖((currentRate ω 0 c / 2 : ℝ) : ℂ) * jumpPhase p c *
            F.toFun (translate (spatialJump c) ω)‖ := norm_sum_le _ _
      _ ≤ ∑ c : Choice, (currentRate ω 0 c / 2) * F.bound := by
        apply Finset.sum_le_sum
        intro c _
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (currentRate_nonneg ω 0 c) (by norm_num)),
          norm_jumpPhase, mul_one]
        exact mul_le_mul_of_nonneg_left (F.norm_le _)
          (div_nonneg (currentRate_nonneg ω 0 c) (by norm_num))
      _ = F.bound := by rw [← Finset.sum_mul, currentRate_half_sum, one_mul]

/-- The zero phase recovers the accepted uncharged kernel. -/
lemma phaseKernelObservable_zero_toFun (F : BoundedObservable) :
    (phaseKernelObservable 0 F).toFun = (uniformizedObservable F).toFun := by
  funext ω
  simp [phaseKernelObservable, uniformizedObservable, jumpPhase, Environment.Torus.fourier]

/-- Exact phase-charged expectation on a fixed finite skeleton horizon. -/
noncomputable def phaseSkeletonObservable (p : Fin 2 → ℝ)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) : ℂ :=
  ∫ C, displacementPhase p (displacement start C k) *
    F.toFun (environmentSeen ω start C k) ∂skeletonLaw ω start

@[simp] lemma displacementPhase_at_zero (p : Fin 2 → ℝ) :
    displacementPhase p 0 = 1 := by
  simp [displacementPhase, Environment.Torus.fourier]

@[simp] lemma norm_phaseDisplacement (p : Fin 2 → ℝ) (z : Lattice) :
    ‖displacementPhase p z‖ = 1 := by
  exact norm_fourier _

lemma measurable_pathDisplacementForPhase (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => displacement start C k) := by
  exact (measurable_of_countable (fun z : Lattice => z - start)).comp
    (measurable_walkState start k)

lemma measurable_skeletonPhaseIntegrand (p : Fin 2 → ℝ) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => displacementPhase p (displacement start C k) *
      F.toFun (environmentSeen ω start C k)) := by
  exact ((measurable_of_countable (displacementPhase p)).comp
    (measurable_pathDisplacementForPhase start k)).mul
    (F.measurable.comp (measurable_environmentSeen ω start k))

lemma integrable_phaseSkeletonObservable (p : Fin 2 → ℝ) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    Integrable (fun C => displacementPhase p (displacement start C k) *
      F.toFun (environmentSeen ω start C k)) (skeletonLaw ω start) := by
  apply Integrable.of_bound
    (measurable_skeletonPhaseIntegrand p F ω start k).aestronglyMeasurable F.bound
  filter_upwards with C
  rw [norm_mul, norm_phaseDisplacement, one_mul]
  exact F.norm_le _

@[simp] lemma displacementPhase_spatialJump (p : Fin 2 → ℝ) (c : Choice) :
    displacementPhase p (spatialJump c) = jumpPhase p c := by
  rcases c with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [spatialJump, displacementPhase, jumpPhase, Environment.Torus.fourier]

lemma phaseSkeletonObservable_zero (p : Fin 2 → ℝ) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    phaseSkeletonObservable p F ω start 0 = F.toFun (translate start ω) := by
  unfold phaseSkeletonObservable
  simp only [displacement_zero, displacementPhase_at_zero, one_mul]
  simp [environmentSeen]

/-- The first charged skeleton expectation is the displayed phase kernel. -/
lemma phaseSkeletonObservable_one (p : Fin 2 → ℝ) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    phaseSkeletonObservable p F ω start 1 =
      (phaseKernelObservable p F).toFun (translate start ω) := by
  have heq : (fun C : ℕ → Choice => displacementPhase p (displacement start C 1) *
      F.toFun (environmentSeen ω start C 1)) = fun C =>
      displacementPhase p (spatialJump (C 0)) *
        F.toFun (translate (start + spatialJump (C 0)) ω) := by
    funext C
    have hd : displacement start C 1 = spatialJump (C 0) := by simp [displacement]
    rw [hd]
    rfl
  unfold phaseSkeletonObservable
  rw [heq]
  calc
    (∫ C : ℕ → Choice, displacementPhase p (spatialJump (C 0)) *
        F.toFun (translate (start + spatialJump (C 0)) ω) ∂skeletonLaw ω start) =
        ∫ c, displacementPhase p (spatialJump c) *
          F.toFun (translate (start + spatialJump c) ω) ∂
            (skeletonLaw ω start).map (fun C => C 0) := by
      symm
      apply integral_map (measurable_pi_apply 0).aemeasurable
      exact (measurable_of_finite _).aestronglyMeasurable
    _ = ∫ c, displacementPhase p (spatialJump c) *
          F.toFun (translate (start + spatialJump c) ω) ∂
          (choicePMF ω start).toMeasure := by rw [skeletonLaw_map_zero]
    _ = _ := by
      rw [PMF.integral_eq_sum]
      change (∑ c : Choice, ((choicePMF ω start) c).toReal •
        (displacementPhase p (spatialJump c) *
          F.toFun (translate (start + spatialJump c) ω))) = ∑ c : Choice,
        (((currentRate (translate start ω) 0 c / 2 : ℝ) : ℂ) * jumpPhase p c *
          F.toFun (translate (spatialJump c) (translate start ω)))
      apply Finset.sum_congr rfl
      intro c _
      simp only [choicePMF_apply]
      rw [ENNReal.toReal_ofReal
        (div_nonneg (currentRate_nonneg ω start c) (by norm_num)),
        RCLike.real_smul_eq_coe_mul, displacementPhase_spatialJump]
      change ((currentRate ω start c / 2 : ℝ) : ℂ) *
        (jumpPhase p c * F.toFun (translate (start + spatialJump c) ω)) = _
      rw [← currentRate_translate, translate_translate,
        show spatialJump c + start = start + spatialJump c from add_comm _ _]
      ring

end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

/-- The last-choice charged summand. The prefix phase stays explicit. -/
noncomputable def nextPhaseObservableSummand (p : Fin 2 → ℝ)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {a : ℕ}
    (h : (i : Iic a) → Choice) (c : Choice) : ℂ :=
  displacementPhase p (prefixState start h - start) * jumpPhase p c *
    F.toFun (translate (prefixState start h + spatialJump c) ω)

lemma nextPhaseObservableSummand_integral (p : Fin 2 → ℝ)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {a : ℕ}
    (h : (i : Iic a) → Choice) :
    ∫ c, nextPhaseObservableSummand p F ω start h c ∂nextChoiceKernel ω start a h =
      displacementPhase p (prefixState start h - start) *
        (phaseKernelObservable p F).toFun (translate (prefixState start h) ω) := by
  change ∫ c, nextPhaseObservableSummand p F ω start h c ∂
    (choicePMF ω (prefixState start h)).toMeasure = _
  rw [PMF.integral_eq_sum]
  change (∑ c : Choice, ((choicePMF ω (prefixState start h)) c).toReal •
    nextPhaseObservableSummand p F ω start h c) = _
  rw [phaseKernelObservable, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal
    (div_nonneg (currentRate_nonneg ω (prefixState start h) c) (by norm_num)),
    RCLike.real_smul_eq_coe_mul, ← currentRate_translate]
  simp only [nextPhaseObservableSummand]
  rw [translate_translate,
    show spatialJump c + prefixState start h = prefixState start h + spatialJump c from
      add_comm _ _]
  let a : ℂ := ((currentRate ω (prefixState start h) c / 2 : ℝ) : ℂ)
  let b : ℂ := displacementPhase p (prefixState start h - start)
  let c' : ℂ := jumpPhase p c
  let d : ℂ := F.toFun (translate (prefixState start h + spatialJump c) ω)
  change a * (b * c' * d) = b * (a * c' * d)
  ac_rfl

lemma integrable_nextPhaseObservableSummand_ofFinite (p : Fin 2 → ℝ)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {a : ℕ}
    (ν : Measure (((i : Iic a) → Choice) × Choice)) [IsFiniteMeasure ν] :
    Integrable (fun z : ((i : Iic a) → Choice) × Choice =>
      nextPhaseObservableSummand p F ω start z.1 z.2) ν := by
  apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable F.bound
  filter_upwards with z
  simp only [nextPhaseObservableSummand, norm_mul, norm_phaseDisplacement,
    norm_jumpPhase, one_mul]
  exact F.norm_le _

/-- Markov recursion for the actual charged skeleton. -/
lemma phaseSkeletonObservable_succ_succ (p : Fin 2 → ℝ) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (a : ℕ) :
    phaseSkeletonObservable p F ω start (a + 2) =
      phaseSkeletonObservable p (phaseKernelObservable p F) ω start (a + 1) := by
  let μ := skeletonLaw ω start
  let κ := nextChoiceKernel ω start
  let H : ((i : Iic a) → Choice) × Choice → ℂ := fun z =>
    nextPhaseObservableSummand p F ω start z.1 z.2
  let pair : (ℕ → Choice) → ((i : Iic a) → Choice) × Choice := fun C =>
    (frestrictLe a C, C (a + 1))
  have hpair (C : ℕ → Choice) : H (pair C) =
      displacementPhase p (displacement start C (a + 2)) *
        F.toFun (environmentSeen ω start C (a + 2)) := by
    dsimp [H, pair, nextPhaseObservableSummand, environmentSeen]
    rw [← walkState_eq_prefixState start C a]
    have hd : displacement start C (a + 2) =
        (walkState start C (a + 1) - start) + spatialJump (C (a + 1)) := by
      simp only [displacement, walkState_succ]
      abel
    rw [hd, displacementPhase_add, displacementPhase_spatialJump]
    rfl
  letI : IsProbabilityMeasure (μ.map pair) :=
    Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable pair μ)
  calc
    phaseSkeletonObservable p F ω start (a + 2) = ∫ C, H (pair C) ∂μ := by
      unfold phaseSkeletonObservable
      apply integral_congr_ae
      filter_upwards with C
      exact (hpair C).symm
    _ = ∫ z, H z ∂μ.map pair := by
      symm
      apply integral_map (by fun_prop : AEMeasurable pair μ)
      exact (integrable_nextPhaseObservableSummand_ofFinite p F ω start (μ.map pair)).1
    _ = ∫ z, H z ∂(μ.map (frestrictLe a) ⊗ₘ κ a) := by
      dsimp [μ, κ, pair, skeletonLaw]
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    _ = ∫ h, ∫ c, nextPhaseObservableSummand p F ω start h c ∂κ a h
          ∂μ.map (frestrictLe a) := by
      apply MeasureTheory.Measure.integral_compProd
      letI : IsProbabilityMeasure (μ.map (frestrictLe a)) :=
        Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable (frestrictLe a) μ)
      exact integrable_nextPhaseObservableSummand_ofFinite p F ω start
        (μ.map (frestrictLe a) ⊗ₘ κ a)
    _ = ∫ h, displacementPhase p (prefixState start h - start) *
          (phaseKernelObservable p F).toFun (translate (prefixState start h) ω)
          ∂μ.map (frestrictLe a) := by
      apply integral_congr_ae
      filter_upwards with h
      exact nextPhaseObservableSummand_integral p F ω start h
    _ = ∫ C, displacementPhase p (displacement start C (a + 1)) *
          (phaseKernelObservable p F).toFun
            (translate (walkState start C (a + 1)) ω) ∂μ := by
      rw [integral_map (by fun_prop : AEMeasurable (frestrictLe a) μ)]
      · apply integral_congr_ae
        filter_upwards with C
        rw [← walkState_eq_prefixState start C a]
        rfl
      · exact (measurable_of_finite _).aestronglyMeasurable
    _ = phaseSkeletonObservable p (phaseKernelObservable p F) ω start (a + 1) := by
      rfl

/-- All-order iterates of the charged bounded kernel. -/
def phaseObservableIterate (p : Fin 2 → ℝ) (F : BoundedObservable) :
    ℕ → BoundedObservable
  | 0 => F
  | k + 1 => phaseObservableIterate p (phaseKernelObservable p F) k

@[simp] lemma phaseObservableIterate_zero (p : Fin 2 → ℝ) (F : BoundedObservable) :
    phaseObservableIterate p F 0 = F := rfl

@[simp] lemma phaseObservableIterate_bound (p : Fin 2 → ℝ)
    (F : BoundedObservable) (k : ℕ) :
    (phaseObservableIterate p F k).bound = F.bound := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => exact ih (phaseKernelObservable p F)

/-- Every finite charged skeleton expectation is the same iterate of the
actual phase-weighted outgoing kernel. -/
theorem phaseSkeletonObservable_eq_phaseObservableIterate (p : Fin 2 → ℝ)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    phaseSkeletonObservable p F ω start k =
      (phaseObservableIterate p F k).toFun (translate start ω) := by
  induction k generalizing F with
  | zero => exact phaseSkeletonObservable_zero p F ω start
  | succ k ih =>
      cases k with
      | zero => exact phaseSkeletonObservable_one p F ω start
      | succ a =>
        calc
          phaseSkeletonObservable p F ω start (a + 2) =
              phaseSkeletonObservable p (phaseKernelObservable p F) ω start (a + 1) :=
            phaseSkeletonObservable_succ_succ p F ω start a
          _ = (phaseObservableIterate p (phaseKernelObservable p F) (a + 1)).toFun
              (translate start ω) := ih (phaseKernelObservable p F)
          _ = (phaseObservableIterate p F (a + 2)).toFun (translate start ω) := rfl

end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

/-- Scalar tilted generator on a bounded measurable representative. -/
noncomputable def phaseEnvironmentGenerator (p : Fin 2 → ℝ)
    (F : BoundedObservable) (ω : Environment) : ℂ :=
  ∑ c : Choice, (currentRate ω 0 c : ℂ) *
    (jumpPhase p c * F.toFun (translate (spatialJump c) ω) - F.toFun ω)

/-- The choice sum is literally the accepted generator plus the two actual
forward/backward exponential tilts. -/
lemma phaseEnvironmentGenerator_eq_paper (p : Fin 2 → ℝ)
    (F : BoundedObservable) (ω : Environment) :
    phaseEnvironmentGenerator p F ω =
      complexEnvironmentGenerator F.toFun ω + ∑ i : Axis,
        ((Complex.exp ((p i : ℂ) * Complex.I) - 1) * forwardRate i ω *
            F.toFun (translate (InfiniteVolume.step i) ω) +
          (Complex.exp (-(p i : ℂ) * Complex.I) - 1) * backwardRate i ω *
            F.toFun (translate (-InfiniteVolume.step i) ω)) := by
  rw [phaseEnvironmentGenerator, complexEnvironmentGenerator_eq_choices]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, currentRate,
    currentForwardRate, currentBackwardRate, spatialJump, jumpPhase,
    forwardRate, backwardRate, Fin.sum_univ_two, Environment.Torus.fourier]
  have hzero (i : Axis) : (0 : Lattice) - InfiniteVolume.step i = -InfiniteVolume.step i := by simp
  simp only [hzero]
  push_cast
  ring

/-- The charged kernel is `F + G_p F / 2`, with total outgoing rate two. -/
lemma phaseKernelObservable_toFun_eq (p : Fin 2 → ℝ) (F : BoundedObservable)
    (ω : Environment) :
    (phaseKernelObservable p F).toFun ω =
      F.toFun ω + phaseEnvironmentGenerator p F ω / 2 := by
  have hrate : (∑ c : Choice, (currentRate ω 0 c : ℂ)) = 2 := by
    exact_mod_cast currentRate_sum ω 0
  have hdiff : phaseEnvironmentGenerator p F ω =
      (∑ c : Choice, (currentRate ω 0 c : ℂ) * jumpPhase p c *
        F.toFun (translate (spatialJump c) ω)) - 2 * F.toFun ω := by
    rw [phaseEnvironmentGenerator]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have hsecond : (∑ c : Choice, (currentRate ω 0 c : ℂ) * F.toFun ω) =
        2 * F.toFun ω := by rw [← Finset.sum_mul, hrate]
    rw [hsecond]
    apply congrArg (· - 2 * F.toFun ω)
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hdiff]
  change (∑ c : Choice, (((currentRate ω 0 c / 2 : ℝ) : ℂ) * jumpPhase p c *
      F.toFun (translate (spatialJump c) ω))) = _
  calc
    _ = (1 / 2 : ℂ) * ∑ c : Choice, (currentRate ω 0 c : ℂ) * jumpPhase p c *
        F.toFun (translate (spatialJump c) ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      push_cast
      ring
    _ = F.toFun ω + ((∑ c : Choice, (currentRate ω 0 c : ℂ) * jumpPhase p c *
        F.toFun (translate (spatialJump c) ω)) - 2 * F.toFun ω) / 2 := by ring

end SquareIce.FullPlaneWalk

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- The genuine bounded operator `T_p = I + G_p/2`. -/
noncomputable def outgoingPhase (p : Fin 2 → ℝ) : D.H →L[ℂ] D.H :=
  ContinuousLinearMap.id ℂ D.H + (2 : ℂ)⁻¹ •
    FiniteGreenKubo.multiTilt D.G D.B D.C p

lemma uniformizedGenerator_outgoingPhase (p : Fin 2 → ℝ) :
    SquareIce.Analysis.FinitePoisson.uniformizedGenerator (D.outgoingPhase p) =
      FiniteGreenKubo.multiTilt D.G D.B D.C p := by
  unfold SquareIce.Analysis.FinitePoisson.uniformizedGenerator outgoingPhase
  module

/-- The manuscript's `multiTilt` has the same almost-everywhere action as the
charged scalar generator on every bounded observable. -/
lemma coeFn_multiTilt_boundedObservable (p : Fin 2 → ℝ) (F : BoundedObservable) :
    FiniteGreenKubo.multiTilt D.G D.B D.C p (F.toL2 D) =ᵐ[D.π]
      phaseEnvironmentGenerator p F := by
  let v : D.H := F.toL2 D
  let a : Axis → ℂ := fun i => Complex.exp ((p i : ℂ) * Complex.I) - 1
  let b : Axis → ℂ := fun i => Complex.exp (-(p i : ℂ) * Complex.I) - 1
  have hae : FiniteGreenKubo.multiTilt D.G D.B D.C p v =ᵐ[D.π] fun ω =>
      complexEnvironmentGenerator F.toFun ω + ∑ i : Axis,
        (a i * forwardRate i ω * F.toFun (translate (InfiniteVolume.step i) ω) +
         b i * backwardRate i ω * F.toFun (translate (-InfiniteVolume.step i) ω)) := by
    unfold FiniteGreenKubo.multiTilt
    rw [Fin.sum_univ_two]
    change (D.G v + (((a 0 • D.B 0 + b 0 • D.C 0) +
      (a 1 • D.B 1 + b 1 • D.C 1)) v) : D.H) =ᵐ[D.π] _
    filter_upwards [
      Lp.coeFn_add (D.G v)
        (((a 0 • D.B 0 + b 0 • D.C 0) + (a 1 • D.B 1 + b 1 • D.C 1)) v),
      Lp.coeFn_add ((a 0 • D.B 0) v + (b 0 • D.C 0) v)
        ((a 1 • D.B 1) v + (b 1 • D.C 1) v),
      Lp.coeFn_add (a 0 • D.B 0 v) (b 0 • D.C 0 v),
      Lp.coeFn_add (a 1 • D.B 1 v) (b 1 • D.C 1 v),
      Lp.coeFn_smul (a 0) (D.B 0 v), Lp.coeFn_smul (b 0) (D.C 0 v),
      Lp.coeFn_smul (a 1) (D.B 1 v), Lp.coeFn_smul (b 1) (D.C 1 v),
      D.coeFn_B 0 v, D.coeFn_C 0 v, D.coeFn_B 1 v, D.coeFn_C 1 v,
      D.coeFn_G_boundedObservable F,
      D.ae_translate (InfiniteVolume.step 0) (F.coeFn_toL2 D),
      D.ae_translate (-InfiniteVolume.step 0) (F.coeFn_toL2 D),
      D.ae_translate (InfiniteVolume.step 1) (F.coeFn_toL2 D),
      D.ae_translate (-InfiniteVolume.step 1) (F.coeFn_toL2 D)]
      with ω hadd hsum hzero hone ha0 hb0 ha1 hb1 hB0 hC0 hB1 hC1 hG
        hp0 hn0 hp1 hn1
    simp only [Pi.add_apply] at hadd hsum hzero hone
    simp only [Pi.smul_apply, smul_eq_mul] at ha0 hb0 ha1 hb1
    rw [hadd]
    simp only [ContinuousLinearMap.add_apply]
    rw [hsum]
    simp only [ContinuousLinearMap.smul_apply]
    simp only [Fin.sum_univ_two]
    change _ = complexEnvironmentGenerator F.toFun ω +
      ((a 0 * forwardRate 0 ω * F.toFun (translate (InfiniteVolume.step 0) ω) +
        b 0 * backwardRate 0 ω * F.toFun (translate (-InfiniteVolume.step 0) ω)) +
       (a 1 * forwardRate 1 ω * F.toFun (translate (InfiniteVolume.step 1) ω) +
        b 1 * backwardRate 1 ω * F.toFun (translate (-InfiniteVolume.step 1) ω)))
    rw [hzero, hone, ha0, hb0, ha1, hb1, hB0, hC0, hB1, hC1, hG,
      hp0, hn0, hp1, hn1]
    ring
  filter_upwards [hae] with ω hω
  rw [hω, phaseEnvironmentGenerator_eq_paper]

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce FullPlaneWalk SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

variable (D : StationaryModel)

lemma outgoingPhase_toL2 (p : Fin 2 → ℝ) (F : BoundedObservable) :
    D.outgoingPhase p (F.toL2 D) = (phaseKernelObservable p F).toL2 D := by
  apply Lp.ext
  let Gp := FiniteGreenKubo.multiTilt D.G D.B D.C p
  filter_upwards [D.coeFn_multiTilt_boundedObservable p F, F.coeFn_toL2 D,
    (phaseKernelObservable p F).coeFn_toL2 D,
    Lp.coeFn_add (F.toL2 D) (((2 : ℂ)⁻¹ • Gp) (F.toL2 D)),
    Lp.coeFn_smul ((2 : ℂ)⁻¹) (Gp (F.toL2 D))]
      with ω hGp hF hK hadd hsmul
  change D.outgoingPhase p (F.toL2 D) ω = (phaseKernelObservable p F).toL2 D ω
  rw [hK]
  change ((F.toL2 D + ((2 : ℂ)⁻¹ • Gp) (F.toL2 D) : D.H)) ω = _
  rw [hadd]
  simp only [Pi.add_apply, ContinuousLinearMap.smul_apply]
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  change F.toL2 D ω + (2 : ℂ)⁻¹ * Gp (F.toL2 D) ω = _
  rw [hF, hGp, phaseKernelObservable_toFun_eq]
  ring

/-- Powers of the actual bounded tilted operator are the scalar charged
kernel iterates. -/
theorem outgoingPhase_pow_toL2 (p : Fin 2 → ℝ) (F : BoundedObservable) (k : ℕ) :
    (D.outgoingPhase p ^ k) (F.toL2 D) = (phaseObservableIterate p F k).toL2 D := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, D.outgoingPhase_toL2 p F, ih]
    rfl

theorem outgoingPhase_pow_eq_phaseSkeletonObservable (p : Fin 2 → ℝ)
    (F : BoundedObservable) (k : ℕ) :
    (D.outgoingPhase p ^ k) (F.toL2 D) =ᵐ[D.π]
      fun ω => phaseSkeletonObservable p F ω 0 k := by
  rw [D.outgoingPhase_pow_toL2 p F k]
  filter_upwards [(phaseObservableIterate p F k).coeFn_toL2 D] with ω hω
  rw [hω, phaseSkeletonObservable_eq_phaseObservableIterate, translate_zero]

lemma norm_outgoingPhase_pow_toL2_le (p : Fin 2 → ℝ)
    (F : BoundedObservable) (k : ℕ) :
    ‖(D.outgoingPhase p ^ k) (F.toL2 D)‖ ≤ F.bound := by
  rw [D.outgoingPhase_pow_toL2 p F k]
  simpa only [phaseObservableIterate_bound] using
    (phaseObservableIterate p F k).norm_toL2_le D

/-- Single-orbit semigroup bound for every nonzero tilt and every bounded
observable; no all-`L²` contraction assertion is made. -/
theorem norm_operatorSemigroup_multiTilt_toL2_le (p : Fin 2 → ℝ)
    (F : BoundedObservable) {t : ℝ} (ht : 0 ≤ t) :
    ‖operatorSemigroup (FiniteGreenKubo.multiTilt D.G D.B D.C p) t (F.toL2 D)‖ ≤
      F.bound := by
  have hpoisson (v : D.H) : poissonOrbit (D.outgoingPhase p) t v =
      operatorSemigroup (FiniteGreenKubo.multiTilt D.G D.B D.C p) t v := by
    rw [poissonOrbit_eq_operatorSemigroup, D.uniformizedGenerator_outgoingPhase p]
  rw [← hpoisson]
  exact norm_poissonOrbit_le_of_pow_norm_le (D.outgoingPhase p) (F.toL2 D) F.bound ht
    (D.norm_outgoingPhase_pow_toL2_le p F)

lemma summable_poisson_outgoingPhase_terms (p : Fin 2 → ℝ)
    (F : BoundedObservable) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ => rateTwoPoissonWeight t k •
      (D.outgoingPhase p ^ k) (F.toL2 D)) := by
  apply Summable.of_norm_bounded ((summable_rateTwoPoissonWeight t).mul_right F.bound)
  intro k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
  exact mul_le_mul_of_nonneg_left (D.norm_outgoingPhase_pow_toL2_le p F k)
    (rateTwoPoissonWeight_nonneg ht k)

lemma expectation_poissonOrbit_outgoingPhase (p : Fin 2 → ℝ)
    (F : BoundedObservable) {t : ℝ} (ht : 0 ≤ t) :
    D.expectation (poissonOrbit (D.outgoingPhase p) t (F.toL2 D)) =
      ∑' k : ℕ, rateTwoPoissonWeight t k •
        D.expectation ((D.outgoingPhase p ^ k) (F.toL2 D)) := by
  unfold poissonOrbit
  calc
    _ = ∑' k : ℕ, D.expectation (rateTwoPoissonWeight t k •
        (D.outgoingPhase p ^ k) (F.toL2 D)) :=
      D.expectation.map_tsum (D.summable_poisson_outgoingPhase_terms p F ht)
    _ = _ := by
      apply tsum_congr
      intro k
      exact D.expectation.map_smul_of_tower (rateTwoPoissonWeight t k) _

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

lemma norm_phaseSkeletonObservable_le (p : Fin 2 → ℝ) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    ‖phaseSkeletonObservable p F ω start k‖ ≤ F.bound := by
  have h := norm_integral_le_of_norm_le_const
    (μ := skeletonLaw ω start) (C := F.bound)
    (f := fun C => displacementPhase p (displacement start C k) *
      F.toFun (environmentSeen ω start C k))
    (ae_of_all _ fun C => by
      rw [norm_mul, norm_phaseDisplacement, one_mul]
      exact F.norm_le _)
  simpa [phaseSkeletonObservable] using h

lemma measurable_phaseSkeletonObservable (p : Fin 2 → ℝ) (F : BoundedObservable)
    (start : Lattice) (k : ℕ) :
    Measurable (fun ω => phaseSkeletonObservable p F ω start k) := by
  let f : Environment → (ℕ → Choice) → ℂ := fun ω C =>
    displacementPhase p (displacement start C k) *
      F.toFun (environmentSeen ω start C k)
  have hmeas : Measurable (Function.uncurry f) := by
    exact ((measurable_of_countable (displacementPhase p)).comp
      ((measurable_pathDisplacementForPhase start k).comp measurable_snd)).mul
      (F.measurable.comp (measurable_environmentSeen_joint start k))
  have h := hmeas.stronglyMeasurable.integral_kernel_prod_right (κ := skeletonKernel start)
  exact h.measurable

/-- The charged continuous-time response is the Poisson mixture of the actual
charged skeleton. It is extended arbitrarily by zero for negative time and is
used only on `Set.Ioi 0`. -/
noncomputable def phaseAnnealedTimeResponse (D : StationaryModel) (p : Fin 2 → ℝ)
    (F : BoundedObservable) (t : ℝ) : ℂ :=
  if ht : 0 ≤ t then
    ∫ ω, ∑' k : ℕ, rateTwoPoissonWeight t k • phaseSkeletonObservable p F ω 0 k ∂D.π
  else 0

lemma phaseAnnealedTimeResponse_eq_poisson (D : StationaryModel) (p : Fin 2 → ℝ)
    (F : BoundedObservable) {t : ℝ} (ht : 0 ≤ t) :
    phaseAnnealedTimeResponse D p F t = ∑' k : ℕ, rateTwoPoissonWeight t k •
      D.expectation ((D.outgoingPhase p ^ k) (F.toL2 D)) := by
  simp only [phaseAnnealedTimeResponse, dif_pos ht]
  have hskel (k : ℕ) : Integrable (fun ω => phaseSkeletonObservable p F ω 0 k) D.π :=
    Integrable.of_bound (measurable_phaseSkeletonObservable p F 0 k).aestronglyMeasurable
      F.bound (ae_of_all _ fun ω => norm_phaseSkeletonObservable_le p F ω 0 k)
  have hFi (k : ℕ) : Integrable
      (fun ω => rateTwoPoissonWeight t k • phaseSkeletonObservable p F ω 0 k) D.π := by
    have h := Integrable.smul (rateTwoPoissonWeight t k) (hskel k)
    refine h.congr (ae_of_all _ fun ω => ?_)
    exact Pi.smul_apply (rateTwoPoissonWeight t k)
      (fun ω => phaseSkeletonObservable p F ω 0 k) ω
  have hnorm_bound (k : ℕ) (ω : Environment) :
      ‖rateTwoPoissonWeight t k • phaseSkeletonObservable p F ω 0 k‖ ≤
        rateTwoPoissonWeight t k * F.bound := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    exact mul_le_mul_of_nonneg_left (norm_phaseSkeletonObservable_le p F ω 0 k)
      (rateTwoPoissonWeight_nonneg ht k)
  have hint_norm_bound (k : ℕ) :
      (∫ ω, ‖rateTwoPoissonWeight t k • phaseSkeletonObservable p F ω 0 k‖ ∂D.π) ≤
        rateTwoPoissonWeight t k * F.bound := by
    calc
      _ ≤ ∫ _ω : Environment, rateTwoPoissonWeight t k * F.bound ∂D.π := by
        apply integral_mono (hFi k).norm (integrable_const _)
        intro ω
        exact hnorm_bound k ω
      _ = _ := by simp
  have hnorms : Summable (fun k : ℕ =>
      ∫ ω, ‖rateTwoPoissonWeight t k • phaseSkeletonObservable p F ω 0 k‖ ∂D.π) := by
    apply Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun ω => norm_nonneg _) hint_norm_bound
    exact (summable_rateTwoPoissonWeight t).mul_right F.bound
  calc
    (∫ ω, ∑' k : ℕ, rateTwoPoissonWeight t k • phaseSkeletonObservable p F ω 0 k ∂D.π) =
        ∑' k : ℕ, ∫ ω, rateTwoPoissonWeight t k •
          phaseSkeletonObservable p F ω 0 k ∂D.π :=
      (integral_tsum_of_summable_integral_norm hFi hnorms).symm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [integral_smul, D.expectation_apply]
      congr 1
      exact integral_congr_ae (D.outgoingPhase_pow_eq_phaseSkeletonObservable p F k).symm

/-- **Actual nonzero-tilt continuous-time semigroup identity.** -/
theorem phaseAnnealedTimeResponse_eq_operatorSemigroup (D : StationaryModel)
    (p : Fin 2 → ℝ) (F : BoundedObservable) {t : ℝ} (ht : 0 ≤ t) :
    phaseAnnealedTimeResponse D p F t =
      D.expectation (operatorSemigroup (FiniteGreenKubo.multiTilt D.G D.B D.C p) t
        (F.toL2 D)) := by
  rw [phaseAnnealedTimeResponse_eq_poisson D p F ht,
    ← D.expectation_poissonOrbit_outgoingPhase p F ht]
  congr 1
  rw [poissonOrbit_eq_operatorSemigroup, D.uniformizedGenerator_outgoingPhase p]

end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

lemma boundedOne_toL2_eq_one (D : StationaryModel) : boundedOne.toL2 D = D.one := by
  apply Lp.ext
  filter_upwards [boundedOne.coeFn_toL2 D, D.coeFn_one] with ω hω h1
  rw [hω, h1]
  rfl

lemma phaseAnnealedTimeResponse_one (D : StationaryModel) (p : Fin 2 → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    phaseAnnealedTimeResponse D p boundedOne t =
      ∫ ω, timeCharacteristic ω 0 t ht p ∂D.π := by
  simp only [phaseAnnealedTimeResponse, dif_pos ht]
  apply integral_congr_ae
  filter_upwards with ω
  rw [timeCharacteristic_eq_poisson_mixture]
  apply tsum_congr
  intro k
  congr 1
  unfold phaseSkeletonObservable
  apply integral_congr_ae
  filter_upwards with C
  simp

/-- Positive-time Laplace transform of the bounded-observable charged response. -/
noncomputable def phaseLaplaceResponse (D : StationaryModel) (lambda : ℝ)
    (p : Fin 2 → ℝ) (F : BoundedObservable) : ℂ :=
  ∫ t in Set.Ioi 0, Real.exp (-lambda * t) • phaseAnnealedTimeResponse D p F t

lemma integrableOn_dampedOrbit_multiTilt_toL2 (D : StationaryModel) (p : Fin 2 → ℝ)
    (F : BoundedObservable) {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (dampedOrbit (FiniteGreenKubo.multiTilt D.G D.B D.C p)
      lambda (F.toL2 D)) (Set.Ioi 0) :=
  integrableOn_dampedOrbit_of_orbit _ hlambda _ F.bound
    (fun _ ht => D.norm_operatorSemigroup_multiTilt_toL2_le p F ht)

lemma resolventOperator_laplaceVector_multiTilt_toL2 (D : StationaryModel)
    (p : Fin 2 → ℝ) (F : BoundedObservable) {lambda : ℝ} (hlambda : 0 < lambda) :
    resolventOperator (FiniteGreenKubo.multiTilt D.G D.B D.C p) lambda
      (laplaceVector (FiniteGreenKubo.multiTilt D.G D.B D.C p) lambda (F.toL2 D)) =
      F.toL2 D :=
  resolventOperator_laplaceVector_of_orbit _ hlambda _ F.bound
    (fun _ ht => D.norm_operatorSemigroup_multiTilt_toL2_le p F ht)

lemma integrableOn_damped_phaseAnnealedTimeResponse (D : StationaryModel)
    (p : Fin 2 → ℝ) (F : BoundedObservable) {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (fun t => Real.exp (-lambda * t) • phaseAnnealedTimeResponse D p F t)
      (Set.Ioi 0) := by
  have h := D.expectation.integrable_comp (integrableOn_dampedOrbit_multiTilt_toL2 D p F hlambda)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change D.expectation (dampedOrbit (FiniteGreenKubo.multiTilt D.G D.B D.C p)
    lambda (F.toL2 D) t) = _
  rw [dampedOrbit, D.expectation.map_smul_of_tower,
    phaseAnnealedTimeResponse_eq_operatorSemigroup D p F ht.le]

/-- The path-response Laplace vector is the vector Laplace integral of the
actual nonzero-tilt semigroup. -/
theorem phaseLaplaceResponse_eq_laplaceVector (D : StationaryModel)
    (p : Fin 2 → ℝ) (F : BoundedObservable) {lambda : ℝ} (hlambda : 0 < lambda) :
    phaseLaplaceResponse D lambda p F =
      D.expectation (laplaceVector (FiniteGreenKubo.multiTilt D.G D.B D.C p)
        lambda (F.toL2 D)) := by
  unfold phaseLaplaceResponse
  calc
    _ = ∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
        D.expectation (operatorSemigroup (FiniteGreenKubo.multiTilt D.G D.B D.C p) t
          (F.toL2 D)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [phaseAnnealedTimeResponse_eq_operatorSemigroup D p F ht.le]
    _ = D.expectation (∫ t : ℝ in Set.Ioi 0,
        dampedOrbit (FiniteGreenKubo.multiTilt D.G D.B D.C p) lambda (F.toL2 D) t) := by
      rw [← ContinuousLinearMap.integral_comp_comm]
      · apply integral_congr_ae
        filter_upwards with t
        exact (D.expectation.map_smul_of_tower (Real.exp (-lambda * t)) _).symm
      · exact integrableOn_dampedOrbit_multiTilt_toL2 D p F hlambda
    _ = _ := rfl

/-- On any tilt for which the bounded resolvent is invertible, its Banach
inverse is the just-constructed actual semigroup Laplace vector. -/
lemma ringInverse_multiTilt_boundedOne_eq_laplaceVector (D : StationaryModel)
    (p : Fin 2 → ℝ) {lambda : ℝ} (hlambda : 0 < lambda)
    (hu : IsUnit (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) -
      FiniteGreenKubo.multiTilt D.G D.B D.C p)) :
    Ring.inverse (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) -
      FiniteGreenKubo.multiTilt D.G D.B D.C p) D.one =
      laplaceVector (FiniteGreenKubo.multiTilt D.G D.B D.C p) lambda
        (boundedOne.toL2 D) := by
  let M : D.H →L[ℂ] D.H := algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) -
    FiniteGreenKubo.multiTilt D.G D.B D.C p
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  change M (Ring.inverse M D.one) =
    M (laplaceVector (FiniteGreenKubo.multiTilt D.G D.B D.C p) lambda (boundedOne.toL2 D))
  calc
    M (Ring.inverse M D.one) = D.one := by
      have h := congrArg (fun T : D.H →L[ℂ] D.H => T D.one) (Ring.mul_inverse_cancel M hu)
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using h
    _ = boundedOne.toL2 D := (boundedOne_toL2_eq_one D).symm
    _ = _ := (resolventOperator_laplaceVector_multiTilt_toL2 D p boundedOne hlambda).symm

/-- Local operator-form formula for the exact charged path Laplace response. -/
theorem multiCharacteristic_boundedOne_eq_phaseLaplaceResponse (D : StationaryModel)
    (p : Fin 2 → ℝ) {lambda : ℝ} (hlambda : 0 < lambda)
    (hu : IsUnit (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) -
      FiniteGreenKubo.multiTilt D.G D.B D.C p)) :
    FiniteGreenKubo.multiCharacteristic
      (FiniteGreenKubo.operatorExpectation D.expectation D.one) (lambda : ℂ)
      D.G D.B D.C p = phaseLaplaceResponse D lambda p boundedOne := by
  rw [phaseLaplaceResponse_eq_laplaceVector D p boundedOne hlambda,
    ← ringInverse_multiTilt_boundedOne_eq_laplaceVector D p hlambda hu]
  rfl

end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

/-- Moving the initial point to the origin translates the whole deterministic
walk, with no change of choices. -/
lemma walkState_start_eq_add_walkState_zero (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    walkState start C k = start + walkState 0 C k := by
  induction k with
  | zero => simp
  | succ k ih => rw [walkState_succ, walkState_succ, ih]; abel

lemma displacement_start_eq_displacement_zero (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    displacement start C k = displacement 0 C k := by
  change walkState start C k - start = walkState 0 C k - 0
  rw [walkState_start_eq_add_walkState_zero]
  simp

lemma prefixState_start_eq_add_prefixState_zero (start : Lattice) {a : ℕ}
    (h : (i : Iic a) → Choice) :
    prefixState start h = start + prefixState 0 h := by
  exact walkState_start_eq_add_walkState_zero start (prefixChoices h) (a + 1)

lemma choicePMF_start_eq_translate_zero (ω : Environment) (start : Lattice) :
    choicePMF ω start = choicePMF (translate start ω) 0 := by
  ext c
  change ENNReal.ofReal (currentRate ω start c / 2) =
    ENNReal.ofReal (currentRate (translate start ω) 0 c / 2)
  rw [← currentRate_translate]

lemma choicePMF_translate_at (ω : Environment) (start x : Lattice) :
    choicePMF (translate start ω) x = choicePMF ω (start + x) := by
  ext c
  change ENNReal.ofReal (currentRate (translate start ω) x c / 2) =
    ENNReal.ofReal (currentRate ω (start + x) c / 2)
  rw [currentRate_translate (translate start ω) x c,
    currentRate_translate ω (start + x) c]
  congr 3
  rw [translate_translate, add_comm]

lemma nextChoiceKernel_start_eq_translate_zero (ω : Environment)
    (start : Lattice) (a : ℕ) :
    nextChoiceKernel ω start a = nextChoiceKernel (translate start ω) 0 a := by
  unfold nextChoiceKernel
  congr 1
  funext h
  rw [prefixState_start_eq_add_prefixState_zero]
  exact congrArg PMF.toMeasure (choicePMF_translate_at ω start (prefixState 0 h)).symm

/-- Exact translation covariance of the outgoing trajectory law. -/
theorem skeletonLaw_start_eq_translate_zero (ω : Environment) (start : Lattice) :
    skeletonLaw ω start = skeletonLaw (translate start ω) 0 := by
  unfold skeletonLaw
  rw [choicePMF_start_eq_translate_zero]
  congr 1
  funext a
  exact nextChoiceKernel_start_eq_translate_zero ω start a

lemma jointClockSkeletonLaw_start_eq_translate_zero (ω : Environment)
    (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    jointClockSkeletonLaw ω start t ht =
      jointClockSkeletonLaw (translate start ω) 0 t ht := by
  unfold jointClockSkeletonLaw
  rw [skeletonLaw_start_eq_translate_zero]

/-- Exact translation covariance of the continuous-time displacement law. -/
theorem timeDisplacementLaw_start_eq_translate_zero (ω : Environment)
    (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    timeDisplacementLaw ω start t ht =
      timeDisplacementLaw (translate start ω) 0 t ht := by
  unfold timeDisplacementLaw
  rw [jointClockSkeletonLaw_start_eq_translate_zero]
  congr 1
  funext q
  exact displacement_start_eq_displacement_zero start q.2 q.1

lemma timeCharacteristic_start_eq_translate_zero (ω : Environment)
    (start : Lattice) (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) :
    timeCharacteristic ω start t ht p =
      timeCharacteristic (translate start ω) 0 t ht p := by
  rw [timeCharacteristic_eq_integral_timeDisplacementLaw,
    timeCharacteristic_eq_integral_timeDisplacementLaw,
    timeDisplacementLaw_start_eq_translate_zero]

/-- Annealed second moments are independent of the lattice start. -/
theorem fullPlaneAnnealedSecondMoment_start_eq_zero (D : StationaryModel)
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedSecondMoment D start t =
      fullPlaneAnnealedSecondMoment D 0 t := by
  unfold fullPlaneAnnealedSecondMoment fullPlaneQuenchedSecondMoment
  calc
    (∫ ω, (∫ z, sqNorm z ∂timeDisplacementLaw ω start
        (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) ∂D.π) =
        ∫ ω, (∫ z, sqNorm z ∂timeDisplacementLaw (translate start ω) 0
          (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [timeDisplacementLaw_start_eq_translate_zero]
    _ = _ := MeasurePreserving.integral_comp'
      (f := translateEquiv start) (D.stationary start) (fun ω =>
        ∫ z, sqNorm z ∂timeDisplacementLaw ω 0
          (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t))

end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

lemma measurable_timeCharacteristic_environment (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) :
    Measurable (fun ω => timeCharacteristic ω start t ht p) := by
  simp_rw [timeCharacteristic_eq_poisson_mixture]
  apply Measurable.tsum
  intro k
  have hm : Measurable (fun ω => ∫ C,
      displacementPhase p (displacement start C k) ∂skeletonLaw ω start) := by
    have h := measurable_phaseSkeletonObservable p boundedOne start k
    simpa [phaseSkeletonObservable] using h
  simpa only [Complex.real_smul] using hm.const_mul ((rateTwoPoissonWeight t k : ℝ) : ℂ)

lemma norm_timeCharacteristic_le (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) :
    ‖timeCharacteristic ω start t ht p‖ ≤ 1 := by
  unfold timeCharacteristic
  have h := norm_integral_le_of_norm_le_const
    (μ := jointClockSkeletonLaw ω start t ht) (C := (1 : ℝ))
    (f := fun q => displacementPhase p (displacement start q.2 q.1))
    (ae_of_all _ fun q => (norm_displacementPhase p _).le)
  simpa using h

lemma integral_joint_clock_fst (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ∂jointClockSkeletonLaw ω start t ht) =
      2 * t := by
  calc
    _ = ∫ k : ℕ, (k : ℝ) ∂Po(clockRate t ht) := by
      rw [jointClockSkeletonLaw, integral_prod _ (integrable_clock_fst ω start t ht)]
      simp
    _ = ∑' k : ℕ, (k : ℝ) * rateTwoPoissonWeight t k := by
      rw [ProbabilityTheory.integral_poissonMeasure' (integrable_nat_clock t ht)]
      apply tsum_congr
      intro k
      simp only [coe_clockRate, smul_eq_mul, rateTwoPoissonWeight]
      ring
    _ = 2 * t := tsum_nat_mul_rateTwoPoissonWeight t

lemma integral_joint_clock_fst_sq (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ^ 2 ∂jointClockSkeletonLaw ω start t ht) =
      (2 * t) ^ 2 + 2 * t := by
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
      (jointClockSkeletonLaw ω start t ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_sq_clock t ht).comp_fst (skeletonLaw ω start)
  calc
    _ = ∫ k : ℕ, (k : ℝ) ^ 2 ∂Po(clockRate t ht) := by
      rw [jointClockSkeletonLaw, integral_prod _ hdom]
      simp
    _ = ∑' k : ℕ, (k : ℝ) ^ 2 * rateTwoPoissonWeight t k := by
      rw [ProbabilityTheory.integral_poissonMeasure' (integrable_nat_sq_clock t ht)]
      apply tsum_congr
      intro k
      simp only [coe_clockRate, smul_eq_mul, rateTwoPoissonWeight]
      ring
    _ = (2 * t) ^ 2 + 2 * t := tsum_nat_sq_mul_rateTwoPoissonWeight t

lemma norm_timePhaseFirst_le (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) (i : Axis) :
    ‖timePhaseFirst ω start t ht p i‖ ≤ 2 * t := by
  calc
    ‖timePhaseFirst ω start t ht p i‖ ≤
        ∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ∂jointClockSkeletonLaw ω start t ht := by
      apply norm_integral_le_of_norm_le (integrable_clock_fst ω start t ht)
      filter_upwards with q
      rw [norm_mul, norm_mul, norm_displacementPhase, mul_one,
        Complex.norm_intCast, Complex.norm_I, mul_one]
      exact abs_subordinatedCoordinate_le i start q
    _ = 2 * t := integral_joint_clock_fst ω start t ht

lemma norm_timePhaseSecond_le (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) (i : Axis) :
    ‖timePhaseSecond ω start t ht p i‖ ≤ (2 * t) ^ 2 + 2 * t := by
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
      (jointClockSkeletonLaw ω start t ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_sq_clock t ht).comp_fst (skeletonLaw ω start)
  calc
    ‖timePhaseSecond ω start t ht p i‖ ≤
        ∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ^ 2 ∂jointClockSkeletonLaw ω start t ht := by
      apply norm_integral_le_of_norm_le hdom
      filter_upwards with q
      rw [norm_mul, norm_mul, norm_mul, norm_displacementPhase, mul_one,
        Complex.norm_intCast, Complex.norm_I, mul_one]
      have h := abs_subordinatedCoordinate_le i start q
      simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (2 * t) ^ 2 + 2 * t := integral_joint_clock_fst_sq ω start t ht

lemma measurable_timePhaseFirst_environment (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    Measurable (fun ω => timePhaseFirst ω start t ht (Function.update p i u) i) := by
  let Q : ℝ → Environment → ℂ := fun s ω =>
    timeCharacteristic ω start t ht (Function.update p i s)
  let Q' : Environment → ℂ := fun ω =>
    timePhaseFirst ω start t ht (Function.update p i u) i
  apply measurable_of_hasDerivAt_pointwise Q u Q'
  · intro s
    exact measurable_timeCharacteristic_environment start t ht (Function.update p i s)
  · intro ω
    exact hasDerivAt_timeCharacteristic_update ω start t ht p i u

lemma measurable_timePhaseSecond_environment (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    Measurable (fun ω => timePhaseSecond ω start t ht (Function.update p i u) i) := by
  let Q : ℝ → Environment → ℂ := fun s ω =>
    timePhaseFirst ω start t ht (Function.update p i s) i
  let Q' : Environment → ℂ := fun ω =>
    timePhaseSecond ω start t ht (Function.update p i u) i
  apply measurable_of_hasDerivAt_pointwise Q u Q'
  · intro s
    exact measurable_timePhaseFirst_environment start t ht p i s
  · intro ω
    exact hasDerivAt_timePhaseFirst_update ω start t ht p i u

lemma integrable_timeCharacteristic (D : StationaryModel) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) :
    Integrable (fun ω => timeCharacteristic ω start t ht p) D.π :=
  Integrable.of_bound (measurable_timeCharacteristic_environment start t ht p).aestronglyMeasurable
    1 (ae_of_all _ fun ω => norm_timeCharacteristic_le ω start t ht p)

lemma integrable_timePhaseFirst (D : StationaryModel) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) (i : Axis) :
    Integrable (fun ω => timePhaseFirst ω start t ht p i) D.π := by
  have hu : Function.update p i (p i) = p := by apply Function.update_eq_self
  have hm := measurable_timePhaseFirst_environment start t ht p i (p i)
  rw [hu] at hm
  exact Integrable.of_bound hm.aestronglyMeasurable (2 * t)
    (ae_of_all _ fun ω => norm_timePhaseFirst_le ω start t ht p i)

lemma integrable_timePhaseSecond (D : StationaryModel) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (p : Axis → ℝ) (i : Axis) :
    Integrable (fun ω => timePhaseSecond ω start t ht p i) D.π := by
  have hu : Function.update p i (p i) = p := by apply Function.update_eq_self
  have hm := measurable_timePhaseSecond_environment start t ht p i (p i)
  rw [hu] at hm
  exact Integrable.of_bound hm.aestronglyMeasurable ((2 * t) ^ 2 + 2 * t)
    (ae_of_all _ fun ω => norm_timePhaseSecond_le ω start t ht p i)

end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

/-- First annealed coordinate derivative, extended by zero at negative time. -/
noncomputable def phaseTimeFirst (D : StationaryModel) (p : Axis → ℝ)
    (t : ℝ) (i : Axis) : ℂ :=
  if ht : 0 ≤ t then ∫ ω, timePhaseFirst ω 0 t ht p i ∂D.π else 0

/-- Second annealed coordinate derivative, extended by zero at negative time. -/
noncomputable def phaseTimeSecond (D : StationaryModel) (p : Axis → ℝ)
    (t : ℝ) (i : Axis) : ℂ :=
  if ht : 0 ≤ t then ∫ ω, timePhaseSecond ω 0 t ht p i ∂D.π else 0

lemma norm_phaseTimeFirst_le {t : ℝ} (ht : 0 ≤ t)
    (D : StationaryModel) (p : Axis → ℝ) (i : Axis) :
    ‖phaseTimeFirst D p t i‖ ≤ 2 * t := by
  simp only [phaseTimeFirst, dif_pos ht]
  have h := norm_integral_le_of_norm_le_const (μ := D.π) (C := 2 * t)
    (f := fun ω => timePhaseFirst ω 0 t ht p i)
    (ae_of_all _ fun ω => norm_timePhaseFirst_le ω 0 t ht p i)
  simpa using h

lemma norm_phaseTimeSecond_le {t : ℝ} (ht : 0 ≤ t)
    (D : StationaryModel) (p : Axis → ℝ) (i : Axis) :
    ‖phaseTimeSecond D p t i‖ ≤ (2 * t) ^ 2 + 2 * t := by
  simp only [phaseTimeSecond, dif_pos ht]
  have h := norm_integral_le_of_norm_le_const (μ := D.π) (C := (2 * t) ^ 2 + 2 * t)
    (f := fun ω => timePhaseSecond ω 0 t ht p i)
    (ae_of_all _ fun ω => norm_timePhaseSecond_le ω 0 t ht p i)
  simpa using h

lemma hasDerivAt_phaseResponse_update_of_nonneg (D : StationaryModel)
    (p : Axis → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => phaseAnnealedTimeResponse D
      (Function.update p i s) boundedOne t)
      (phaseTimeFirst D (Function.update p i u) t i) u := by
  let F : ℝ → Environment → ℂ := fun s ω =>
    timeCharacteristic ω 0 t ht (Function.update p i s)
  let F' : ℝ → Environment → ℂ := fun s ω =>
    timePhaseFirst ω 0 t ht (Function.update p i s) i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := D.π) (F := F) (F' := F') (bound := fun _ : Environment => 2 * t)
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  specialize h (by
    filter_upwards with s
    exact (measurable_timeCharacteristic_environment 0 t ht
      (Function.update p i s)).aestronglyMeasurable)
  specialize h (integrable_timeCharacteristic D 0 t ht (Function.update p i u))
  specialize h (integrable_timePhaseFirst D 0 t ht (Function.update p i u) i).1
  specialize h (by
    filter_upwards with ω
    intro s _
    exact norm_timePhaseFirst_le ω 0 t ht (Function.update p i s) i)
  specialize h (integrable_const (2 * t))
  specialize h (by
    filter_upwards with ω
    intro s _
    exact hasDerivAt_timeCharacteristic_update ω 0 t ht p i s)
  simp only [phaseTimeFirst, dif_pos ht]
  have heq : (fun s : ℝ => phaseAnnealedTimeResponse D
      (Function.update p i s) boundedOne t) = fun s => ∫ ω,
      timeCharacteristic ω 0 t ht (Function.update p i s) ∂D.π := by
    funext s
    exact phaseAnnealedTimeResponse_one D (Function.update p i s) ht
  rw [heq]
  exact h.2

lemma hasDerivAt_phaseTimeFirst_update_of_nonneg (D : StationaryModel)
    (p : Axis → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => phaseTimeFirst D (Function.update p i s) t i)
      (phaseTimeSecond D (Function.update p i u) t i) u := by
  simp only [phaseTimeFirst, phaseTimeSecond, dif_pos ht]
  let F : ℝ → Environment → ℂ := fun s ω =>
    timePhaseFirst ω 0 t ht (Function.update p i s) i
  let F' : ℝ → Environment → ℂ := fun s ω =>
    timePhaseSecond ω 0 t ht (Function.update p i s) i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := D.π) (F := F) (F' := F')
    (bound := fun _ : Environment => (2 * t) ^ 2 + 2 * t)
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  specialize h (by
    filter_upwards with s
    exact (measurable_timePhaseFirst_environment 0 t ht p i s).aestronglyMeasurable)
  specialize h (integrable_timePhaseFirst D 0 t ht (Function.update p i u) i)
  specialize h (integrable_timePhaseSecond D 0 t ht (Function.update p i u) i).1
  specialize h (by
    filter_upwards with ω
    intro s _
    exact norm_timePhaseSecond_le ω 0 t ht (Function.update p i s) i)
  specialize h (integrable_const ((2 * t) ^ 2 + 2 * t))
  specialize h (by
    filter_upwards with ω
    intro s _
    exact hasDerivAt_timePhaseFirst_update ω 0 t ht p i s)
  exact h.2

lemma hasDerivAt_phaseResponse_update (D : StationaryModel)
    (p : Axis → ℝ) (t : ℝ) (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => phaseAnnealedTimeResponse D
      (Function.update p i s) boundedOne t)
      (phaseTimeFirst D (Function.update p i u) t i) u := by
  by_cases ht : 0 ≤ t
  · exact hasDerivAt_phaseResponse_update_of_nonneg D p ht i u
  · simp only [phaseAnnealedTimeResponse, phaseTimeFirst, dif_neg ht]
    exact hasDerivAt_const u (0 : ℂ)

lemma hasDerivAt_phaseTimeFirst_update (D : StationaryModel)
    (p : Axis → ℝ) (t : ℝ) (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => phaseTimeFirst D (Function.update p i s) t i)
      (phaseTimeSecond D (Function.update p i u) t i) u := by
  by_cases ht : 0 ≤ t
  · exact hasDerivAt_phaseTimeFirst_update_of_nonneg D p ht i u
  · simp only [phaseTimeFirst, phaseTimeSecond, dif_neg ht]
    exact hasDerivAt_const u (0 : ℂ)

lemma hasDerivAt_deriv_phaseResponse_update (D : StationaryModel)
    (p : Axis → ℝ) (t : ℝ) (i : Axis) (u : ℝ) :
    HasDerivAt (deriv fun s : ℝ => phaseAnnealedTimeResponse D
      (Function.update p i s) boundedOne t)
      (phaseTimeSecond D (Function.update p i u) t i) u := by
  apply (hasDerivAt_phaseTimeFirst_update D p t i u).congr_of_eventuallyEq
  filter_upwards with s
  exact (hasDerivAt_phaseResponse_update D p t i s).deriv

lemma measurable_phaseResponse_time (D : StationaryModel) (p : Axis → ℝ) :
    Measurable (phaseAnnealedTimeResponse D p boundedOne) := by
  let Gp := FiniteGreenKubo.multiTilt D.G D.B D.C p
  have hc : Continuous (fun t : ℝ =>
      D.expectation (operatorSemigroup Gp t (boundedOne.toL2 D))) :=
    D.expectation.continuous.comp (continuous_operatorSemigroup_apply Gp (boundedOne.toL2 D))
  have heq : phaseAnnealedTimeResponse D p boundedOne = fun t : ℝ =>
      if 0 ≤ t then D.expectation (operatorSemigroup Gp t (boundedOne.toL2 D)) else 0 := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [ht, if_pos]
      exact phaseAnnealedTimeResponse_eq_operatorSemigroup D p boundedOne ht
    · simp [phaseAnnealedTimeResponse, ht]
  rw [heq]
  exact Measurable.ite measurableSet_Ici hc.measurable measurable_const

lemma measurable_phaseTimeFirst_time (D : StationaryModel)
    (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    Measurable (fun t => phaseTimeFirst D (Function.update p i u) t i) := by
  let Q : ℝ → ℝ → ℂ := fun s t => phaseAnnealedTimeResponse D
    (Function.update p i s) boundedOne t
  let Q' : ℝ → ℂ := fun t => phaseTimeFirst D (Function.update p i u) t i
  apply measurable_of_hasDerivAt_pointwise Q u Q'
  · intro s
    exact measurable_phaseResponse_time D (Function.update p i s)
  · intro t
    exact hasDerivAt_phaseResponse_update D p t i u

lemma measurable_phaseTimeSecond_time (D : StationaryModel)
    (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    Measurable (fun t => phaseTimeSecond D (Function.update p i u) t i) := by
  let Q : ℝ → ℝ → ℂ := fun s t => phaseTimeFirst D (Function.update p i s) t i
  let Q' : ℝ → ℂ := fun t => phaseTimeSecond D (Function.update p i u) t i
  apply measurable_of_hasDerivAt_pointwise Q u Q'
  · intro s
    exact measurable_phaseTimeFirst_time D p i s
  · intro t
    exact hasDerivAt_phaseTimeFirst_update D p t i u

lemma integrableOn_damped_phaseTimeFirst (D : StationaryModel)
    (p : Axis → ℝ) (i : Axis) (u : ℝ) {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (fun t : ℝ => Real.exp (-lambda * t) •
      phaseTimeFirst D (Function.update p i u) t i) (Set.Ioi 0) := by
  apply (SquareIce.Environment.Torus.integrable_time_exp_mul_linear hlambda).mono'
  · have hexp : AEMeasurable (fun t : ℝ => (Real.exp (-lambda * t) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aemeasurable
    simp only [Complex.real_smul]
    change AEStronglyMeasurable
      ((fun t : ℝ => (Real.exp (-lambda * t) : ℂ)) *
        (fun t => phaseTimeFirst D (Function.update p i u) t i))
      (volume.restrict (Set.Ioi 0))
    exact (hexp.mul (measurable_phaseTimeFirst_time D p i u).aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (norm_phaseTimeFirst_le ht.le D (Function.update p i u) i) (Real.exp_pos _).le

lemma integrableOn_damped_phaseTimeSecond (D : StationaryModel)
    (p : Axis → ℝ) (i : Axis) (u : ℝ) {lambda : ℝ} (hlambda : 0 < lambda) :
    IntegrableOn (fun t : ℝ => Real.exp (-lambda * t) •
      phaseTimeSecond D (Function.update p i u) t i) (Set.Ioi 0) := by
  apply (SquareIce.Environment.Torus.integrable_time_exp_mul_quadratic hlambda).mono'
  · have hexp : AEMeasurable (fun t : ℝ => (Real.exp (-lambda * t) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aemeasurable
    simp only [Complex.real_smul]
    change AEStronglyMeasurable
      ((fun t : ℝ => (Real.exp (-lambda * t) : ℂ)) *
        (fun t => phaseTimeSecond D (Function.update p i u) t i))
      (volume.restrict (Set.Ioi 0))
    exact (hexp.mul (measurable_phaseTimeSecond_time D p i u).aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (norm_phaseTimeSecond_le ht.le D (Function.update p i u) i) (Real.exp_pos _).le

end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

/-- First differentiation under the positive-time Laplace integral. -/
lemma hasDerivAt_phaseLaplaceResponse_update (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => phaseLaplaceResponse D lambda
      (Function.update p i s) boundedOne)
      (∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
        phaseTimeFirst D (Function.update p i u) t i) u := by
  let F : ℝ → ℝ → ℂ := fun s t => Real.exp (-lambda * t) •
    phaseAnnealedTimeResponse D (Function.update p i s) boundedOne t
  let F' : ℝ → ℝ → ℂ := fun s t => Real.exp (-lambda * t) •
    phaseTimeFirst D (Function.update p i s) t i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (F := F) (F' := F')
    (bound := fun t : ℝ => Real.exp (-lambda * t) * (2 * t))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  specialize h (by
    filter_upwards with s
    exact (integrableOn_damped_phaseAnnealedTimeResponse D
      (Function.update p i s) boundedOne hlambda).1)
  specialize h (integrableOn_damped_phaseAnnealedTimeResponse D
    (Function.update p i u) boundedOne hlambda)
  specialize h (integrableOn_damped_phaseTimeFirst D p i u hlambda).1
  specialize h (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro s _
    dsimp [F']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (norm_phaseTimeFirst_le ht.le D (Function.update p i s) i) (Real.exp_pos _).le)
  specialize h (SquareIce.Environment.Torus.integrable_time_exp_mul_linear hlambda)
  specialize h (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro s _
    exact (hasDerivAt_phaseResponse_update D p t i s).const_smul (Real.exp (-lambda * t)))
  exact h.2

/-- Second differentiation under the same Laplace integral. -/
lemma hasDerivAt_laplace_phaseTimeFirst_update (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
      phaseTimeFirst D (Function.update p i s) t i)
      (∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
        phaseTimeSecond D (Function.update p i u) t i) u := by
  let F : ℝ → ℝ → ℂ := fun s t => Real.exp (-lambda * t) •
    phaseTimeFirst D (Function.update p i s) t i
  let F' : ℝ → ℝ → ℂ := fun s t => Real.exp (-lambda * t) •
    phaseTimeSecond D (Function.update p i s) t i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (F := F) (F' := F')
    (bound := fun t : ℝ => Real.exp (-lambda * t) * ((2 * t) ^ 2 + 2 * t))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  specialize h (by
    filter_upwards with s
    exact (integrableOn_damped_phaseTimeFirst D p i s hlambda).1)
  specialize h (integrableOn_damped_phaseTimeFirst D p i u hlambda)
  specialize h (integrableOn_damped_phaseTimeSecond D p i u hlambda).1
  specialize h (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro s _
    dsimp [F']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (norm_phaseTimeSecond_le ht.le D (Function.update p i s) i) (Real.exp_pos _).le)
  specialize h (SquareIce.Environment.Torus.integrable_time_exp_mul_quadratic hlambda)
  specialize h (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro s _
    exact (hasDerivAt_phaseTimeFirst_update D p t i s).const_smul (Real.exp (-lambda * t)))
  exact h.2

lemma hasDerivAt_deriv_phaseLaplaceResponse_update (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    HasDerivAt (deriv fun s : ℝ => phaseLaplaceResponse D lambda
      (Function.update p i s) boundedOne)
      (∫ t in Set.Ioi 0, Real.exp (-lambda * t) •
        phaseTimeSecond D (Function.update p i u) t i) u := by
  apply (hasDerivAt_laplace_phaseTimeFirst_update D hlambda p i u).congr_of_eventuallyEq
  filter_upwards with s
  exact (hasDerivAt_phaseLaplaceResponse_update D hlambda p i s).deriv

/-- The zero-tilt annealed second derivative is the actual real second
moment, before another Laplace integral is taken. -/
lemma sum_neg_phaseTimeSecond_zero (D : StationaryModel) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i : Axis, -phaseTimeSecond D 0 t i) =
      ((fullPlaneAnnealedSecondMoment D 0 t : ℝ) : ℂ) := by
  have hd (ω : Environment) (i : Axis) :
      deriv (deriv fun u : ℝ => timeCharacteristic ω 0 t ht
        (Function.update 0 i u)) 0 = timePhaseSecond ω 0 t ht 0 i := by
    have h := (hasDerivAt_deriv_timeCharacteristic ω 0 t ht (0 : Axis → ℝ) i 0).deriv
    have hu : Function.update (0 : Axis → ℝ) i 0 = 0 := by apply Function.update_eq_self
    rw [hu] at h
    exact h
  have hg (i : Axis) : Integrable (fun ω => timePhaseSecond ω 0 t ht 0 i) D.π :=
    integrable_timePhaseSecond D 0 t ht 0 i
  simp only [phaseTimeSecond, dif_pos ht]
  calc
    (∑ i : Axis, -(∫ ω, timePhaseSecond ω 0 t ht 0 i ∂D.π)) =
        -(∑ i : Axis, ∫ ω, timePhaseSecond ω 0 t ht 0 i ∂D.π) :=
      Finset.sum_neg_distrib _
    _ = -(∫ ω, ∑ i : Axis, timePhaseSecond ω 0 t ht 0 i ∂D.π) := by
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hg i)]
    _ = ∫ ω, -(∑ i : Axis, timePhaseSecond ω 0 t ht 0 i) ∂D.π :=
      (MeasureTheory.integral_neg _).symm
    _ = ∫ ω, ((fullPlaneQuenchedSecondMoment ω 0 t : ℝ) : ℂ) ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      calc
        -(∑ i : Axis, timePhaseSecond ω 0 t ht 0 i) =
            ∑ i : Axis, -timePhaseSecond ω 0 t ht 0 i :=
          (Finset.sum_neg_distrib _).symm
        _ = ∑ i : Axis, -deriv (deriv fun u : ℝ => timeCharacteristic ω 0 t ht
            (Function.update 0 i u)) 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hd]
        _ = ((∫ z, sqNorm z ∂timeDisplacementLaw ω 0 t ht : ℝ) : ℂ) :=
          sum_neg_deriv_deriv_timeCharacteristic_zero ω 0 t ht
        _ = ((fullPlaneQuenchedSecondMoment ω 0 t : ℝ) : ℂ) := by
          simp [fullPlaneQuenchedSecondMoment, TorusWalk.timeCut_of_nonneg ht]
    _ = ((fullPlaneAnnealedSecondMoment D 0 t : ℝ) : ℂ) := integral_ofReal

/-- **Probabilistic full-plane Hessian.** The negative coordinate Laplacian of
the genuine nonzero-tilt path Laplace characteristic is exactly the actual
full-plane second-moment Laplace transform. -/
theorem sum_neg_deriv_deriv_phaseLaplaceResponse_zero (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑ i : Axis, -deriv (deriv fun u : ℝ => phaseLaplaceResponse D lambda
      (Function.update 0 i u) boundedOne) 0) =
      ((secondMomentLaplace (fullPlaneAnnealedSecondMoment D 0) lambda : ℝ) : ℂ) := by
  have hderiv (i : Axis) :
      deriv (deriv fun u : ℝ => phaseLaplaceResponse D lambda
        (Function.update 0 i u) boundedOne) 0 =
        ∫ t in Set.Ioi 0, Real.exp (-lambda * t) • phaseTimeSecond D 0 t i := by
    have h := (hasDerivAt_deriv_phaseLaplaceResponse_update D hlambda
      (0 : Axis → ℝ) i 0).deriv
    have hu : Function.update (0 : Axis → ℝ) i 0 = 0 := by apply Function.update_eq_self
    rw [hu] at h
    exact h
  let g : Axis → ℝ → ℂ := fun i t =>
    Real.exp (-lambda * t) • phaseTimeSecond D 0 t i
  have hg : ∀ i ∈ (Finset.univ : Finset Axis),
      Integrable (g i) (volume.restrict (Set.Ioi 0)) := by
    intro i _
    have hu : Function.update (0 : Axis → ℝ) i 0 = 0 := by apply Function.update_eq_self
    change IntegrableOn (fun t => Real.exp (-lambda * t) • phaseTimeSecond D 0 t i) (Set.Ioi 0)
    have hi := integrableOn_damped_phaseTimeSecond D (0 : Axis → ℝ) i 0 hlambda
    rw [hu] at hi
    exact hi
  simp_rw [hderiv]
  change (∑ i : Axis, -(∫ t in Set.Ioi 0, g i t)) = _
  calc
    _ = -(∑ i : Axis, ∫ t in Set.Ioi 0, g i t) := Finset.sum_neg_distrib _
    _ = -(∫ t in Set.Ioi 0, ∑ i : Axis, g i t) := by
      rw [MeasureTheory.integral_finsetSum Finset.univ hg]
    _ = ∫ t in Set.Ioi 0, -(∑ i : Axis, g i t) :=
      (MeasureTheory.integral_neg _).symm
    _ = ∫ t in Set.Ioi 0, ((Real.exp (-lambda * t) *
        fullPlaneAnnealedSecondMoment D 0 t : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      calc
        -(∑ i : Axis, g i t) = (Real.exp (-lambda * t) : ℂ) *
            (∑ i : Axis, -phaseTimeSecond D 0 t i) := by
          dsimp [g]
          rw [Finset.mul_sum]
          simp only [mul_neg, ← Finset.sum_neg_distrib, Complex.real_smul]
        _ = (Real.exp (-lambda * t) : ℂ) *
            ((fullPlaneAnnealedSecondMoment D 0 t : ℝ) : ℂ) := by
          rw [sum_neg_phaseTimeSecond_zero D ht.le]
        _ = ((Real.exp (-lambda * t) * fullPlaneAnnealedSecondMoment D 0 t : ℝ) : ℂ) := by
          push_cast
          rfl
    _ = ((secondMomentLaplace (fullPlaneAnnealedSecondMoment D 0) lambda : ℝ) : ℂ) := by
      unfold secondMomentLaplace
      exact integral_ofReal

end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment.Torus

/-- Invertibility at zero tilt persists on a neighborhood. This is the only
invertibility input to the Hessian comparison; nonzero-tilt global coercivity
is neither needed nor asserted. -/
lemma eventually_isUnit_multiTilt_update (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit
      (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) -
        FiniteGreenKubo.multiTilt D.G D.B D.C (Function.update 0 i t)) := by
  let a : ℝ → (D.H →L[ℂ] D.H) := fun t =>
    algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) -
      FiniteGreenKubo.multiTilt D.G D.B D.C (Function.update 0 i t)
  have htilt : HasDerivAt
      (fun t : ℝ => FiniteGreenKubo.multiTilt D.G D.B D.C (Function.update 0 i t))
      (FiniteGreenKubo.tiltVelocity (D.B i) (D.C i) 0) 0 := by
    have heq : (fun t : ℝ => FiniteGreenKubo.multiTilt D.G D.B D.C
        (Function.update 0 i t)) = FiniteGreenKubo.tilt D.G (D.B i) (D.C i) := by
      funext t
      exact FiniteGreenKubo.multiTilt_update_zero D.G D.B D.C i t
    rw [heq]
    exact FiniteGreenKubo.hasDerivAt_tilt D.G (D.B i) (D.C i) 0
  have ha : ContinuousAt a 0 := by
    exact continuousAt_const.sub htilt.continuousAt
  have hu0 : IsUnit (a 0) := by
    dsimp [a]
    have hu : Function.update (0 : Axis → ℝ) i 0 = 0 := by apply Function.update_eq_self
    rw [hu, FiniteGreenKubo.multiTilt_zero]
    exact D.isUnit_lambda_sub_G hlambda
  exact ha.preimage_mem_nhds (Units.isOpen.mem_nhds hu0)

lemma multiCharacteristic_update_eventually_phaseLaplace (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    (fun t : ℝ => FiniteGreenKubo.multiCharacteristic
      (FiniteGreenKubo.operatorExpectation D.expectation D.one) (lambda : ℂ)
      D.G D.B D.C (Function.update 0 i t)) =ᶠ[𝓝 0]
    (fun t : ℝ => phaseLaplaceResponse D lambda (Function.update 0 i t) boundedOne) := by
  filter_upwards [eventually_isUnit_multiTilt_update D hlambda i] with t ht
  exact multiCharacteristic_boundedOne_eq_phaseLaplaceResponse D
    (Function.update 0 i t) hlambda ht

lemma neg_deriv_deriv_multiCharacteristic_eq_path (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (i : Axis) :
    -deriv (deriv fun t : ℝ => FiniteGreenKubo.multiCharacteristic
      (FiniteGreenKubo.operatorExpectation D.expectation D.one) (lambda : ℂ)
      D.G D.B D.C (Function.update 0 i t)) 0 =
    -deriv (deriv fun t : ℝ => phaseLaplaceResponse D lambda
      (Function.update 0 i t) boundedOne) 0 := by
  exact congrArg Neg.neg
    (multiCharacteristic_update_eventually_phaseLaplace D hlambda i).deriv.deriv_eq

/-- The actual path/resolvent Laplace--Green--Kubo identity at the origin. -/
theorem fullPlaneLaplaceGreenKuboIdentity_origin (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    ((lambda ^ 2 * secondMomentLaplace
      (fullPlaneAnnealedSecondMoment D 0) lambda : ℝ) : ℂ) =
    (lambda : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one)
        (lambda : ℂ) D.G D.B D.C (Function.update 0 i t)) 0) := by
  have hsum : (∑ i : Axis, -deriv (deriv fun t : ℝ =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one) (lambda : ℂ)
        D.G D.B D.C (Function.update 0 i t)) 0) =
      ((secondMomentLaplace (fullPlaneAnnealedSecondMoment D 0) lambda : ℝ) : ℂ) := by
    calc
      _ = ∑ i : Axis, -deriv (deriv fun t : ℝ => phaseLaplaceResponse D lambda
          (Function.update 0 i t) boundedOne) 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact neg_deriv_deriv_multiCharacteristic_eq_path D hlambda i
      _ = _ := sum_neg_deriv_deriv_phaseLaplaceResponse_zero D hlambda
  calc
    ((lambda ^ 2 * secondMomentLaplace
      (fullPlaneAnnealedSecondMoment D 0) lambda : ℝ) : ℂ) =
        (lambda : ℂ) ^ 2 *
          ((secondMomentLaplace (fullPlaneAnnealedSecondMoment D 0) lambda : ℝ) : ℂ) := by
      push_cast
      rfl
    _ = _ := by rw [hsum]

/-- **The named remaining path/Green--Kubo bridge, for every lattice start.**
This closes only `FullPlaneLaplaceGreenKuboIdentity`; it does not prove the
independent small-mass response bounds or the final main moment statement. -/
theorem fullPlaneLaplaceGreenKuboIdentity_proved (D : StationaryModel)
    (start : Lattice) : FullPlaneLaplaceGreenKuboIdentity D start := by
  intro lambda hlambda
  have hN : fullPlaneAnnealedSecondMoment D start =
      fullPlaneAnnealedSecondMoment D 0 := by
    funext t
    exact fullPlaneAnnealedSecondMoment_start_eq_zero D start t
  rw [hN]
  exact fullPlaneLaplaceGreenKuboIdentity_origin D hlambda

/-- The assembly's scaled-trace identity now has no unproved bridge premise. -/
theorem fullPlane_scaledLaplace_eq_massiveResponse_trace_actual
    (D : StationaryModel) (start : Lattice) {lambda : ℝ} (hlambda : 0 < lambda) :
    lambda ^ 2 * secondMomentLaplace
        (fullPlaneAnnealedSecondMoment D start) lambda =
      2 + ∑ i : Axis, D.massiveResponse hlambda (D.phi i) :=
  fullPlane_scaledLaplace_eq_massiveResponse_trace D start
    (fullPlaneLaplaceGreenKuboIdentity_proved D start) hlambda

end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.phaseAnnealedTimeResponse_eq_operatorSemigroup
#print axioms SquareIce.FullPlaneWalk.phaseLaplaceResponse_eq_laplaceVector
#print axioms SquareIce.FullPlaneWalk.timeDisplacementLaw_start_eq_translate_zero
#print axioms SquareIce.FullPlaneWalk.fullPlaneAnnealedSecondMoment_start_eq_zero
#print axioms SquareIce.FullPlaneWalk.sum_neg_deriv_deriv_phaseLaplaceResponse_zero
#print axioms SquareIce.FullPlaneWalk.fullPlaneLaplaceGreenKuboIdentity_origin
#print axioms SquareIce.FullPlaneWalk.fullPlaneLaplaceGreenKuboIdentity_proved
#print axioms SquareIce.FullPlaneWalk.fullPlane_scaledLaplace_eq_massiveResponse_trace_actual
