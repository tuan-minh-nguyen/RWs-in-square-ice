import SquareIce.Probability.FullPlaneFiniteJoint
import SquareIce.Probability.FullPlaneStationaryResponse
import SquareIce.Analysis.FinitePoisson

/-!
# All-order outgoing-skeleton iterates on the full plane

This module identifies the exact `k`-step expectations of the constructed
Ionescu--Tulcea outgoing walk with iterates of the scalar uniformized kernel.
No semigroup statement is made at this stage.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- A genuinely measurable bounded complex observable, with no finiteness or
cylinder requirement beyond measurability of the displayed function. -/
structure BoundedObservable where
  toFun : Environment → ℂ
  measurable : Measurable toFun
  bound : ℝ
  norm_le : ∀ ω, ‖toFun ω‖ ≤ bound

namespace BoundedObservable

/-- A bounded cylinder observable is in particular bounded and measurable. -/
def ofCylinder (F : BoundedCylinder) : BoundedObservable where
  toFun := F.toFun
  measurable := F.cylinder.measurable
  bound := F.bound
  norm_le := F.norm_le

/-- Inclusion into the complete `L²` space of any stationary model. -/
noncomputable def toL2 (D : StationaryModel) (F : BoundedObservable) : D.H :=
  D.boundedLp 2 F.measurable F.bound F.norm_le

lemma coeFn_toL2 (D : StationaryModel) (F : BoundedObservable) :
    F.toL2 D =ᵐ[D.π] F.toFun :=
  D.coeFn_boundedLp 2 F.measurable F.bound F.norm_le

lemma norm_toL2_le (D : StationaryModel) (F : BoundedObservable) :
    ‖F.toL2 D‖ ≤ F.bound := by
  letI : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  have hb : 0 ≤ F.bound := (norm_nonneg (F.toFun (Classical.choice inferInstance))).trans
    (F.norm_le _)
  have he : eLpNorm F.toFun 2 D.π ≤ ENNReal.ofReal F.bound := by
    simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := D.π)
      (ae_of_all _ F.norm_le)
  rw [toL2, StationaryModel.boundedLp, Lp.norm_toLp]
  exact (ENNReal.toReal_mono (by simp) he).trans_eq (ENNReal.toReal_ofReal hb)

end BoundedObservable

/-- The actual outgoing-rate kernel on functions, with total rate normalized
by two exactly as in the constructed Ionescu--Tulcea skeleton. -/
noncomputable def uniformizedObservable (F : BoundedObservable) :
    BoundedObservable where
  toFun ω := ∑ c : Choice,
    (((currentRate ω 0 c / 2 : ℝ) : ℂ) * F.toFun (translate (spatialJump c) ω))
  measurable := by
    apply Finset.measurable_sum
    intro c _
    exact ((Complex.measurable_ofReal.comp
      ((measurable_currentRate 0 c).div_const 2)).mul
      (F.measurable.comp (measurable_translate (spatialJump c))))
  bound := F.bound
  norm_le ω := by
    have hbound : F.bound ≥ 0 := (norm_nonneg _).trans (F.norm_le ω)
    calc
      ‖∑ c : Choice, (((currentRate ω 0 c / 2 : ℝ) : ℂ) *
          F.toFun (translate (spatialJump c) ω))‖ ≤
          ∑ c : Choice, ‖((currentRate ω 0 c / 2 : ℝ) : ℂ) *
            F.toFun (translate (spatialJump c) ω)‖ := norm_sum_le _ _
      _ ≤ ∑ c : Choice, (currentRate ω 0 c / 2) * F.bound := by
        apply Finset.sum_le_sum
        intro c _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (currentRate_nonneg ω 0 c) (by norm_num))]
        exact mul_le_mul_of_nonneg_left (F.norm_le _)
          (div_nonneg (currentRate_nonneg ω 0 c) (by norm_num))
      _ = F.bound := by rw [← Finset.sum_mul, currentRate_half_sum, one_mul]

/-- Exact expectation of an observable of the environment seen after `k`
outgoing choices. -/
noncomputable def skeletonObservable (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (k : ℕ) : ℂ :=
  ∫ C, F.toFun (environmentSeen ω start C k) ∂skeletonLaw ω start

lemma integrable_skeletonObservable (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (k : ℕ) :
    Integrable (fun C => F.toFun (environmentSeen ω start C k))
      (skeletonLaw ω start) := by
  exact Integrable.of_bound
    (F.measurable.comp (measurable_environmentSeen ω start k)).aestronglyMeasurable
    F.bound (ae_of_all _ fun C => F.norm_le _)

lemma skeletonObservable_zero (F : BoundedObservable) (ω : Environment)
    (start : Lattice) :
    skeletonObservable F ω start 0 = F.toFun (translate start ω) := by
  simp [skeletonObservable, environmentSeen]

/-- The first skeleton expectation is exactly the scalar outgoing kernel. -/
lemma skeletonObservable_one (F : BoundedObservable) (ω : Environment)
    (start : Lattice) :
    skeletonObservable F ω start 1 = (uniformizedObservable F).toFun (translate start ω) := by
  have heq : (fun C : ℕ → Choice => F.toFun (environmentSeen ω start C 1)) =
      fun C => F.toFun (translate (start + spatialJump (C 0)) ω) := rfl
  unfold skeletonObservable
  rw [heq]
  calc
    (∫ C : ℕ → Choice, F.toFun (translate (start + spatialJump (C 0)) ω)
        ∂skeletonLaw ω start) =
        ∫ c, F.toFun (translate (start + spatialJump c) ω) ∂
          (skeletonLaw ω start).map (fun C => C 0) := by
      symm
      apply integral_map (measurable_pi_apply 0).aemeasurable
      exact (measurable_of_finite _).aestronglyMeasurable
    _ = ∫ c, F.toFun (translate (start + spatialJump c) ω) ∂
          (choicePMF ω start).toMeasure := by rw [skeletonLaw_map_zero]
    _ = _ := by
      rw [PMF.integral_eq_sum]
      change (∑ c : Choice, ((choicePMF ω start) c).toReal •
        F.toFun (translate (start + spatialJump c) ω)) = ∑ c : Choice,
        (((currentRate (translate start ω) 0 c / 2 : ℝ) : ℂ) *
          F.toFun (translate (spatialJump c) (translate start ω)))
      apply Finset.sum_congr rfl
      intro c _
      simp only [choicePMF_apply]
      rw [ENNReal.toReal_ofReal
        (div_nonneg (currentRate_nonneg ω start c) (by norm_num)),
        RCLike.real_smul_eq_coe_mul]
      change ((currentRate ω start c / 2 : ℝ) : ℂ) *
        F.toFun (translate (start + spatialJump c) ω) = _
      rw [← currentRate_translate]
      rw [translate_translate]
      congr 3
      exact add_comm _ _

/-- Last-choice summand after a prescribed `Iic a` prefix. -/
noncomputable def nextObservableSummand (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {a : ℕ} (h : (i : Iic a) → Choice) (c : Choice) : ℂ :=
  F.toFun (translate (prefixState start h + spatialJump c) ω)

lemma nextObservableSummand_integral (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {a : ℕ} (h : (i : Iic a) → Choice) :
    ∫ c, nextObservableSummand F ω start h c ∂nextChoiceKernel ω start a h =
      (uniformizedObservable F).toFun (translate (prefixState start h) ω) := by
  change ∫ c, nextObservableSummand F ω start h c ∂
    (choicePMF ω (prefixState start h)).toMeasure = _
  rw [PMF.integral_eq_sum]
  change (∑ c : Choice, ((choicePMF ω (prefixState start h)) c).toReal •
    nextObservableSummand F ω start h c) = ∑ c : Choice,
    (((currentRate (translate (prefixState start h) ω) 0 c / 2 : ℝ) : ℂ) *
      F.toFun (translate (spatialJump c) (translate (prefixState start h) ω)))
  apply Finset.sum_congr rfl
  intro c _
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal
    (div_nonneg (currentRate_nonneg ω (prefixState start h) c) (by norm_num)),
    RCLike.real_smul_eq_coe_mul]
  change ((currentRate ω (prefixState start h) c / 2 : ℝ) : ℂ) *
    nextObservableSummand F ω start h c = _
  rw [← currentRate_translate]
  simp only [nextObservableSummand]
  rw [translate_translate]
  congr 3
  exact add_comm _ _

lemma walkState_prefixChoices_of_le (start : Lattice) (C : ℕ → Choice)
    {a m : ℕ} (hm : m ≤ a + 1) :
    walkState start C m = walkState start (prefixChoices (frestrictLe a C)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [walkState_succ, walkState_succ, ih (by omega)]
      have hma : m ≤ a := by omega
      have hchoice : prefixChoices (frestrictLe a C) m = C m := by
        simp [prefixChoices, frestrictLe_apply, hma]
      rw [hchoice]

lemma walkState_eq_prefixState (start : Lattice) (C : ℕ → Choice) (a : ℕ) :
    walkState start C (a + 1) = prefixState start (frestrictLe a C) := by
  exact walkState_prefixChoices_of_le start C le_rfl

lemma integrable_nextObservableSummand_ofFinite (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (ν : Measure (((i : Iic a) → Choice) × Choice)) [IsFiniteMeasure ν] :
    Integrable (fun z : ((i : Iic a) → Choice) × Choice =>
      nextObservableSummand F ω start z.1 z.2) ν := by
  apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable F.bound
  filter_upwards with z
  exact F.norm_le _

/-- Markov recursion obtained by conditioning on the last outgoing choice in
the actual trajectory law. -/
lemma skeletonObservable_succ_succ (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (a : ℕ) :
    skeletonObservable F ω start (a + 2) =
      skeletonObservable (uniformizedObservable F) ω start (a + 1) := by
  let μ := skeletonLaw ω start
  let κ := nextChoiceKernel ω start
  let H : ((i : Iic a) → Choice) × Choice → ℂ := fun z =>
    nextObservableSummand F ω start z.1 z.2
  let pair : (ℕ → Choice) → ((i : Iic a) → Choice) × Choice := fun C =>
    (frestrictLe a C, C (a + 1))
  have hpair (C : ℕ → Choice) : H (pair C) =
      F.toFun (environmentSeen ω start C (a + 2)) := by
    dsimp [H, pair, nextObservableSummand, environmentSeen]
    rw [← walkState_eq_prefixState start C a]
    rfl
  letI : IsProbabilityMeasure (μ.map pair) :=
    Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable pair μ)
  calc
    skeletonObservable F ω start (a + 2) = ∫ C, H (pair C) ∂μ := by
      unfold skeletonObservable
      apply integral_congr_ae
      filter_upwards with C
      exact (hpair C).symm
    _ = ∫ z, H z ∂μ.map pair := by
      symm
      apply integral_map (by fun_prop : AEMeasurable pair μ)
      exact (integrable_nextObservableSummand_ofFinite F ω start (μ.map pair)).1
    _ = ∫ z, H z ∂(μ.map (frestrictLe a) ⊗ₘ κ a) := by
      dsimp [μ, κ, pair, skeletonLaw]
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    _ = ∫ h, ∫ c, nextObservableSummand F ω start h c ∂κ a h
          ∂μ.map (frestrictLe a) := by
      apply MeasureTheory.Measure.integral_compProd
      letI : IsProbabilityMeasure (μ.map (frestrictLe a)) :=
        Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable (frestrictLe a) μ)
      exact integrable_nextObservableSummand_ofFinite F ω start
        (μ.map (frestrictLe a) ⊗ₘ κ a)
    _ = ∫ h, (uniformizedObservable F).toFun (translate (prefixState start h) ω)
          ∂μ.map (frestrictLe a) := by
      apply integral_congr_ae
      filter_upwards with h
      exact nextObservableSummand_integral F ω start h
    _ = ∫ C, (uniformizedObservable F).toFun
          (translate (prefixState start (frestrictLe a C)) ω) ∂μ := by
      rw [integral_map (by fun_prop : AEMeasurable (frestrictLe a) μ)]
      exact (measurable_of_finite _).aestronglyMeasurable
    _ = skeletonObservable (uniformizedObservable F) ω start (a + 1) := by
      unfold skeletonObservable
      apply integral_congr_ae
      filter_upwards with C
      rw [← walkState_eq_prefixState start C a]
      rfl

/-- Iteration of the actual scalar outgoing kernel. -/
def observableIterate (F : BoundedObservable) : ℕ → BoundedObservable
  | 0 => F
  | k + 1 => observableIterate (uniformizedObservable F) k

@[simp] lemma observableIterate_zero (F : BoundedObservable) :
    observableIterate F 0 = F := rfl

@[simp] lemma observableIterate_succ (F : BoundedObservable) (k : ℕ) :
    observableIterate F (k + 1) = observableIterate (uniformizedObservable F) k := rfl

@[simp] lemma observableIterate_bound (F : BoundedObservable) (k : ℕ) :
    (observableIterate F k).bound = F.bound := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => exact ih (uniformizedObservable F)

/-- **All-order skeleton/kernel identity.** Every finite skeleton expectation
is the corresponding iterate of the outgoing-rate kernel, evaluated on the
translated starting environment. -/
theorem skeletonObservable_eq_observableIterate (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    skeletonObservable F ω start k = (observableIterate F k).toFun (translate start ω) := by
  induction k generalizing F with
  | zero => exact skeletonObservable_zero F ω start
  | succ k ih =>
    cases k with
    | zero => exact skeletonObservable_one F ω start
    | succ a =>
      calc
        skeletonObservable F ω start (a + 2) =
            skeletonObservable (uniformizedObservable F) ω start (a + 1) :=
          skeletonObservable_succ_succ F ω start a
        _ = (observableIterate (uniformizedObservable F) (a + 1)).toFun
            (translate start ω) := ih (uniformizedObservable F)
        _ = (observableIterate F (a + 2)).toFun (translate start ω) := rfl

end
end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Choice form of the complex environment generator. -/
lemma complexEnvironmentGenerator_eq_choices (F : BoundedObservable) (ω : Environment) :
    complexEnvironmentGenerator F.toFun ω = ∑ c : Choice,
      (currentRate ω 0 c : ℂ) *
        (F.toFun (translate (spatialJump c) ω) - F.toFun ω) := by
  rw [complexEnvironmentGenerator, Fintype.sum_prod_type]
  have hzero (i : Axis) : (0 : Lattice) - step i = -step i := by simp
  simp [currentRate, currentForwardRate, currentBackwardRate, spatialJump,
    forwardRate, backwardRate, hzero, Fintype.sum_bool]

/-- Pointwise form of `T0 = F + G F / 2` for the scalar kernel. -/
lemma uniformizedObservable_toFun_eq (F : BoundedObservable) (ω : Environment) :
    (uniformizedObservable F).toFun ω =
      F.toFun ω + complexEnvironmentGenerator F.toFun ω / 2 := by
  have hdiff : complexEnvironmentGenerator F.toFun ω =
      (∑ c : Choice, (currentRate ω 0 c : ℂ) *
        F.toFun (translate (spatialJump c) ω)) - 2 * F.toFun ω := by
    rw [complexEnvironmentGenerator_eq_choices]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hrate : (∑ c : Choice, (currentRate ω 0 c : ℂ)) = 2 := by
      exact_mod_cast currentRate_sum ω 0
    rw [hrate]
  rw [hdiff]
  change (∑ c : Choice, (((currentRate ω 0 c / 2 : ℝ) : ℂ) *
      F.toFun (translate (spatialJump c) ω))) = _
  calc
    _ = (1 / 2 : ℂ) * ∑ c : Choice, (currentRate ω 0 c : ℂ) *
        F.toFun (translate (spatialJump c) ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      push_cast
      ring
    _ = F.toFun ω + (((∑ c : Choice, (currentRate ω 0 c : ℂ) *
        F.toFun (translate (spatialJump c) ω)) - 2 * F.toFun ω) / 2) := by ring

end
end SquareIce.FullPlaneWalk

namespace SquareIce.InfiniteVolume.StationaryModel

noncomputable section

open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- The actual outgoing-rate kernel on the complete bounded-observable Hilbert
space.  It is not an abstract input: `G` is the arrow-rate generator. -/
noncomputable def outgoingT0 : D.H →L[ℂ] D.H :=
  ContinuousLinearMap.id ℂ D.H + (2 : ℂ)⁻¹ • D.G

/-- Uniformizing `T0` at total rate two gives back exactly the actual
continuous-time generator `G`. -/
lemma uniformizedGenerator_outgoingT0 :
    SquareIce.Analysis.FinitePoisson.uniformizedGenerator D.outgoingT0 = D.G := by
  unfold SquareIce.Analysis.FinitePoisson.uniformizedGenerator outgoingT0
  module

lemma coeFn_G_boundedObservable (F : BoundedObservable) :
    D.G (F.toL2 D) =ᵐ[D.π] complexEnvironmentGenerator F.toFun := by
  filter_upwards [D.coeFn_G (F.toL2 D), F.coeFn_toL2 D,
    D.ae_translate (step 0) (F.coeFn_toL2 D),
    D.ae_translate (-step 0) (F.coeFn_toL2 D),
    D.ae_translate (step 1) (F.coeFn_toL2 D),
    D.ae_translate (-step 1) (F.coeFn_toL2 D)]
      with ω hG hF hp0 hn0 hp1 hn1
  rw [hG]
  simp only [complexEnvironmentGenerator, Fin.sum_univ_two]
  rw [hp0, hn0, hp1, hn1, hF]

/-- The bounded Hilbert operator acts on the chosen representative by the
actual outgoing scalar kernel. -/
lemma outgoingT0_toL2 (F : BoundedObservable) :
    D.outgoingT0 (F.toL2 D) = (uniformizedObservable F).toL2 D := by
  apply Lp.ext
  filter_upwards [D.coeFn_G_boundedObservable F, F.coeFn_toL2 D,
    (uniformizedObservable F).coeFn_toL2 D,
    Lp.coeFn_add (F.toL2 D) (((2 : ℂ)⁻¹ • D.G) (F.toL2 D)),
    Lp.coeFn_smul ((2 : ℂ)⁻¹) (D.G (F.toL2 D))]
      with ω hG hF hU hadd hsmul
  change D.outgoingT0 (F.toL2 D) ω = (uniformizedObservable F).toL2 D ω
  rw [hU]
  change ((F.toL2 D + ((2 : ℂ)⁻¹ • D.G) (F.toL2 D) : D.H)) ω = _
  rw [hadd]
  simp only [Pi.add_apply, ContinuousLinearMap.smul_apply]
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hG, hF, uniformizedObservable_toFun_eq]
  ring

/-- Powers of the genuine Hilbert operator are precisely the scalar outgoing
iterates on bounded measurable observables. -/
theorem outgoingT0_pow_toL2 (F : BoundedObservable) (k : ℕ) :
    (D.outgoingT0 ^ k) (F.toL2 D) = (observableIterate F k).toL2 D := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, D.outgoingT0_toL2 F, ih]
      rfl

/-- Almost-everywhere all-order operator/skeleton identification at the
origin. -/
theorem outgoingT0_pow_eq_skeletonObservable (F : BoundedObservable) (k : ℕ) :
    (D.outgoingT0 ^ k) (F.toL2 D) =ᵐ[D.π]
      fun ω => skeletonObservable F ω 0 k := by
  rw [D.outgoingT0_pow_toL2 F k]
  filter_upwards [(observableIterate F k).coeFn_toL2 D] with ω hω
  rw [hω, skeletonObservable_eq_observableIterate, translate_zero]

/-- Exact annealed finite-horizon response for every bounded measurable
observable. -/
theorem annealed_skeletonObservable_eq_expectation (F : BoundedObservable)
    (k : ℕ) :
    (∫ ω, skeletonObservable F ω 0 k ∂D.π) =
      D.expectation ((D.outgoingT0 ^ k) (F.toL2 D)) := by
  rw [D.expectation_apply]
  exact integral_congr_ae (D.outgoingT0_pow_eq_skeletonObservable F k).symm

end
end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.FinitePoisson

/-- The genuine continuous-time semigroup generated by `G` is the rate-two
Poisson mixture of powers of its actual outgoing operator `T0`. -/
theorem poissonOrbit_outgoingT0_eq_operatorSemigroup (D : StationaryModel)
    (t : ℝ) (v : D.H) :
    poissonOrbit D.outgoingT0 t v = operatorSemigroup D.G t v := by
  rw [poissonOrbit_eq_operatorSemigroup, D.uniformizedGenerator_outgoingT0]

/-- Quenched time law as the exact Poisson mixture of the outgoing scalar
iterates. -/
theorem integral_timeEnvironmentLaw_eq_poisson_observableIterate
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ η, F.toFun η ∂timeEnvironmentLaw ω start t ht) =
      ∑' k : ℕ, rateTwoPoissonWeight t k •
        (observableIterate F k).toFun (translate start ω) := by
  rw [integral_timeEnvironmentLaw ω start t ht F.toFun
    (integrable_bounded_timeEnvironmentLaw ω start t ht F.toFun
      F.measurable.stronglyMeasurable F.bound F.norm_le)]
  apply tsum_congr
  intro k
  rw [← skeletonObservable_eq_observableIterate F ω start k]
  rfl

lemma measurable_environmentSeen_joint (start : Lattice) (k : ℕ) :
    Measurable (fun q : Environment × (ℕ → Choice) =>
      environmentSeen q.1 start q.2 k) := by
  apply measurable_toEnvironment
  intro i x
  simp only [environmentSeen, arrow_translate]
  exact (measurable_from_prod_countable_left
    (f := fun q : Environment × Lattice => arrow i q.1 (x + q.2))
    (fun z : Lattice => measurable_arrow i (x + z))).comp
      (measurable_fst.prodMk ((measurable_walkState start k).comp measurable_snd))

/-- Genuine measurability in the starting environment, obtained by integrating
against the proved measurable skeleton kernel. -/
lemma measurable_skeletonObservable (F : BoundedObservable) (start : Lattice) (k : ℕ) :
    Measurable (fun ω => skeletonObservable F ω start k) := by
  let f : Environment → (ℕ → Choice) → ℂ := fun ω C =>
    F.toFun (environmentSeen ω start C k)
  have hf : StronglyMeasurable (Function.uncurry f) :=
    (F.measurable.comp (measurable_environmentSeen_joint start k)).stronglyMeasurable
  have h := hf.integral_kernel_prod_right (κ := skeletonKernel start)
  exact h.measurable

lemma norm_skeletonObservable_le (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (k : ℕ) : ‖skeletonObservable F ω start k‖ ≤ F.bound := by
  have h := norm_integral_le_of_norm_le_const
    (μ := skeletonLaw ω start) (C := F.bound)
    (f := fun C => F.toFun (environmentSeen ω start C k))
    (ae_of_all _ fun C => F.norm_le _)
  simpa [skeletonObservable] using h

/-- **Exact annealed continuous-time response.** The actual outgoing
clock/skeleton law is the rate-two Poisson mixture of powers of the genuine
bounded Hilbert operator `T0 = I + G/2`.  No contraction or invertibility
assumption is used. -/
theorem annealed_timeEnvironmentLaw_eq_poisson_expectation_pow
    (D : StationaryModel) (F : BoundedObservable) (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, (∫ η, F.toFun η ∂timeEnvironmentLaw ω 0 t ht) ∂D.π) =
      ∑' k : ℕ, rateTwoPoissonWeight t k •
        D.expectation ((D.outgoingT0 ^ k) (F.toL2 D)) := by
  have hskel (k : ℕ) : Integrable (fun ω => skeletonObservable F ω 0 k) D.π :=
    Integrable.of_bound (measurable_skeletonObservable F 0 k).aestronglyMeasurable
      F.bound (ae_of_all _ fun ω => norm_skeletonObservable_le F ω 0 k)
  have hFi (k : ℕ) : Integrable
      (fun ω => rateTwoPoissonWeight t k • skeletonObservable F ω 0 k) D.π := by
    have h := Integrable.smul (rateTwoPoissonWeight t k) (hskel k)
    refine h.congr (ae_of_all _ fun ω => ?_)
    exact Pi.smul_apply (rateTwoPoissonWeight t k) (fun ω => skeletonObservable F ω 0 k) ω
  have hnorm_bound (k : ℕ) (ω : Environment) :
      ‖rateTwoPoissonWeight t k • skeletonObservable F ω 0 k‖ ≤
        rateTwoPoissonWeight t k * F.bound := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    exact mul_le_mul_of_nonneg_left (norm_skeletonObservable_le F ω 0 k)
      (rateTwoPoissonWeight_nonneg ht k)
  have hint_norm_bound (k : ℕ) :
      (∫ ω, ‖rateTwoPoissonWeight t k • skeletonObservable F ω 0 k‖ ∂D.π) ≤
        rateTwoPoissonWeight t k * F.bound := by
    calc
      _ ≤ ∫ _ω : Environment, rateTwoPoissonWeight t k * F.bound ∂D.π := by
        apply integral_mono (hFi k).norm (integrable_const _)
        intro ω
        exact hnorm_bound k ω
      _ = _ := by simp
  have hnorms : Summable (fun k : ℕ =>
      ∫ ω, ‖rateTwoPoissonWeight t k • skeletonObservable F ω 0 k‖ ∂D.π) := by
    apply Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun ω => norm_nonneg _) hint_norm_bound
    exact (summable_rateTwoPoissonWeight t).mul_right F.bound
  calc
    (∫ ω, (∫ η, F.toFun η ∂timeEnvironmentLaw ω 0 t ht) ∂D.π) =
        ∫ ω, ∑' k : ℕ, rateTwoPoissonWeight t k • skeletonObservable F ω 0 k ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [integral_timeEnvironmentLaw_eq_poisson_observableIterate F ω 0 t ht]
      apply tsum_congr
      intro k
      rw [← skeletonObservable_eq_observableIterate F ω 0 k]
    _ = ∑' k : ℕ, ∫ ω, rateTwoPoissonWeight t k • skeletonObservable F ω 0 k ∂D.π :=
      (integral_tsum_of_summable_integral_norm hFi hnorms).symm
    _ = ∑' k : ℕ, rateTwoPoissonWeight t k •
        D.expectation ((D.outgoingT0 ^ k) (F.toL2 D)) := by
      apply tsum_congr
      intro k
      rw [integral_smul, D.annealed_skeletonObservable_eq_expectation F k]

lemma norm_outgoingT0_pow_toL2_le (D : StationaryModel)
    (F : BoundedObservable) (k : ℕ) :
    ‖(D.outgoingT0 ^ k) (F.toL2 D)‖ ≤ F.bound := by
  rw [D.outgoingT0_pow_toL2 F k]
  simpa only [observableIterate_bound] using (observableIterate F k).norm_toL2_le D

lemma summable_poisson_outgoingT0_terms (D : StationaryModel)
    (F : BoundedObservable) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ => rateTwoPoissonWeight t k •
      (D.outgoingT0 ^ k) (F.toL2 D)) := by
  apply Summable.of_norm_bounded ((summable_rateTwoPoissonWeight t).mul_right F.bound)
  intro k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
  exact mul_le_mul_of_nonneg_left (norm_outgoingT0_pow_toL2_le D F k)
    (rateTwoPoissonWeight_nonneg ht k)

/-- Expectation commutes with the actual Poisson orbit, using the bounded
observable majorant rather than any global contraction hypothesis. -/
lemma expectation_poissonOrbit_outgoingT0 (D : StationaryModel)
    (F : BoundedObservable) {t : ℝ} (ht : 0 ≤ t) :
    D.expectation (poissonOrbit D.outgoingT0 t (F.toL2 D)) =
      ∑' k : ℕ, rateTwoPoissonWeight t k •
        D.expectation ((D.outgoingT0 ^ k) (F.toL2 D)) := by
  unfold poissonOrbit
  calc
    _ = ∑' k : ℕ, D.expectation (rateTwoPoissonWeight t k •
        (D.outgoingT0 ^ k) (F.toL2 D)) :=
      D.expectation.map_tsum (summable_poisson_outgoingT0_terms D F ht)
    _ = _ := by
      apply tsum_congr
      intro k
      exact D.expectation.map_smul_of_tower (rateTwoPoissonWeight t k) _

/-- The exact annealed continuous-time response of the constructed full-plane
walk is the expectation of the bounded semigroup generated by the actual `G`. -/
theorem annealed_timeEnvironmentLaw_eq_expectation_operatorSemigroup
    (D : StationaryModel) (F : BoundedObservable) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (∫ η, F.toFun η ∂timeEnvironmentLaw ω 0 t ht) ∂D.π) =
      D.expectation (operatorSemigroup D.G t (F.toL2 D)) := by
  rw [annealed_timeEnvironmentLaw_eq_poisson_expectation_pow D F t ht,
    ← expectation_poissonOrbit_outgoingT0 D F ht,
    poissonOrbit_outgoingT0_eq_operatorSemigroup]

end
end SquareIce.FullPlaneWalk


#print axioms SquareIce.FullPlaneWalk.skeletonObservable_eq_observableIterate
#print axioms SquareIce.FullPlaneWalk.measurable_skeletonObservable
#print axioms SquareIce.InfiniteVolume.StationaryModel.uniformizedGenerator_outgoingT0
#print axioms SquareIce.InfiniteVolume.StationaryModel.outgoingT0_toL2
#print axioms SquareIce.InfiniteVolume.StationaryModel.outgoingT0_pow_toL2
#print axioms SquareIce.InfiniteVolume.StationaryModel.outgoingT0_pow_eq_skeletonObservable
#print axioms SquareIce.InfiniteVolume.StationaryModel.annealed_skeletonObservable_eq_expectation
#print axioms SquareIce.FullPlaneWalk.poissonOrbit_outgoingT0_eq_operatorSemigroup
#print axioms SquareIce.FullPlaneWalk.integral_timeEnvironmentLaw_eq_poisson_observableIterate
#print axioms SquareIce.FullPlaneWalk.annealed_timeEnvironmentLaw_eq_poisson_expectation_pow
#print axioms SquareIce.FullPlaneWalk.expectation_poissonOrbit_outgoingT0
#print axioms SquareIce.FullPlaneWalk.annealed_timeEnvironmentLaw_eq_expectation_operatorSemigroup
