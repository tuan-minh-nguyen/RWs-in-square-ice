import SquareIce.Probability.ActualTiledCorrectorDynkin
import SquareIce.Probability.TiledCorrectorTimeBracket
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Kernel.CondDistrib

/-!
# The actual corrected outgoing skeleton is a martingale

The one-history Dynkin calculation in `ActualTiledCorrectorDynkin` is upgraded
here to the genuine conditional-expectation statement for the constructed
Ionescu--Tulcea trajectory law. The history at skeleton time zero is trivial;
at time `n+1` it is the coordinate history through choice `n`.

This is a discrete-skeleton theorem. The compensator is a sum over skeleton
jumps, not a Lebesgue time integral. Consequently the theorem is not by itself
a continuous-time martingale, a càdlàg path construction, or an FCLT.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Trivial history before the first jump; afterwards, the revealed outgoing choices. -/
def correctedSkeletonFiltration :
    @Filtration (ℕ → Choice) ℕ _ (inferInstance : MeasurableSpace (ℕ → Choice)) where
  seq
    | 0 => ⊥
    | n + 1 => Filtration.piLE n
  mono' := by
    apply monotone_nat_of_le_succ
    intro n
    cases n with
    | zero => exact bot_le
    | succ n => exact Filtration.piLE.mono (Nat.le_succ n)
  le'
    | 0 => bot_le
    | n + 1 => Filtration.piLE.le n

lemma walkState_congr_of_choice_prefix (start : Lattice) (C D : ℕ → Choice) (n : ℕ)
    (h : ∀ j < n, C j = D j) : walkState start C n = walkState start D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [walkState_succ, walkState_succ,
        ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_add_one n)]

lemma correctedSkeletonMartingale_congr_of_choice_prefix (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C D : ℕ → Choice) (n : ℕ)
    (h : ∀ j < n, C j = D j) :
    correctedSkeletonMartingale i F ω start C n = correctedSkeletonMartingale i F ω start D n := by
  have hw (k : ℕ) (hk : k ≤ n) : walkState start C k = walkState start D k := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    exact h j (hj.trans_le hk)
  unfold correctedSkeletonMartingale correctedSkeletonDrift displacement environmentSeen
  rw [hw n le_rfl, hw 0 (Nat.zero_le n)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [hw k (Nat.le_of_lt (Finset.mem_range.mp hk))]

lemma stronglyMeasurable_of_dependsOn_piLE {E : Type*}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Nonempty E]
    {f : (ℕ → Choice) → E} {n : ℕ} (hf : DependsOn f (Set.Iic n)) :
    StronglyMeasurable[Filtration.piLE n] f := by
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hf
  exact ((measurable_of_countable g).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

lemma stronglyMeasurable_correctedSkeletonMartingale_at (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    StronglyMeasurable[Filtration.piLE n]
      (fun C => correctedSkeletonMartingale i F ω start C n) := by
  apply stronglyMeasurable_of_dependsOn_piLE
  intro C D hCD
  apply correctedSkeletonMartingale_congr_of_choice_prefix
  intro j hj
  exact hCD j (Nat.le_of_lt hj)

lemma stronglyMeasurable_correctedSkeletonMartingale_succ (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    StronglyMeasurable[Filtration.piLE n]
      (fun C => correctedSkeletonMartingale i F ω start C (n + 1)) := by
  apply stronglyMeasurable_of_dependsOn_piLE
  intro C D hCD
  apply correctedSkeletonMartingale_congr_of_choice_prefix
  intro j hj
  exact hCD j (Nat.lt_succ_iff.mp hj)

lemma adapted_correctedSkeletonMartingale (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    StronglyAdapted (correctedSkeletonFiltration)
      (fun n C => correctedSkeletonMartingale i F ω start C n) := by
  intro n
  cases n with
  | zero =>
      change StronglyMeasurable[(⊥ : MeasurableSpace (ℕ → Choice))]
        (fun C => correctedSkeletonMartingale i F ω start C 0)
      simpa only [correctedSkeletonMartingale_zero] using
        (stronglyMeasurable_const : StronglyMeasurable[(⊥ : MeasurableSpace (ℕ → Choice))]
          (fun _C : ℕ → Choice => (0 : ℂ)))
  | succ n =>
      exact stronglyMeasurable_correctedSkeletonMartingale_succ i F ω start n

lemma norm_latticeCoordinate_spatialJump (i : Axis) (c : Choice) :
    ‖latticeCoordinate i (spatialJump c)‖ ≤ 1 := by
  rcases c with ⟨j, b⟩
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [latticeCoordinate, spatialJump, InfiniteVolume.step]

lemma norm_latticeCoordinate_displacement_le (i : Axis) (start : Lattice)
    (C : ℕ → Choice) (n : ℕ) :
    ‖latticeCoordinate i (displacement start C n)‖ ≤ n := by
  induction n with
  | zero => simp [displacement_zero]
  | succ n ih =>
      rw [displacement_succ, latticeCoordinate_add]
      exact (norm_add_le _ _).trans
        ((add_le_add ih (norm_latticeCoordinate_spatialJump i (C n))).trans_eq
          (by push_cast; ring))

lemma norm_correctedSkeletonDrift_le (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    ‖correctedSkeletonDrift i F ω start C n‖ ≤ n * ((1 + 8 * F.bound) / 2) := by
  calc
    ‖correctedSkeletonDrift i F ω start C n‖ ≤
        ∑ k ∈ Finset.range n,
          ‖(drift i (environmentSeen ω start C k) +
            complexEnvironmentGenerator F.toFun (environmentSeen ω start C k)) / 2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ((1 + 8 * F.bound) / 2) := by
      apply Finset.sum_le_sum
      intro k _hk
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (norm_add_le _ _).trans (add_le_add (norm_drift i _)
        (norm_complexEnvironmentGenerator_le_of_bound F.toFun F.norm_le _))
    _ = n * ((1 + 8 * F.bound) / 2) := by simp [mul_comm]

lemma norm_correctedSkeletonMartingale_le (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    ‖correctedSkeletonMartingale i F ω start C n‖ ≤
      n + 2 * F.bound + n * ((1 + 8 * F.bound) / 2) := by
  unfold correctedSkeletonMartingale
  calc
    ‖latticeCoordinate i (displacement start C n) +
        F.toFun (environmentSeen ω start C n) - F.toFun (environmentSeen ω start C 0) -
        correctedSkeletonDrift i F ω start C n‖ ≤
      ‖latticeCoordinate i (displacement start C n) + F.toFun (environmentSeen ω start C n) -
        F.toFun (environmentSeen ω start C 0)‖ + ‖correctedSkeletonDrift i F ω start C n‖ :=
      norm_sub_le _ _
    _ ≤ (‖latticeCoordinate i (displacement start C n) + F.toFun (environmentSeen ω start C n)‖ +
        ‖F.toFun (environmentSeen ω start C 0)‖) + ‖correctedSkeletonDrift i F ω start C n‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖latticeCoordinate i (displacement start C n)‖ +
        ‖F.toFun (environmentSeen ω start C n)‖) + ‖F.toFun (environmentSeen ω start C 0)‖) +
        ‖correctedSkeletonDrift i F ω start C n‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ = ‖latticeCoordinate i (displacement start C n)‖ +
        ‖F.toFun (environmentSeen ω start C n)‖ +
        ‖F.toFun (environmentSeen ω start C 0)‖ +
        ‖correctedSkeletonDrift i F ω start C n‖ := by ring
    _ ≤ n + F.bound + F.bound + n * ((1 + 8 * F.bound) / 2) :=
      add_le_add
        (add_le_add
          (add_le_add (norm_latticeCoordinate_displacement_le i start C n) (F.norm_le _))
          (F.norm_le _))
        (norm_correctedSkeletonDrift_le i F ω start C n)
    _ = n + 2 * F.bound + n * ((1 + 8 * F.bound) / 2) := by ring

lemma integrable_correctedSkeletonMartingale (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (fun C => correctedSkeletonMartingale i F ω start C n)
      (skeletonLaw ω start) := by
  have hm : StronglyMeasurable (fun C => correctedSkeletonMartingale i F ω start C n) := by
    have ha := adapted_correctedSkeletonMartingale i F ω start n
    exact ha.mono (correctedSkeletonFiltration.le n)
  exact Integrable.of_bound hm.aestronglyMeasurable
    (n + 2 * F.bound + n * ((1 + 8 * F.bound) / 2))
    (ae_of_all _ (fun C => norm_correctedSkeletonMartingale_le i F ω start C n))

lemma correctedSkeletonMartingale_succ_eq_add_innovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    correctedSkeletonMartingale i F ω start C (n + 1) =
      correctedSkeletonMartingale i F ω start C n + correctedSkeletonInnovation i F ω start C n := by
  simp only [correctedSkeletonMartingale, correctedSkeletonDrift,
    correctedSkeletonInnovation, displacement_succ, latticeCoordinate_add,
    Finset.sum_range_succ]
  abel

lemma integrable_correctedSkeletonInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (fun C => correctedSkeletonInnovation i F ω start C n)
      (skeletonLaw ω start) := by
  have heq : (fun C => correctedSkeletonInnovation i F ω start C n) =
      (fun C => correctedSkeletonMartingale i F ω start C (n + 1)) -
        (fun C => correctedSkeletonMartingale i F ω start C n) := by
    funext C
    change correctedSkeletonInnovation i F ω start C n =
      correctedSkeletonMartingale i F ω start C (n + 1) -
        correctedSkeletonMartingale i F ω start C n
    rw [correctedSkeletonMartingale_succ_eq_add_innovation]
    abel
  rw [heq]
  exact (integrable_correctedSkeletonMartingale i F ω start (n + 1)).sub
    (integrable_correctedSkeletonMartingale i F ω start n)

/-- The one-step conditional law of the actual outgoing trajectory. -/
lemma condDistrib_skeletonLaw (ω : Environment) (start : Lattice) (a : ℕ) :
    condDistrib (fun C : ℕ → Choice => C (a + 1)) (frestrictLe a) (skeletonLaw ω start)
      =ᵐ[(skeletonLaw ω start).map (frestrictLe a)] nextChoiceKernel ω start a := by
  unfold skeletonLaw
  exact Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => Choice)
    (μ₀ := (choicePMF ω start).toMeasure) (κ := nextChoiceKernel ω start) (a := a)

/-- The conditional mean of every later innovation given the history through `a` is zero.
The law here is the actual full trajectory law, not an abstract asserted Markov family. -/
lemma condExp_correctedSkeletonInnovation_succ (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (a : ℕ) :
    (skeletonLaw ω start)[fun C => correctedSkeletonInnovation i F ω start C (a + 1) |
      Filtration.piLE a] =ᵐ[skeletonLaw ω start] 0 := by
  let μ : Measure (ℕ → Choice) := skeletonLaw ω start
  let X : (ℕ → Choice) → ((j : Iic a) → Choice) := fun C => frestrictLe a C
  let Y : (ℕ → Choice) → Choice := fun C => C (a + 1)
  let H : ((j : Iic a) → Choice) × Choice → ℂ := fun q =>
    nextCorrectedIncrement i F ω start q.1 q.2
  have hpair (C : ℕ → Choice) : H (X C, Y C) =
      correctedSkeletonInnovation i F ω start C (a + 1) := by
    exact nextCorrectedIncrement_eq_correctedSkeletonInnovation i F ω start C
  have hH : StronglyMeasurable H := (measurable_of_finite H).stronglyMeasurable
  have hHint : Integrable (fun C => H (X C, Y C)) μ := by
    rw [show (fun C => H (X C, Y C)) =
      (fun C => correctedSkeletonInnovation i F ω start C (a + 1)) from funext hpair]
    exact integrable_correctedSkeletonInnovation i F ω start (a + 1)
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := μ) (X := X) (Y := Y) (f := H)
    (measurable_frestrictLe a) (measurable_pi_apply (a + 1)).aemeasurable hH hHint
  have hdist : condDistrib Y X μ =ᵐ[μ.map X] nextChoiceKernel ω start a :=
    condDistrib_skeletonLaw ω start a
  have hdist' : ∀ᵐ C ∂μ, condDistrib Y X μ (X C) = nextChoiceKernel ω start a (X C) :=
    ae_of_ae_map (measurable_frestrictLe a).aemeasurable hdist
  rw [show (fun C => correctedSkeletonInnovation i F ω start C (a + 1)) =
    (fun C => H (X C, Y C)) from funext (fun C => (hpair C).symm)]
  rw [Filtration.piLE_eq_comap_frestrictLe]
  filter_upwards [hcond, hdist'] with C hC hkC
  rw [hC, hkC]
  exact integral_nextCorrectedIncrement i F ω start (X C)

/-- The first corrected jump, as a function of the initial outgoing choice. -/
def initialCorrectedChoiceIncrement (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (c : Choice) : ℂ :=
  latticeCoordinate i (spatialJump c) +
    F.toFun (translate (start + spatialJump c) ω) - F.toFun (translate start ω) -
    (drift i (translate start ω) + complexEnvironmentGenerator F.toFun (translate start ω)) / 2

lemma correctedSkeletonInnovation_zero_eq_initial (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) :
    correctedSkeletonInnovation i F ω start C 0 =
      initialCorrectedChoiceIncrement i F ω start (C 0) := rfl

/-- Centering under the literal initial outgoing rates. -/
lemma integral_initialCorrectedChoiceIncrement (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    ∫ c, initialCorrectedChoiceIncrement i F ω start c ∂(choicePMF ω start).toMeasure = 0 := by
  let η : Environment := translate start ω
  let w : Choice → ℂ := fun c => ((currentRate ω start c / 2 : ℝ) : ℂ)
  have hX : ∑ c : Choice, w c * latticeCoordinate i (spatialJump c) = drift i η / 2 := by
    calc
      _ = ∑ c : Choice, ((currentRate η 0 c / 2 : ℝ) : ℂ) *
          latticeCoordinate i (spatialJump c) := by
        apply Finset.sum_congr rfl
        intro c _hc
        rw [← currentRate_translate]
      _ = _ := latticeCoordinate_mean i η
  have hF : ∑ c : Choice, w c * F.toFun (translate (start + spatialJump c) ω) =
      F.toFun η + complexEnvironmentGenerator F.toFun η / 2 := by
    calc
      _ = ∑ c : Choice, ((currentRate η 0 c / 2 : ℝ) : ℂ) *
          F.toFun (translate (spatialJump c) η) := by
        apply Finset.sum_congr rfl
        intro c _hc
        rw [← currentRate_translate, translate_translate]
        congr 3
        exact add_comm _ _
      _ = (uniformizedObservable F).toFun η := rfl
      _ = _ := uniformizedObservable_toFun_eq F η
  have hW : ∑ c : Choice, w c = 1 := by
    change (∑ c : Choice, ((currentRate ω start c / 2 : ℝ) : ℂ)) = 1
    exact_mod_cast currentRate_half_sum ω start
  rw [PMF.integral_eq_sum]
  have hterm (c : Choice) :
      ((choicePMF ω start c).toReal) • initialCorrectedChoiceIncrement i F ω start c =
        w c * initialCorrectedChoiceIncrement i F ω start c := by
    rw [choicePMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (currentRate_nonneg ω start c) (by norm_num)), RCLike.real_smul_eq_coe_mul]
    rfl
  simp_rw [hterm]
  change (∑ c : Choice, w c *
    (latticeCoordinate i (spatialJump c) + F.toFun (translate (start + spatialJump c) ω) -
      F.toFun η - (drift i η + complexEnvironmentGenerator F.toFun η) / 2)) = 0
  calc
    _ = (∑ c : Choice, w c * latticeCoordinate i (spatialJump c)) +
        (∑ c : Choice, w c * F.toFun (translate (start + spatialJump c) ω)) -
        F.toFun η - (drift i η + complexEnvironmentGenerator F.toFun η) / 2 := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hW, one_mul, one_mul]
    _ = 0 := by rw [hX, hF]; ring

lemma integral_correctedSkeletonMartingale_one (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    (∫ C, correctedSkeletonMartingale i F ω start C 1 ∂skeletonLaw ω start) = 0 := by
  have hfun : (fun C : ℕ → Choice => correctedSkeletonMartingale i F ω start C 1) =
      (fun C => initialCorrectedChoiceIncrement i F ω start (C 0)) := by
    funext C
    rw [show 1 = 0 + 1 by omega, correctedSkeletonMartingale_succ_eq_add_innovation,
      correctedSkeletonMartingale_zero, zero_add, correctedSkeletonInnovation_zero_eq_initial]
  rw [hfun]
  calc
    (∫ C, initialCorrectedChoiceIncrement i F ω start (C 0) ∂skeletonLaw ω start) =
        ∫ c, initialCorrectedChoiceIncrement i F ω start c
          ∂(skeletonLaw ω start).map (fun C => C 0) := by
      symm
      exact integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable
    _ = ∫ c, initialCorrectedChoiceIncrement i F ω start c
        ∂(choicePMF ω start).toMeasure := by rw [skeletonLaw_map_zero]
    _ = 0 := integral_initialCorrectedChoiceIncrement i F ω start

/-- **The corrected outgoing square-ice skeleton is a martingale.**  All four
outgoing choices and both bounded observable corrections are retained. -/
theorem martingale_correctedSkeleton (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Martingale (fun n C => correctedSkeletonMartingale i F ω start C n)
      correctedSkeletonFiltration (skeletonLaw ω start) := by
  apply martingale_nat (adapted_correctedSkeletonMartingale i F ω start)
    (integrable_correctedSkeletonMartingale i F ω start)
  intro n
  cases n with
  | zero =>
      change (fun C => correctedSkeletonMartingale i F ω start C 0) =ᵐ[skeletonLaw ω start]
        ((skeletonLaw ω start)[fun C => correctedSkeletonMartingale i F ω start C 1 | ⊥])
      rw [condExp_bot]
      simp only [correctedSkeletonMartingale_zero, integral_correctedSkeletonMartingale_one]
      exact EventuallyEq.rfl
  | succ a =>
      change (fun C => correctedSkeletonMartingale i F ω start C (a + 1)) =ᵐ[skeletonLaw ω start]
        ((skeletonLaw ω start)[fun C => correctedSkeletonMartingale i F ω start C (a + 2) |
          Filtration.piLE a])
      have hdecomp : (fun C => correctedSkeletonMartingale i F ω start C (a + 2)) =
          (fun C => correctedSkeletonMartingale i F ω start C (a + 1)) +
            (fun C => correctedSkeletonInnovation i F ω start C (a + 1)) := by
        funext C
        exact correctedSkeletonMartingale_succ_eq_add_innovation i F ω start C (a + 1)
      rw [hdecomp]
      have hcondM : (skeletonLaw ω start)[
          fun C => correctedSkeletonMartingale i F ω start C (a + 1) | Filtration.piLE a] =
          (fun C => correctedSkeletonMartingale i F ω start C (a + 1)) :=
        condExp_of_stronglyMeasurable (Filtration.piLE.le a)
          (stronglyMeasurable_correctedSkeletonMartingale_succ i F ω start a)
          (integrable_correctedSkeletonMartingale i F ω start (a + 1))
      filter_upwards [condExp_add (integrable_correctedSkeletonMartingale i F ω start (a + 1))
          (integrable_correctedSkeletonInnovation i F ω start (a + 1)) (Filtration.piLE a),
        condExp_correctedSkeletonInnovation_succ i F ω start a] with C hadd hzero
      rw [hadd, hcondM]
      simp only [Pi.add_apply, Pi.zero_apply] at hzero ⊢
      rw [hzero, add_zero]

/-- The actual offset-marginal tiled-cell corrector specialization. -/
theorem martingale_tiledTrialCorrectedSkeleton
    (D : StationaryModel) (G : StationaryCellTrial.FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2) (i : Axis)
    (ω : Environment) (start : Lattice) :
    Martingale (fun n C => correctedSkeletonMartingale i
      (tiledTrialObservable D G U ν hν P) ω start C n)
      correctedSkeletonFiltration (skeletonLaw ω start) := by
  exact martingale_correctedSkeleton i (tiledTrialObservable D G U ν hν P) ω start

end

end SquareIce.FullPlaneWalk
