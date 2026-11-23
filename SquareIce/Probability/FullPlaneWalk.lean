/-
Quenched outgoing-edge skeleton on the actual full-plane square-ice
environment.

The trajectory measure is an Ionescu--Tulcea law on the four directed
outgoing-edge choices.  At a vertex the two nonzero rates are supplied by
square ice; no ellipticity or symmetrized kernel is assumed.  The finite-prefix
law and the one-step environment identity below are proved from that law.

The construction is new in this swarm direction.  Its Ionescu--Tulcea setup is
adapted from the existing `SquareIce.Probability.TorusWalk` module, and the
rate normalization is equation (eq:quenched.generator) of Nguyen's attached
`main.tex`.  Mathematical source hypotheses: a fixed `Environment` (hence the
ice rule and arrows valued in `{−1,1}`), with no probability law or invariance
assumed for the quenched results.  No full-plane Gibbs measure, infinite
continuous-time càdlàg process, stationarity of increments, or main time bound
is asserted.  No new license is asserted for pre-existing project code.
-/
import SquareIce.InfiniteVolume.LocalOperators
import SquareIce.Probability.PoissonClock
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume

/-- The four directed nearest-neighbour choices: an axis and a sign. -/
abbrev Choice := Axis × Bool

/-- The signed full-plane lattice jump selected by an outgoing-edge choice. -/
def spatialJump (c : Choice) : Lattice := if c.2 then step c.1 else -step c.1

/-- Forward outgoing rate `(1 + ωᵢ(x))/2` at an arbitrary full-plane vertex. -/
def currentForwardRate (ω : Environment) (x : Lattice) (i : Axis) : ℝ :=
  (1 + (arrow i ω x : ℝ)) / 2

/-- Backward outgoing rate `(1 - ωᵢ(x-eᵢ))/2`. -/
def currentBackwardRate (ω : Environment) (x : Lattice) (i : Axis) : ℝ :=
  (1 - (arrow i ω (x - step i) : ℝ)) / 2

/-- Rate of one of the four outgoing directed edges. -/
def currentRate (ω : Environment) (x : Lattice) : Choice → ℝ
  | (i, true) => currentForwardRate ω x i
  | (i, false) => currentBackwardRate ω x i

lemma currentForwardRate_zero_or_one (ω : Environment) (x : Lattice) (i : Axis) :
    currentForwardRate ω x i = 0 ∨ currentForwardRate ω x i = 1 := by
  rcases arrow_pm i ω x with h | h
  · right
    simp [currentForwardRate, h]
  · left
    simp [currentForwardRate, h]

lemma currentBackwardRate_zero_or_one (ω : Environment) (x : Lattice) (i : Axis) :
    currentBackwardRate ω x i = 0 ∨ currentBackwardRate ω x i = 1 := by
  rcases arrow_pm i ω (x - step i) with h | h
  · left
    simp [currentBackwardRate, h]
  · right
    simp [currentBackwardRate, h]

lemma currentForwardRate_nonneg (ω : Environment) (x : Lattice) (i : Axis) :
    0 ≤ currentForwardRate ω x i := by
  rcases currentForwardRate_zero_or_one ω x i with h | h <;> simp [h]

lemma currentBackwardRate_nonneg (ω : Environment) (x : Lattice) (i : Axis) :
    0 ≤ currentBackwardRate ω x i := by
  rcases currentBackwardRate_zero_or_one ω x i with h | h <;> simp [h]

lemma currentRate_nonneg (ω : Environment) (x : Lattice) (c : Choice) :
    0 ≤ currentRate ω x c := by
  rcases c with ⟨i, b⟩
  cases b
  · exact currentBackwardRate_nonneg ω x i
  · exact currentForwardRate_nonneg ω x i

lemma currentRate_le_one (ω : Environment) (x : Lattice) (c : Choice) :
    currentRate ω x c ≤ 1 := by
  rcases c with ⟨i, b⟩
  cases b
  · rcases currentBackwardRate_zero_or_one ω x i with h | h <;> simp [currentRate, h]
  · rcases currentForwardRate_zero_or_one ω x i with h | h <;> simp [currentRate, h]

/-- Ice conservation is exactly total outgoing rate two, at every vertex. -/
theorem currentRate_sum (ω : Environment) (x : Lattice) :
    ∑ c : Choice, currentRate ω x c = 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, currentRate, Fin.sum_univ_two]
  have hice : (arrow 0 ω x : ℝ) - (arrow 0 ω (x - step 0) : ℝ) +
      ((arrow 1 ω x : ℝ) - (arrow 1 ω (x - step 1) : ℝ)) = 0 := by
    exact_mod_cast ω.ice x
  unfold currentForwardRate currentBackwardRate
  linear_combination (1 / 2 : ℝ) * hice

/-- The outgoing rates are precisely the local rates on the translated
environment, including the backward shift `x-eᵢ`. -/
lemma currentForwardRate_translate (ω : Environment) (x : Lattice) (i : Axis) :
    currentForwardRate ω x i = currentForwardRate (translate x ω) 0 i := by
  simp [currentForwardRate]

lemma currentBackwardRate_translate (ω : Environment) (x : Lattice) (i : Axis) :
    currentBackwardRate ω x i = currentBackwardRate (translate x ω) 0 i := by
  simp only [currentBackwardRate, arrow_translate]
  congr 3
  abel

lemma currentRate_translate (ω : Environment) (x : Lattice) (c : Choice) :
    currentRate ω x c = currentRate (translate x ω) 0 c := by
  rcases c with ⟨i, b⟩
  cases b
  · exact currentBackwardRate_translate ω x i
  · exact currentForwardRate_translate ω x i

/-- Division by total rate two gives a probability mass function. -/
lemma currentRate_half_sum (ω : Environment) (x : Lattice) :
    ∑ c : Choice, currentRate ω x c / 2 = 1 := by
  rw [← Finset.sum_div, currentRate_sum]
  norm_num

def choiceWeight (ω : Environment) (x : Lattice) (c : Choice) : ℝ≥0∞ :=
  ENNReal.ofReal (currentRate ω x c / 2)

lemma choiceWeight_sum (ω : Environment) (x : Lattice) :
    ∑ c : Choice, choiceWeight ω x c = 1 := by
  change ∑ c : Choice, ENNReal.ofReal (currentRate ω x c / 2) = 1
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun c _ => div_nonneg (currentRate_nonneg ω x c) (by norm_num)),
    currentRate_half_sum]
  exact ENNReal.ofReal_one

/-- The actual outgoing-edge choice distribution, not a symmetrized kernel. -/
noncomputable def choicePMF (ω : Environment) (x : Lattice) : PMF Choice :=
  PMF.ofFintype (choiceWeight ω x) (choiceWeight_sum ω x)

@[simp] lemma choicePMF_apply (ω : Environment) (x : Lattice) (c : Choice) :
    choicePMF ω x c = ENNReal.ofReal (currentRate ω x c / 2) := rfl

/-- Position after `k` outgoing choices in a fixed full-plane environment.
The environment enters the law of the choices, not this deterministic fold. -/
def walkState (start : Lattice) (C : ℕ → Choice) : ℕ → Lattice
  | 0 => start
  | k + 1 => walkState start C k + spatialJump (C k)

@[simp] lemma walkState_zero (start : Lattice) (C : ℕ → Choice) :
    walkState start C 0 = start := rfl

@[simp] lemma walkState_succ (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    walkState start C (k + 1) = walkState start C k + spatialJump (C k) := rfl

/-- The environment seen from the walk, `τ_{X_k}ω`. -/
def environmentSeen (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    Environment := translate (walkState start C k) ω

/-- Integer displacement from the deterministic initial point. -/
def displacement (start : Lattice) (C : ℕ → Choice) (k : ℕ) : Lattice :=
  walkState start C k - start

lemma displacement_zero (start : Lattice) (C : ℕ → Choice) :
    displacement start C 0 = 0 := by simp [displacement]

lemma displacement_succ (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    displacement start C (k + 1) = displacement start C k + spatialJump (C k) := by
  simp [displacement, add_sub_assoc, add_comm]

lemma walkState_eq_start_add_displacement (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    walkState start C k = start + displacement start C k := by
  simp [displacement]

lemma displacement_eq_sum (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    displacement start C k = ∑ j ∈ range k, spatialJump (C j) := by
  induction k with
  | zero => simp [displacement_zero]
  | succ k ih => rw [displacement_succ, ih, sum_range_succ]

@[simp] lemma sqNorm_spatialJump (c : Choice) : sqNorm (spatialJump c) = 1 := by
  rcases c with ⟨i, b⟩
  have hstep (j : Axis) : sqNorm (step j) = 1 := by
    fin_cases j <;> norm_num [step, sqNorm]
  have hneg (z : Lattice) : sqNorm (-z) = sqNorm z := by simp [sqNorm]
  cases b <;> simp [spatialJump, hstep, hneg]

lemma isUnitStepPath_displacement (start : Lattice) (C : ℕ → Choice) :
    IsUnitStepPath (displacement start C) := by
  refine ⟨displacement_zero start C, fun k => ?_⟩
  rw [displacement_succ]
  simp

/-- Extend a finite prefix of choices by an arbitrary fixed default. -/
def prefixChoices {k : ℕ} (h : (i : Iic k) → Choice) : ℕ → Choice :=
  fun j => if hj : j ≤ k then h ⟨j, mem_Iic.2 hj⟩ else (0, false)

/-- Current position after the choices through time `k`. -/
def prefixState (start : Lattice) {k : ℕ} (h : (i : Iic k) → Choice) : Lattice :=
  walkState start (prefixChoices h) (k + 1)

/-- The Markov kernel selecting the next outgoing edge after a finite prefix. -/
noncomputable def nextChoiceKernel (ω : Environment) (start : Lattice) (k : ℕ) :
    Kernel ((i : Iic k) → Choice) Choice :=
  Kernel.ofFunOfCountable (fun h => (choicePMF ω (prefixState start h)).toMeasure)

instance nextChoiceKernel_isMarkov (ω : Environment) (start : Lattice) (k : ℕ) :
    IsMarkovKernel (nextChoiceKernel ω start k) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (choicePMF ω (prefixState start h)).toMeasure
    infer_instance

/-- Full quenched law of the outgoing-choice sequence on the full plane. -/
noncomputable def skeletonLaw (ω : Environment) (start : Lattice) : Measure (ℕ → Choice) :=
  Kernel.trajMeasure (choicePMF ω start).toMeasure (nextChoiceKernel ω start)

instance skeletonLaw_isProbability (ω : Environment) (start : Lattice) :
    IsProbabilityMeasure (skeletonLaw ω start) := by
  unfold skeletonLaw
  infer_instance

/-- Every finite cylinder marginal is the actual iterated outgoing-choice
kernel supplied by Ionescu--Tulcea. -/
theorem skeletonLaw_map_frestrictLe (ω : Environment) (start : Lattice) (k : ℕ) :
    (skeletonLaw ω start).map (frestrictLe k) =
      (Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start) 0 k) ∘ₘ
        ((choicePMF ω start).toMeasure.map (MeasurableEquiv.piUnique _).symm) := by
  unfold skeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe k), Kernel.traj_map_frestrictLe]

/-- Conditional on a prefix, the next-choice law is the outgoing rates divided
by two at the position determined by that prefix. -/
theorem nextChoiceKernel_apply (ω : Environment) (start : Lattice) (k : ℕ)
    (h : (i : Iic k) → Choice) (A : Set Choice) :
    nextChoiceKernel ω start k h A =
      (choicePMF ω (prefixState start h)).toMeasure A := rfl

/-- Renewal composition of the actual finite trajectory kernels. -/
theorem skeleton_renewal (ω : Environment) (start : Lattice) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start) b c ∘ₖ
      Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start) a b =
        Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start) a c :=
  @Kernel.partialTraj_comp_partialTraj (fun _ : ℕ => Choice) (fun _ => inferInstance)
    a b c (nextChoiceKernel ω start) hab hbc

/-- Special finite-prefix formula at time zero. -/
lemma skeletonLaw_map_frestrictLe_zero (ω : Environment) (start : Lattice) :
    (skeletonLaw ω start).map (frestrictLe 0) =
      (choicePMF ω start).toMeasure.map (MeasurableEquiv.piUnique _).symm := by
  unfold skeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]

/-- The first outgoing edge has exactly the displayed rate-half law. -/
theorem skeletonLaw_map_zero (ω : Environment) (start : Lattice) :
    (skeletonLaw ω start).map (fun C => C 0) = (choicePMF ω start).toMeasure := by
  have heval : (fun C : ℕ → Choice => C 0) =
      (fun h : (i : Iic 0) → Choice => h ⟨0, by simp⟩) ∘ frestrictLe 0 := rfl
  rw [heval, ← Measure.map_map (by fun_prop) (by fun_prop),
    skeletonLaw_map_frestrictLe_zero, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := (choicePMF ω start).toMeasure) using 1
  congr 1

lemma measurable_walkState (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => walkState start C k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      exact (measurable_of_countable
        (fun q : Choice × Lattice => q.2 + spatialJump q.1)).comp
          ((measurable_pi_apply k).prodMk ih)

lemma measurable_walkPath (start : Lattice) :
    Measurable (fun C : ℕ → Choice => walkState start C) :=
  measurable_pi_lambda _ (measurable_walkState start)

lemma measurable_environmentSeen (ω : Environment) (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => environmentSeen ω start C k) := by
  apply measurable_toEnvironment
  intro i x
  simp only [environmentSeen, arrow_translate]
  exact (measurable_of_countable
    (fun z : Lattice => arrow i ω (x + z))).comp (measurable_walkState start k)

/-- One-step environment generator at total jump rate two. -/
def environmentGenerator (F : Environment → ℝ) (ω : Environment) : ℝ :=
  ∑ c : Choice, currentRate ω 0 c * (F (translate (spatialJump c) ω) - F ω)

/-- It is literally Nguyen's forward/backward generator `eq:def.G` on real
cylinder functions (the statement needs neither measurability nor stationarity). -/
theorem environmentGenerator_eq_paper (F : Environment → ℝ) (ω : Environment) :
    environmentGenerator F ω =
      ∑ i : Axis,
        (((1 + (arrow i ω 0 : ℝ)) / 2) * (F (translate (step i) ω) - F ω) +
         ((1 - (arrow i ω (-step i) : ℝ)) / 2) *
           (F (translate (-step i) ω) - F ω)) := by
  rw [environmentGenerator, Fintype.sum_prod_type]
  have hzero (i : Axis) : (0 : Lattice) - step i = -step i := by simp
  simp [currentRate, currentForwardRate, currentBackwardRate, spatialJump, hzero]

/-- One skeleton step has expectation `F + 𝒢F/2`, with the actual outgoing
rates and the translated environment at its terminal point. -/
theorem skeleton_mean_step (F : Environment → ℝ) (ω : Environment) :
    ∑ c : Choice, (currentRate ω 0 c / 2) * F (translate (spatialJump c) ω) =
      F ω + environmentGenerator F ω / 2 := by
  have hdiff : environmentGenerator F ω =
      (∑ c : Choice, currentRate ω 0 c * F (translate (spatialJump c) ω)) - 2 * F ω := by
    rw [environmentGenerator]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, currentRate_sum]
  rw [hdiff]
  calc
    ∑ c : Choice, (currentRate ω 0 c / 2) * F (translate (spatialJump c) ω) =
        (1 / 2 : ℝ) * ∑ c : Choice, currentRate ω 0 c * F (translate (spatialJump c) ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = F ω + (((∑ c : Choice, currentRate ω 0 c * F (translate (spatialJump c) ω)) -
        2 * F ω) / 2) := by ring

/-- Law of the environment seen after one skeleton step. -/
noncomputable def oneStepEnvironmentLaw (ω : Environment) (start : Lattice) : Measure Environment :=
  (skeletonLaw ω start).map (fun C => environmentSeen ω start C 1)

instance oneStepEnvironmentLaw_isProbability (ω : Environment) (start : Lattice) :
    IsProbabilityMeasure (oneStepEnvironmentLaw ω start) :=
  Measure.isProbabilityMeasure_map (measurable_environmentSeen ω start 1).aemeasurable

/-- Exact finite outgoing-rate formula for a one-step quenched expectation. -/
theorem integral_oneStepEnvironmentLaw (F : Environment → ℝ) (hF : Measurable F)
    (ω : Environment) (start : Lattice) :
    ∫ η, F η ∂oneStepEnvironmentLaw ω start =
      ∑ c : Choice, (currentRate ω start c / 2) *
        F (translate (start + spatialJump c) ω) := by
  change ∫ η, F η ∂(skeletonLaw ω start).map
    (fun C => environmentSeen ω start C 1) = _
  rw [integral_map (measurable_environmentSeen ω start 1).aemeasurable
    hF.aestronglyMeasurable]
  have heq : (fun C : ℕ → Choice => F (environmentSeen ω start C 1)) =
      fun C => F (translate (start + spatialJump (C 0)) ω) := by
    funext C
    rfl
  rw [heq]
  calc
    (∫ C : ℕ → Choice, F (translate (start + spatialJump (C 0)) ω) ∂skeletonLaw ω start) =
        ∫ c, F (translate (start + spatialJump c) ω) ∂
          (skeletonLaw ω start).map (fun C => C 0) := by
      symm
      apply integral_map (measurable_pi_apply 0).aemeasurable
      exact (measurable_of_countable
        (fun c : Choice => F (translate (start + spatialJump c) ω))).aestronglyMeasurable
    _ = ∫ c, F (translate (start + spatialJump c) ω) ∂(choicePMF ω start).toMeasure := by
      rw [skeletonLaw_map_zero]
    _ = _ := by
      rw [PMF.integral_eq_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp only [choicePMF_apply]
      rw [ENNReal.toReal_ofReal (div_nonneg (currentRate_nonneg ω start c) (by norm_num)),
        smul_eq_mul]

/-- The actual one-step law has the exact skeleton-uniformization value
`F + 𝒢F/2`; no differentiation or semigroup identification is asserted. -/
theorem integral_oneStepEnvironmentLaw_eq_generator (F : Environment → ℝ)
    (hF : Measurable F) (ω : Environment) (start : Lattice) :
    ∫ η, F η ∂oneStepEnvironmentLaw ω start =
      F (translate start ω) + environmentGenerator F (translate start ω) / 2 := by
  rw [integral_oneStepEnvironmentLaw F hF]
  have hsum :
      (∑ c : Choice, (currentRate ω start c / 2) *
        F (translate (start + spatialJump c) ω)) =
      ∑ c : Choice, (currentRate (translate start ω) 0 c / 2) *
        F (translate (spatialJump c) (translate start ω)) := by
    apply Finset.sum_congr rfl
    intro c _
    rw [← currentRate_translate]
    congr 2
    rw [translate_translate, add_comm]
  rw [hsum, skeleton_mean_step]

/-- Evaluation of a countable sequence at a random natural index. -/
lemma measurable_nat_eval {A : Type*} [MeasurableSpace A] :
    Measurable (fun q : ℕ × (ℕ → A) => q.2 q.1) := by
  intro s hs
  rw [show (fun q : ℕ × (ℕ → A) => q.2 q.1) ⁻¹' s =
      ⋃ n, ({q : ℕ × (ℕ → A) | q.1 = n} ∩ (fun q : ℕ × (ℕ → A) => q.2 n) ⁻¹' s) by
    ext q
    simp]
  exact MeasurableSet.iUnion (fun n =>
    ((measurableSet_singleton n).preimage measurable_fst).inter
      (hs.preimage ((measurable_pi_apply n).comp measurable_snd)))

lemma measurable_subordinatedState (start : Lattice) :
    Measurable (fun q : ℕ × (ℕ → Choice) => walkState start q.2 q.1) := by
  exact measurable_nat_eval.comp
    (measurable_fst.prodMk ((measurable_walkPath start).comp measurable_snd))

lemma measurable_environmentPath (ω : Environment) (start : Lattice) :
    Measurable (fun C : ℕ → Choice => fun k => environmentSeen ω start C k) :=
  measurable_pi_lambda _ (measurable_environmentSeen ω start)

lemma measurable_subordinatedEnvironment (ω : Environment) (start : Lattice) :
    Measurable (fun q : ℕ × (ℕ → Choice) => environmentSeen ω start q.2 q.1) := by
  exact measurable_nat_eval.comp
    (measurable_fst.prodMk ((measurable_environmentPath ω start).comp measurable_snd))

lemma measurable_subordinatedDisplacement (start : Lattice) :
    Measurable (fun q : ℕ × (ℕ → Choice) => displacement start q.2 q.1) := by
  exact (measurable_of_countable
    (fun x : Lattice => x - start)).comp (measurable_subordinatedState start)

/-- Rate parameter `2t`, kept in `ℝ≥0` for Mathlib's Poisson measure. -/
def clockRate (t : ℝ) (ht : 0 ≤ t) : ℝ≥0 := ⟨2 * t, mul_nonneg (by norm_num) ht⟩

@[simp] lemma coe_clockRate (t : ℝ) (ht : 0 ≤ t) : (clockRate t ht : ℝ) = 2 * t := rfl

lemma poisson_clockRate_real_singleton (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    Po(clockRate t ht).real {k} = rateTwoPoissonWeight t k := by
  rw [ProbabilityTheory.poissonMeasure_real_singleton]
  rfl

/-- Joint law of the independent rate-two Poisson clock and the full-plane
quenched skeleton choices. -/
noncomputable def jointClockSkeletonLaw (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : Measure (ℕ × (ℕ → Choice)) :=
  Po(clockRate t ht).prod (skeletonLaw ω start)

instance jointClockSkeletonLaw_isProbability (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (jointClockSkeletonLaw ω start t ht) := by
  unfold jointClockSkeletonLaw
  infer_instance

/-- Actual time-`t` law of the environment seen by the full-plane walk. -/
noncomputable def timeEnvironmentLaw (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : Measure Environment :=
  (jointClockSkeletonLaw ω start t ht).map
    (fun q => environmentSeen ω start q.2 q.1)

instance timeEnvironmentLaw_isProbability (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (timeEnvironmentLaw ω start t ht) :=
  Measure.isProbabilityMeasure_map (measurable_subordinatedEnvironment ω start).aemeasurable

/-- Actual time-`t` law of the full-plane position. -/
noncomputable def timePositionLaw (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : Measure Lattice :=
  (jointClockSkeletonLaw ω start t ht).map (fun q => walkState start q.2 q.1)

instance timePositionLaw_isProbability (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (timePositionLaw ω start t ht) :=
  Measure.isProbabilityMeasure_map (measurable_subordinatedState start).aemeasurable

/-- Actual time-`t` law of displacement from the starting point. -/
noncomputable def timeDisplacementLaw (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : Measure Lattice :=
  (jointClockSkeletonLaw ω start t ht).map (fun q => displacement start q.2 q.1)

instance timeDisplacementLaw_isProbability (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (timeDisplacementLaw ω start t ht) :=
  Measure.isProbabilityMeasure_map (measurable_subordinatedDisplacement start).aemeasurable

/-- Poisson expansion of an integrable observable of the environment seen by
the walk.  The equality is for the constructed time law, not an abstract
semigroup input. -/
theorem integral_timeEnvironmentLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t)
    (F : Environment → E) (hF : Integrable F (timeEnvironmentLaw ω start t ht)) :
    ∫ η, F η ∂timeEnvironmentLaw ω start t ht =
      ∑' k : ℕ, rateTwoPoissonWeight t k •
        ∫ C, F (environmentSeen ω start C k) ∂skeletonLaw ω start := by
  have hcomp : Integrable
      (fun q : ℕ × (ℕ → Choice) => F (environmentSeen ω start q.2 q.1))
      (jointClockSkeletonLaw ω start t ht) := by
    have h := (integrable_map_measure hF.aestronglyMeasurable
      (measurable_subordinatedEnvironment ω start).aemeasurable).1 hF
    simpa only [Function.comp_def, timeEnvironmentLaw] using h
  change ∫ η, F η ∂(jointClockSkeletonLaw ω start t ht).map
      (fun q => environmentSeen ω start q.2 q.1) = _
  rw [integral_map (measurable_subordinatedEnvironment ω start).aemeasurable
    hF.aestronglyMeasurable]
  change ∫ q, F (environmentSeen ω start q.2 q.1) ∂jointClockSkeletonLaw ω start t ht = _
  rw [jointClockSkeletonLaw, integral_prod _ hcomp]
  rw [ProbabilityTheory.integral_poissonMeasure' hcomp.integral_prod_left]
  apply tsum_congr
  intro k
  rfl

/-- Any measurable bounded observable is integrable for every quenched time
law, so the preceding exact expansion applies to the paper's cylinder functions. -/
lemma integrable_bounded_timeEnvironmentLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t)
    (F : Environment → E) (hF : StronglyMeasurable F) (C : ℝ)
    (hbound : ∀ η, ‖F η‖ ≤ C) : Integrable F (timeEnvironmentLaw ω start t ht) := by
  exact Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hbound)

/-- Clock additivity in the rate-two normalization. -/
theorem clock_renewal {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Po(clockRate s hs) ∗ Po(clockRate t ht) = Po(clockRate (s + t) (add_nonneg hs ht)) := by
  rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure]
  congr 1
  apply Subtype.ext
  change 2 * s + 2 * t = 2 * (s + t)
  ring

/-! ## Arbitrary finite continuous-time horizons -/

/-- Independent Poisson counts for successive nonnegative durations. -/
noncomputable def incrementPoissonLaw {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Measure (Fin m → ℕ) :=
  Measure.pi (fun j => Po(clockRate (d j) (hd j)))

instance incrementPoissonLaw_isProbability {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    IsProbabilityMeasure (incrementPoissonLaw d hd) := by
  unfold incrementPoissonLaw
  infer_instance

/-- Number of jumps elapsed at the `j`-th ordered observation time. -/
def countThrough {m : ℕ} (N : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ k, if k ≤ j then N k else 0

/-- Elapsed observation time, the sum of durations through `j`. -/
def elapsedTime {m : ℕ} (d : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ k, if k ≤ j then d k else 0

lemma countThrough_add {m : ℕ} (N M : Fin m → ℕ) (j : Fin m) :
    countThrough (fun k => N k + M k) j = countThrough N j + countThrough M j := by
  unfold countThrough
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k ≤ j <;> simp [h]

lemma elapsedTime_nonneg {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) (j : Fin m) :
    0 ≤ elapsedTime d j := by
  unfold elapsedTime
  apply Finset.sum_nonneg
  intro k _
  by_cases h : k ≤ j <;> simp [h, hd k]

lemma measurable_countThrough {m : ℕ} (j : Fin m) :
    Measurable (fun N : Fin m → ℕ => countThrough N j) :=
  measurable_of_countable _

/-- Joint law of independent Poisson increments and the full quenched skeleton. -/
noncomputable def finiteJointLaw (ω : Environment) (start : Lattice)
    {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Measure ((Fin m → ℕ) × (ℕ → Choice)) :=
  (incrementPoissonLaw d hd).prod (skeletonLaw ω start)

instance finiteJointLaw_isProbability (ω : Environment) (start : Lattice)
    {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    IsProbabilityMeasure (finiteJointLaw ω start d hd) := by
  unfold finiteJointLaw
  infer_instance

/-- Position and environment at every ordered observation time. -/
def finitePathState (ω : Environment) (start : Lattice) {m : ℕ}
    (q : (Fin m → ℕ) × (ℕ → Choice)) (j : Fin m) : Lattice × Environment :=
  (walkState start q.2 (countThrough q.1 j),
    environmentSeen ω start q.2 (countThrough q.1 j))

lemma measurable_finitePathState_at (ω : Environment) (start : Lattice)
    {m : ℕ} (j : Fin m) :
    Measurable (fun q : (Fin m → ℕ) × (ℕ → Choice) => finitePathState ω start q j) := by
  apply Measurable.prodMk
  · exact measurable_nat_eval.comp
      (((measurable_countThrough j).comp measurable_fst).prodMk
        ((measurable_walkPath start).comp measurable_snd))
  · exact measurable_nat_eval.comp
      (((measurable_countThrough j).comp measurable_fst).prodMk
        ((measurable_environmentPath ω start).comp measurable_snd))

lemma measurable_finitePathState (ω : Environment) (start : Lattice) {m : ℕ} :
    Measurable (fun q : (Fin m → ℕ) × (ℕ → Choice) => finitePathState ω start q) :=
  measurable_pi_lambda _ (measurable_finitePathState_at ω start)

/-- The actual finite-dimensional quenched path law at times `elapsedTime d`. -/
noncomputable def finitePathLaw (ω : Environment) (start : Lattice)
    {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Measure (Fin m → (Lattice × Environment)) :=
  (finiteJointLaw ω start d hd).map (finitePathState ω start)

instance finitePathLaw_isProbability (ω : Environment) (start : Lattice)
    {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    IsProbabilityMeasure (finitePathLaw ω start d hd) :=
  Measure.isProbabilityMeasure_map (measurable_finitePathState ω start).aemeasurable

/-- Displacement coordinates of the finite-horizon path. -/
def finitePathDisplacement (start : Lattice) {m : ℕ}
    (q : (Fin m → ℕ) × (ℕ → Choice)) (j : Fin m) : Lattice :=
  displacement start q.2 (countThrough q.1 j)

lemma measurable_finitePathDisplacement_at (start : Lattice) {m : ℕ} (j : Fin m) :
    Measurable (fun q : (Fin m → ℕ) × (ℕ → Choice) => finitePathDisplacement start q j) := by
  exact (measurable_of_countable (fun x : Lattice => x - start)).comp
    (measurable_nat_eval.comp
      (((measurable_countThrough j).comp measurable_fst).prodMk
        ((measurable_walkPath start).comp measurable_snd)))

lemma measurable_finitePathDisplacement (start : Lattice) {m : ℕ} :
    Measurable (fun q : (Fin m → ℕ) × (ℕ → Choice) => finitePathDisplacement start q) :=
  measurable_pi_lambda _ (measurable_finitePathDisplacement_at start)

/-- Finite-dimensional displacement law induced by the same joint clock/skeleton
measure; it is not an independent-increments assertion. -/
noncomputable def finiteDisplacementLaw (ω : Environment) (start : Lattice)
    {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) : Measure (Fin m → Lattice) :=
  (finiteJointLaw ω start d hd).map (finitePathDisplacement start)

instance finiteDisplacementLaw_isProbability (ω : Environment) (start : Lattice)
    {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    IsProbabilityMeasure (finiteDisplacementLaw ω start d hd) :=
  Measure.isProbabilityMeasure_map (measurable_finitePathDisplacement start).aemeasurable

/-- The displacement marginal is literally the position-minus-start projection
of the combined finite path law. -/
theorem finitePathLaw_map_displacement (ω : Environment) (start : Lattice)
    {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (finitePathLaw ω start d hd).map
      (fun (Y : Fin m → (Lattice × Environment)) (j : Fin m) => (Y j).1 - start) =
      finiteDisplacementLaw ω start d hd := by
  unfold finitePathLaw finiteDisplacementLaw
  rw [Measure.map_map (by fun_prop) (measurable_finitePathState ω start)]
  rfl

/-- Every coordinate is an exact skeleton prefix, with no asymptotic or
independence claim. -/
theorem finitePathDisplacement_eq_sum (start : Lattice) {m : ℕ}
    (q : (Fin m → ℕ) × (ℕ → Choice)) (j : Fin m) :
    finitePathDisplacement start q j =
      ∑ k ∈ range (countThrough q.1 j), spatialJump (q.2 k) :=
  displacement_eq_sum start q.2 (countThrough q.1 j)

/-! ## Poisson factorization and second moment for the time law -/

/-- Exact Poisson expansion of an integrable observable of position. -/
theorem integral_timeDisplacementLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t)
    (F : Lattice → E) (hF : Integrable F (timeDisplacementLaw ω start t ht)) :
    ∫ z, F z ∂timeDisplacementLaw ω start t ht =
      ∑' k : ℕ, rateTwoPoissonWeight t k •
        ∫ C, F (displacement start C k) ∂skeletonLaw ω start := by
  have hcomp : Integrable
      (fun q : ℕ × (ℕ → Choice) => F (displacement start q.2 q.1))
      (jointClockSkeletonLaw ω start t ht) := by
    have h := (integrable_map_measure hF.aestronglyMeasurable
      (measurable_subordinatedDisplacement start).aemeasurable).1 hF
    simpa only [Function.comp_def, timeDisplacementLaw] using h
  change ∫ z, F z ∂(jointClockSkeletonLaw ω start t ht).map
      (fun q => displacement start q.2 q.1) = _
  rw [integral_map (measurable_subordinatedDisplacement start).aemeasurable
    hF.aestronglyMeasurable]
  change ∫ q, F (displacement start q.2 q.1) ∂jointClockSkeletonLaw ω start t ht = _
  rw [jointClockSkeletonLaw, integral_prod _ hcomp]
  rw [ProbabilityTheory.integral_poissonMeasure' hcomp.integral_prod_left]
  apply tsum_congr
  intro k
  rfl

lemma integrable_nat_sq_clock (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) Po(clockRate t ht) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (summable_nat_sq_mul_rateTwoPoissonWeight t).congr
  intro k
  rw [Real.norm_of_nonneg (sq_nonneg (k : ℝ))]
  simp only [rateTwoPoissonWeight, coe_clockRate]
  ring

lemma measurable_sqNorm_subordinated (start : Lattice) :
    Measurable (fun q : ℕ × (ℕ → Choice) => sqNorm (displacement start q.2 q.1)) :=
  (measurable_of_countable sqNorm).comp (measurable_subordinatedDisplacement start)

lemma sqNorm_subordinated_le (start : Lattice) (q : ℕ × (ℕ → Choice)) :
    sqNorm (displacement start q.2 q.1) ≤ (q.1 : ℝ) ^ 2 :=
  sqNorm_path_le (isUnitStepPath_displacement start q.2) q.1

lemma integrable_sqNorm_subordinated (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun q : ℕ × (ℕ → Choice) => sqNorm (displacement start q.2 q.1))
      (jointClockSkeletonLaw ω start t ht) := by
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
      (jointClockSkeletonLaw ω start t ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_sq_clock t ht).comp_fst (skeletonLaw ω start)
  refine hdom.mono' (measurable_sqNorm_subordinated start).aestronglyMeasurable ?_
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_subordinated_le start q

lemma integrable_sqNorm_timeDisplacementLaw (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) : Integrable sqNorm (timeDisplacementLaw ω start t ht) := by
  have h := (integrable_map_measure (measurable_of_countable sqNorm).aestronglyMeasurable
    (measurable_subordinatedDisplacement start).aemeasurable).2
      (integrable_sqNorm_subordinated ω start t ht)
  simpa only [Function.comp_def, timeDisplacementLaw] using h

/-- Pathwise domination by the rate-two clock, integrated against the actual
full-plane quenched displacement law. -/
theorem quenched_sqNorm_le (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    ∫ z, sqNorm z ∂timeDisplacementLaw ω start t ht ≤ (2 * t) ^ 2 + 2 * t := by
  have hcomp := integrable_sqNorm_subordinated ω start t ht
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
      (jointClockSkeletonLaw ω start t ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_sq_clock t ht).comp_fst (skeletonLaw ω start)
  change ∫ z, sqNorm z ∂(jointClockSkeletonLaw ω start t ht).map
      (fun q => displacement start q.2 q.1) ≤ _
  rw [integral_map (measurable_subordinatedDisplacement start).aemeasurable
    (measurable_of_countable sqNorm).aestronglyMeasurable]
  calc
    (∫ q, sqNorm (displacement start q.2 q.1) ∂jointClockSkeletonLaw ω start t ht) ≤
        ∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ^ 2 ∂jointClockSkeletonLaw ω start t ht :=
      integral_mono hcomp hdom (sqNorm_subordinated_le start)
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

/-- The squared displacement also has its exact quenched Poisson mixture. -/
theorem integral_sqNorm_timeDisplacementLaw (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    ∫ z, sqNorm z ∂timeDisplacementLaw ω start t ht =
      ∑' k : ℕ, rateTwoPoissonWeight t k *
        ∫ C, sqNorm (displacement start C k) ∂skeletonLaw ω start := by
  simpa only [smul_eq_mul] using
    integral_timeDisplacementLaw ω start t ht sqNorm
      (integrable_sqNorm_timeDisplacementLaw ω start t ht)

end

end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.currentRate_sum
#print axioms SquareIce.FullPlaneWalk.skeletonLaw_map_frestrictLe
#print axioms SquareIce.FullPlaneWalk.skeletonLaw_map_zero
#print axioms SquareIce.FullPlaneWalk.skeleton_mean_step
#print axioms SquareIce.FullPlaneWalk.integral_oneStepEnvironmentLaw
#print axioms SquareIce.FullPlaneWalk.integral_oneStepEnvironmentLaw_eq_generator
#print axioms SquareIce.FullPlaneWalk.integral_timeEnvironmentLaw
#print axioms SquareIce.FullPlaneWalk.clock_renewal
#print axioms SquareIce.FullPlaneWalk.finitePathLaw_map_displacement
#print axioms SquareIce.FullPlaneWalk.quenched_sqNorm_le
#print axioms SquareIce.FullPlaneWalk.integral_sqNorm_timeDisplacementLaw
