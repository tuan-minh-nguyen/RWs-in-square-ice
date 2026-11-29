/-
Quenched Poisson-subordinated nearest-neighbour walk on a finite square-ice
torus.  The path law is an actual Ionescu--Tulcea trajectory law on outgoing
edge choices.  A separate integer displacement coordinate remembers the
periodic lift.
-/
import SquareIce.Environment.Finite
import SquareIce.Probability.PoissonClock
import Mathlib.CategoryTheory.Countable
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.TorusWalk

noncomputable section

open Environment Environment.Torus

/-- The four directed nearest-neighbour choices: an axis and a sign. -/
abbrev Choice := Fin 2 × Bool

/-- Position on the torus together with its unwrapped integer displacement. -/
abbrev Lift (n : ℕ) := Vertex n × (ℤ × ℤ)

/-- The positive integer coordinate vector in a given axis. -/
def integerStep (i : Fin 2) : ℤ × ℤ := if i = 0 then (1, 0) else (0, 1)

/-- The signed integer step selected by an outgoing-edge choice. -/
def integerJump (c : Choice) : ℤ × ℤ :=
  if c.2 then integerStep c.1 else -integerStep c.1

/-- The corresponding signed step on the torus. -/
def torusJump (n : ℕ) (c : Choice) : Vertex n :=
  if c.2 then step n c.1 else -step n c.1

/-- Apply one selected directed edge to position and displacement. -/
def advance (n : ℕ) (c : Choice) (u : Lift n) : Lift n :=
  (u.1 + torusJump n c, u.2 + integerJump c)

/-- Forward and backward outgoing rates at the current torus vertex. -/
def currentForwardRate (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (x : Vertex n) (i : Fin 2) : ℝ :=
  (uniformData n).forwardRate (x +ᵥ ω) i

/-- The backward rate uses the arrow at `x-e_i`, through the translated environment. -/
def currentBackwardRate (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (x : Vertex n) (i : Fin 2) : ℝ :=
  (uniformData n).backwardRate (x +ᵥ ω) i

/-- Rate of one of the four directed outgoing edges. -/
def currentRate (n : ℕ) [NeZero n] (ω : IceEnvironment n) (x : Vertex n) : Choice → ℝ
  | (i, true) => currentForwardRate n ω x i
  | (i, false) => currentBackwardRate n ω x i

lemma currentForwardRate_nonneg (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (x : Vertex n) (i : Fin 2) : 0 ≤ currentForwardRate n ω x i :=
  (uniformData n).forwardRate_nonneg (uniformData_validArrows n) (x +ᵥ ω) i

lemma currentBackwardRate_nonneg (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (x : Vertex n) (i : Fin 2) : 0 ≤ currentBackwardRate n ω x i :=
  (uniformData n).backwardRate_nonneg (uniformData_validArrows n) (x +ᵥ ω) i

lemma currentRate_nonneg (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (x : Vertex n) (c : Choice) : 0 ≤ currentRate n ω x c := by
  rcases c with ⟨i, b⟩
  cases b <;> simp only [currentRate]
  · exact currentBackwardRate_nonneg n ω x i
  · exact currentForwardRate_nonneg n ω x i

/-- Ice conservation is exactly the total-rate-two property used by the clock. -/
lemma currentRate_sum (n : ℕ) [NeZero n] (ω : IceEnvironment n) (x : Vertex n) :
    ∑ c : Choice, currentRate n ω x c = 2 := by
  rw [Fintype.sum_prod_type]
  have h := uniform_total_exit_rate n (x +ᵥ ω)
  simpa only [Fintype.sum_bool, currentRate, currentForwardRate, currentBackwardRate] using h

/-- The paper's quenched generator on a fixed finite torus environment. -/
def quenchedGenerator (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (f : Vertex n → ℝ) (x : Vertex n) : ℝ :=
  ∑ c : Choice, currentRate n ω x c * (f (x + torusJump n c) - f x)

/-- This is literally the displayed forward/backward quenched generator. -/
theorem quenchedGenerator_eq_paper (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (f : Vertex n → ℝ) (x : Vertex n) :
    quenchedGenerator n ω f x =
      ∑ i, (currentForwardRate n ω x i * (f (x + step n i) - f x) +
        currentBackwardRate n ω x i * (f (x - step n i) - f x)) := by
  rw [quenchedGenerator, Fintype.sum_prod_type]
  simp [torusJump, currentRate, sub_eq_add_neg]

/-- The embedded chain is exactly uniformization at total rate two. -/
theorem skeleton_mean_step (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (f : Vertex n → ℝ) (x : Vertex n) :
    ∑ c : Choice, (currentRate n ω x c / 2) * f (x + torusJump n c) =
      f x + quenchedGenerator n ω f x / 2 := by
  have hdiff :
      quenchedGenerator n ω f x =
        (∑ c : Choice, currentRate n ω x c * f (x + torusJump n c)) - 2 * f x := by
    rw [quenchedGenerator]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, currentRate_sum]
  rw [hdiff]
  calc
    ∑ c : Choice, (currentRate n ω x c / 2) * f (x + torusJump n c) =
        (1 / 2 : ℝ) * ∑ c : Choice, currentRate n ω x c * f (x + torusJump n c) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = f x + (((∑ c : Choice, currentRate n ω x c * f (x + torusJump n c)) - 2 * f x) / 2) := by
      ring

/-- Division by two turns the outgoing rates into an embedded-skeleton PMF. -/
lemma currentRate_half_sum (n : ℕ) [NeZero n] (ω : IceEnvironment n) (x : Vertex n) :
    ∑ c : Choice, currentRate n ω x c / 2 = 1 := by
  rw [← Finset.sum_div, currentRate_sum]
  norm_num

/-- Probability of each outgoing choice in the discrete skeleton. -/
def choiceWeight (n : ℕ) [NeZero n] (ω : IceEnvironment n) (x : Vertex n)
    (c : Choice) : ℝ≥0∞ := ENNReal.ofReal (currentRate n ω x c / 2)

lemma choiceWeight_sum (n : ℕ) [NeZero n] (ω : IceEnvironment n) (x : Vertex n) :
    ∑ c : Choice, choiceWeight n ω x c = 1 := by
  change ∑ c : Choice, ENNReal.ofReal (currentRate n ω x c / 2) = 1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => div_nonneg (currentRate_nonneg n ω x c) (by norm_num)),
    currentRate_half_sum]
  exact ENNReal.ofReal_one

/-- The actual outgoing-edge choice distribution, not a symmetrized kernel. -/
noncomputable def choicePMF (n : ℕ) [NeZero n] (ω : IceEnvironment n) (x : Vertex n) :
    PMF Choice :=
  PMF.ofFintype (choiceWeight n ω x) (choiceWeight_sum n ω x)

@[simp] lemma choicePMF_apply (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (x : Vertex n) (c : Choice) :
    choicePMF n ω x c = ENNReal.ofReal (currentRate n ω x c / 2) := rfl

/-- The folded skeleton state.  At step `k+1`, choice `C k` is crossed. -/
def walkState (n : ℕ) (start : Vertex n) (C : ℕ → Choice) : ℕ → Lift n
  | 0 => (start, 0)
  | k + 1 => advance n (C k) (walkState n start C k)

@[simp] lemma walkState_zero (n : ℕ) (start : Vertex n) (C : ℕ → Choice) :
    walkState n start C 0 = (start, 0) := rfl

@[simp] lemma walkState_succ (n : ℕ) (start : Vertex n) (C : ℕ → Choice) (k : ℕ) :
    walkState n start C (k + 1) = advance n (C k) (walkState n start C k) := rfl

/-- Displacement of the nearest-neighbour skeleton in the periodic lift. -/
def displacement (n : ℕ) (start : Vertex n) (C : ℕ → Choice) (k : ℕ) : ℤ × ℤ :=
  (walkState n start C k).2

lemma displacement_zero (n : ℕ) (start : Vertex n) (C : ℕ → Choice) :
    displacement n start C 0 = 0 := rfl

lemma displacement_succ (n : ℕ) (start : Vertex n) (C : ℕ → Choice) (k : ℕ) :
    displacement n start C (k + 1) = displacement n start C k + integerJump (C k) := rfl

@[simp] lemma sqNorm_integerStep (i : Fin 2) : sqNorm (integerStep i) = 1 := by
  fin_cases i <;> norm_num [integerStep, sqNorm]

@[simp] lemma sqNorm_integerJump (c : Choice) : sqNorm (integerJump c) = 1 := by
  rcases c with ⟨i, b⟩
  have hneg (z : ℤ × ℤ) : sqNorm (-z) = sqNorm z := by simp [sqNorm]
  cases b <;> simp [integerJump, hneg]

lemma sqNorm_displacement_increment (n : ℕ) (start : Vertex n) (C : ℕ → Choice) (k : ℕ) :
    sqNorm (displacement n start C (k + 1) - displacement n start C k) = 1 := by
  rw [displacement_succ, add_sub_cancel_left, sqNorm_integerJump]

/-- Every realization is a unit-step path; this is not merely an a.s. support statement. -/
lemma isUnitStepPath_displacement (n : ℕ) (start : Vertex n) (C : ℕ → Choice) :
    IsUnitStepPath (displacement n start C) :=
  ⟨displacement_zero n start C, sqNorm_displacement_increment n start C⟩

/-- Exact sum-of-jumps representation of skeleton displacement. -/
lemma displacement_eq_sum (n : ℕ) (start : Vertex n) (C : ℕ → Choice) (k : ℕ) :
    displacement n start C k = ∑ j ∈ range k, integerJump (C j) := by
  induction k with
  | zero => simp [displacement_zero]
  | succ k ih => rw [displacement_succ, ih, sum_range_succ]

/-- Splitting displacement into an initial segment and a later increment. -/
lemma displacement_add (n : ℕ) (start : Vertex n) (C : ℕ → Choice) (m k : ℕ) :
    displacement n start C (m + k) = displacement n start C m +
      ∑ j ∈ range k, integerJump (C (m + j)) := by
  rw [displacement_eq_sum, Finset.sum_range_add, displacement_eq_sum]

/-- Extend the finitely many choices available to an Ionescu--Tulcea prefix. -/
def prefixChoices {k : ℕ} (h : (i : Iic k) → Choice) : ℕ → Choice :=
  fun j => if hj : j ≤ k then h ⟨j, mem_Iic.2 hj⟩ else (0, false)

/-- Current state seen by the next-choice kernel after the choices through time `k`. -/
def prefixState (n : ℕ) (start : Vertex n) {k : ℕ} (h : (i : Iic k) → Choice) : Lift n :=
  walkState n start (prefixChoices h) (k + 1)

/-- The Markov kernel for the next outgoing-edge choice. -/
noncomputable def nextChoiceKernel (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (k : ℕ) : Kernel ((i : Iic k) → Choice) Choice :=
  Kernel.ofFunOfCountable (fun h => (choicePMF n ω (prefixState n start h).1).toMeasure)

instance nextChoiceKernel_isMarkov (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (k : ℕ) : IsMarkovKernel (nextChoiceKernel n ω start k) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (choicePMF n ω (prefixState n start h).1).toMeasure
    infer_instance

/-- Full quenched law of the outgoing-choice sequence, started at `start`. -/
noncomputable def skeletonLaw (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) : Measure (ℕ → Choice) :=
  Kernel.trajMeasure (choicePMF n ω start).toMeasure (nextChoiceKernel n ω start)

instance skeletonLaw_isProbability (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) : IsProbabilityMeasure (skeletonLaw n ω start) := by
  unfold skeletonLaw
  infer_instance

/-- Finite-skeleton Markov/renewal composition, specialized to the ice walk. -/
theorem skeleton_renewal (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel n ω start) b c ∘ₖ
      Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel n ω start) a b =
        Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel n ω start) a c :=
  @Kernel.partialTraj_comp_partialTraj (fun _ => Choice) (fun _ => inferInstance)
    a b c (nextChoiceKernel n ω start) hab hbc

/-- The conditional next-choice law is exactly the outgoing rates divided by two. -/
theorem nextChoiceKernel_apply (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (k : ℕ) (h : (i : Iic k) → Choice) (A : Set Choice) :
    nextChoiceKernel n ω start k h A = (choicePMF n ω (prefixState n start h).1).toMeasure A := rfl

/-- Fixed-time measurability of the folded skeleton state. -/
lemma measurable_walkState (n : ℕ) [NeZero n] (start : Vertex n) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => walkState n start C k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      exact (measurable_of_countable
        (fun q : Choice × Lift n => advance n q.1 q.2)).comp
          ((measurable_pi_apply k).prodMk ih)

lemma measurable_walkPath (n : ℕ) [NeZero n] (start : Vertex n) :
    Measurable (fun C : ℕ → Choice => walkState n start C) :=
  measurable_pi_lambda _ (measurable_walkState n start)

/-- Evaluation of a path at a random natural index is measurable. -/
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

lemma measurable_subordinatedState (n : ℕ) [NeZero n] (start : Vertex n) :
    Measurable (fun q : ℕ × (ℕ → Choice) => walkState n start q.2 q.1) := by
  exact measurable_nat_eval.comp
    (measurable_fst.prodMk ((measurable_walkPath n start).comp measurable_snd))

lemma measurable_subordinatedDisplacement (n : ℕ) [NeZero n] (start : Vertex n) :
    Measurable (fun q : ℕ × (ℕ → Choice) => displacement n start q.2 q.1) :=
  measurable_snd.comp (measurable_subordinatedState n start)

/-- Rate parameter `2t`, kept in `ℝ≥0` for Mathlib's Poisson measure. -/
def clockRate (t : ℝ) (ht : 0 ≤ t) : ℝ≥0 := ⟨2 * t, mul_nonneg (by norm_num) ht⟩

@[simp] lemma coe_clockRate (t : ℝ) (ht : 0 ≤ t) : (clockRate t ht : ℝ) = 2 * t := rfl

lemma poisson_clockRate_real_singleton (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    Po(clockRate t ht).real {k} = rateTwoPoissonWeight t k := by
  rw [ProbabilityTheory.poissonMeasure_real_singleton]
  rfl

/-- Joint law of the independent Poisson clock and quenched skeleton choices. -/
noncomputable def jointClockSkeletonLaw (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) : Measure (ℕ × (ℕ → Choice)) :=
  Po(clockRate t ht).prod (skeletonLaw n ω start)

instance jointClockSkeletonLaw_isProbability (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (jointClockSkeletonLaw n ω start t ht) := by
  unfold jointClockSkeletonLaw
  infer_instance

/-- Actual time-`t` full-state law: sample `N`, then fold exactly `N` skeleton choices. -/
noncomputable def timeStateLaw (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) : Measure (Lift n) :=
  (jointClockSkeletonLaw n ω start t ht).map
    (fun q => walkState n start q.2 q.1)

/-- Actual time-`t` lifted displacement law. -/
noncomputable def timeDisplacementLaw (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) : Measure (ℤ × ℤ) :=
  (jointClockSkeletonLaw n ω start t ht).map
    (fun q => displacement n start q.2 q.1)

instance timeStateLaw_isProbability (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (timeStateLaw n ω start t ht) :=
  Measure.isProbabilityMeasure_map (measurable_subordinatedState n start).aemeasurable

instance timeDisplacementLaw_isProbability (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (timeDisplacementLaw n ω start t ht) :=
  Measure.isProbabilityMeasure_map (measurable_subordinatedDisplacement n start).aemeasurable

/-! ## Finite-dimensional trajectory laws with independent Poisson increments -/

/-- Independent Poisson counts for the successive durations `d`. -/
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

/-- Elapsed observation time, i.e. the sum of the durations through `j`. -/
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
noncomputable def finiteJointLaw (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Measure ((Fin m → ℕ) × (ℕ → Choice)) :=
  (incrementPoissonLaw d hd).prod (skeletonLaw n ω start)

instance finiteJointLaw_isProbability (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    IsProbabilityMeasure (finiteJointLaw n ω start d hd) := by
  unfold finiteJointLaw
  infer_instance

/-- The actual finite path obtained by applying cumulative jump counts to the skeleton. -/
def finitePathDisplacement (n : ℕ) (start : Vertex n) {m : ℕ}
    (q : (Fin m → ℕ) × (ℕ → Choice)) (j : Fin m) : ℤ × ℤ :=
  displacement n start q.2 (countThrough q.1 j)

lemma measurable_finitePathDisplacement_at (n : ℕ) [NeZero n] (start : Vertex n)
    {m : ℕ} (j : Fin m) :
    Measurable (fun q : (Fin m → ℕ) × (ℕ → Choice) => finitePathDisplacement n start q j) := by
  exact measurable_snd.comp (measurable_nat_eval.comp
    (((measurable_countThrough j).comp measurable_fst).prodMk
      ((measurable_walkPath n start).comp measurable_snd)))

lemma measurable_finitePathDisplacement (n : ℕ) [NeZero n] (start : Vertex n) {m : ℕ} :
    Measurable (fun q : (Fin m → ℕ) × (ℕ → Choice) => finitePathDisplacement n start q) :=
  measurable_pi_lambda _ (measurable_finitePathDisplacement_at n start)

/-- Finite-dimensional quenched trajectory law at the ordered elapsed times `elapsedTime d`. -/
noncomputable def finiteDisplacementLaw (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Measure (Fin m → (ℤ × ℤ)) :=
  (finiteJointLaw n ω start d hd).map (finitePathDisplacement n start)

instance finiteDisplacementLaw_isProbability (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    IsProbabilityMeasure (finiteDisplacementLaw n ω start d hd) :=
  Measure.isProbabilityMeasure_map (measurable_finitePathDisplacement n start).aemeasurable

/-- Every coordinate of every finite-dimensional realization is an exact skeleton prefix. -/
theorem finitePathDisplacement_eq_sum (n : ℕ) [NeZero n] (start : Vertex n) {m : ℕ}
    (q : (Fin m → ℕ) × (ℕ → Choice)) (j : Fin m) :
    finitePathDisplacement n start q j =
      ∑ k ∈ range (countThrough q.1 j), integerJump (q.2 k) :=
  displacement_eq_sum n start q.2 (countThrough q.1 j)

/-- Poisson additivity supplies the clock part of Markov/renewal composition. -/
theorem clock_renewal {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Po(clockRate s hs) ∗ Po(clockRate t ht) = Po(clockRate (s + t) (add_nonneg hs ht)) := by
  rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure]
  congr 1
  apply Subtype.ext
  change 2 * s + 2 * t = 2 * (s + t)
  ring

/-- Pathwise identity behind the time law: displacement is the sum of its first `N` jumps. -/
theorem subordinated_displacement_eq_sum (n : ℕ) [NeZero n] (start : Vertex n)
    (q : ℕ × (ℕ → Choice)) :
    displacement n start q.2 q.1 = ∑ j ∈ range q.1, integerJump (q.2 j) :=
  displacement_eq_sum n start q.2 q.1

/-- Exact Poisson expansion of any integrable quenched observable. -/
theorem integral_timeDisplacementLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) [NeZero n] (ω : IceEnvironment n) (start : Vertex n)
    (t : ℝ) (ht : 0 ≤ t) (F : (ℤ × ℤ) → E)
    (hF : Integrable F (timeDisplacementLaw n ω start t ht)) :
    ∫ z, F z ∂timeDisplacementLaw n ω start t ht =
      ∑' k : ℕ, rateTwoPoissonWeight t k •
        ∫ C, F (displacement n start C k) ∂skeletonLaw n ω start := by
  have hcomp : Integrable
      (fun q : ℕ × (ℕ → Choice) => F (displacement n start q.2 q.1))
      (jointClockSkeletonLaw n ω start t ht) := by
    have h := (integrable_map_measure hF.aestronglyMeasurable
      (measurable_subordinatedDisplacement n start).aemeasurable).1 hF
    simpa only [Function.comp_def, timeDisplacementLaw] using h
  change ∫ z, F z ∂(jointClockSkeletonLaw n ω start t ht).map
      (fun q => displacement n start q.2 q.1) = _
  rw [integral_map (measurable_subordinatedDisplacement n start).aemeasurable
    hF.aestronglyMeasurable]
  change ∫ q, F (displacement n start q.2 q.1) ∂jointClockSkeletonLaw n ω start t ht = _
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

lemma measurable_sqNorm_subordinated (n : ℕ) [NeZero n] (start : Vertex n) :
    Measurable (fun q : ℕ × (ℕ → Choice) => sqNorm (displacement n start q.2 q.1)) :=
  (measurable_of_countable sqNorm).comp (measurable_subordinatedDisplacement n start)

lemma sqNorm_subordinated_le (n : ℕ) [NeZero n] (start : Vertex n)
    (q : ℕ × (ℕ → Choice)) :
    sqNorm (displacement n start q.2 q.1) ≤ (q.1 : ℝ) ^ 2 :=
  sqNorm_path_le (isUnitStepPath_displacement n start q.2) q.1

lemma integrable_sqNorm_subordinated (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun q : ℕ × (ℕ → Choice) => sqNorm (displacement n start q.2 q.1))
      (jointClockSkeletonLaw n ω start t ht) := by
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
      (jointClockSkeletonLaw n ω start t ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_sq_clock t ht).comp_fst (skeletonLaw n ω start)
  refine hdom.mono' (measurable_sqNorm_subordinated n start).aestronglyMeasurable ?_
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_subordinated_le n start q

lemma integrable_sqNorm_timeDisplacementLaw (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) :
    Integrable sqNorm (timeDisplacementLaw n ω start t ht) := by
  have h := (integrable_map_measure (measurable_of_countable sqNorm).aestronglyMeasurable
    (measurable_subordinatedDisplacement n start).aemeasurable).2
      (integrable_sqNorm_subordinated n ω start t ht)
  simpa only [Function.comp_def, timeDisplacementLaw] using h

/-- Finite-volume quenched second-moment bound with the exact rate-two constants. -/
theorem quenched_sqNorm_le (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) :
    ∫ z, sqNorm z ∂timeDisplacementLaw n ω start t ht ≤ (2 * t) ^ 2 + 2 * t := by
  have hcomp := integrable_sqNorm_subordinated n ω start t ht
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ) ^ 2)
      (jointClockSkeletonLaw n ω start t ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_sq_clock t ht).comp_fst (skeletonLaw n ω start)
  change ∫ z, sqNorm z ∂(jointClockSkeletonLaw n ω start t ht).map
    (fun q => displacement n start q.2 q.1) ≤ _
  rw [integral_map (measurable_subordinatedDisplacement n start).aemeasurable
    (measurable_of_countable sqNorm).aestronglyMeasurable]
  calc
    (∫ q, sqNorm (displacement n start q.2 q.1) ∂jointClockSkeletonLaw n ω start t ht) ≤
        ∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ^ 2 ∂jointClockSkeletonLaw n ω start t ht :=
      integral_mono hcomp hdom (sqNorm_subordinated_le n start)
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

/-- The squared displacement also has its exact quenched Poisson-mixture formula. -/
theorem integral_sqNorm_timeDisplacementLaw (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) (ht : 0 ≤ t) :
    ∫ z, sqNorm z ∂timeDisplacementLaw n ω start t ht =
      ∑' k : ℕ, rateTwoPoissonWeight t k *
        ∫ C, sqNorm (displacement n start C k) ∂skeletonLaw n ω start := by
  simpa only [smul_eq_mul] using
    integral_timeDisplacementLaw n ω start t ht sqNorm
      (integrable_sqNorm_timeDisplacementLaw n ω start t ht)

end

end SquareIce.TorusWalk
