import Mathlib.Analysis.Calculus.ParametricIntegral
import SquareIce.Probability.Walk.IncrementStationarity

/-!
# Delayed full-plane skeleton second moments

We differentiate the genuine annealed delayed characteristic twice.  The outer
parametric integration does not assume joint measurability of the path kernel:
characteristics are first rewritten as explicit kernel iterates.  Derivative
integrands are then measurable as limits of measurable difference quotients.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce.Environment
open SquareIce.Environment.Torus

set_option maxHeartbeats 800000

/-- A pointwise real derivative of measurable parameter slices is measurable.
The proof uses only difference quotients along `1/(n+1)`. -/
lemma measurable_of_hasDerivAt_pointwise {α : Type*} [MeasurableSpace α]
    (Q : ℝ → α → ℂ) (u : ℝ) (Q' : α → ℂ)
    (hQ : ∀ s, Measurable (Q s))
    (hderiv : ∀ x, HasDerivAt (fun s => Q s x) (Q' x) u) :
    Measurable Q' := by
  let v : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hv : Tendsto v atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards with n
      change v n ≠ 0
      dsimp [v]
      positivity
  let S : ℕ → α → ℂ := fun n x => (v n)⁻¹ • (Q (u + v n) x - Q u x)
  have hSmeas (n : ℕ) : Measurable (S n) :=
    ((hQ (u + v n)).sub (hQ u)).const_smul (v n)⁻¹
  apply measurable_of_tendsto_metrizable hSmeas
  rw [tendsto_pi_nhds]
  intro x
  have h := (hderiv x).tendsto_slope_zero.comp hv
  simpa only [S, Function.comp_def] using h

lemma measurable_delayedDisplacement_fullPlane (start : Lattice) (a b : ℕ) :
    Measurable (fun C : ℕ → Choice =>
      displacement start C (a + b) - displacement start C a) :=
  (measurable_displacement start (a + b)).sub (measurable_displacement start a)

lemma isUnitStepPath_delayedFullPlane (start : Lattice) (C : ℕ → Choice) (a : ℕ) :
    IsUnitStepPath (fun b =>
      displacement start C (a + b) - displacement start C a) := by
  constructor
  · simp
  · intro b
    dsimp only
    have hab : a + (b + 1) = (a + b) + 1 := by omega
    rw [hab, displacement_succ]
    have hz : displacement start C (a + b) + spatialJump (C (a + b)) -
        displacement start C a - (displacement start C (a + b) - displacement start C a) =
        spatialJump (C (a + b)) := by abel
    rw [hz, sqNorm_spatialJump]

lemma sqNorm_delayedFullPlane_le (start : Lattice) (C : ℕ → Choice) (a b : ℕ) :
    sqNorm (displacement start C (a + b) - displacement start C a) ≤ (b : ℝ) ^ 2 :=
  sqNorm_path_le (isUnitStepPath_delayedFullPlane start C a) b

lemma abs_delayedCoordinateFullPlane_le (i : Axis) (start : Lattice)
    (C : ℕ → Choice) (a b : ℕ) :
    |(displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℝ)| ≤ (b : ℝ) := by
  apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_delayedFullPlane_le start C a b)

/-- First coordinate derivative of a delayed full-plane characteristic. -/
noncomputable def fullPlaneDelayedSkeletonPhaseFirst
    (ω : Environment) (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) : ℂ :=
  ∫ C, (displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) *
    Complex.I * displacementPhase p
      (displacement start C (a + b) - displacement start C a)
    ∂skeletonLaw ω start

/-- Second coordinate derivative of a delayed full-plane characteristic. -/
noncomputable def fullPlaneDelayedSkeletonPhaseSecond
    (ω : Environment) (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) : ℂ :=
  ∫ C, ((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
    ((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
    displacementPhase p (displacement start C (a + b) - displacement start C a)
    ∂skeletonLaw ω start

lemma measurable_fullPlaneDelayedSkeletonPhaseFirst
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) :
    Measurable (fun C : ℕ → Choice =>
      (displacementCoordinate i
        (displacement start C (a + b) - displacement start C a) : ℂ) *
      Complex.I * displacementPhase p
        (displacement start C (a + b) - displacement start C a)) :=
  (measurable_of_countable (fun z : Lattice =>
    (displacementCoordinate i z : ℂ) * Complex.I * displacementPhase p z)).comp
    (measurable_delayedDisplacement_fullPlane start a b)

lemma measurable_fullPlaneDelayedSkeletonPhaseSecond
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) :
    Measurable (fun C : ℕ → Choice =>
      ((displacementCoordinate i
        (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
      ((displacementCoordinate i
        (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
      displacementPhase p (displacement start C (a + b) - displacement start C a)) :=
  (measurable_of_countable (fun z : Lattice =>
    ((displacementCoordinate i z : ℂ) * Complex.I) *
      ((displacementCoordinate i z : ℂ) * Complex.I) * displacementPhase p z)).comp
    (measurable_delayedDisplacement_fullPlane start a b)

lemma integrable_fullPlaneDelayedSkeletonPhase (ω : Environment)
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) :
    Integrable (fun C => displacementPhase p
      (displacement start C (a + b) - displacement start C a))
      (skeletonLaw ω start) := by
  apply Integrable.of_bound ((measurable_of_countable (displacementPhase p)).comp
    (measurable_delayedDisplacement_fullPlane start a b)).aestronglyMeasurable 1
  filter_upwards with C
  exact (norm_displacementPhase p _).le

lemma integrable_fullPlaneDelayedSkeletonPhaseFirst (ω : Environment)
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) :
    Integrable (fun C => (displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) *
    Complex.I * displacementPhase p
      (displacement start C (a + b) - displacement start C a))
      (skeletonLaw ω start) := by
  apply Integrable.of_bound
    (measurable_fullPlaneDelayedSkeletonPhaseFirst start a b p i).aestronglyMeasurable (b : ℝ)
  filter_upwards with C
  rw [norm_mul, norm_mul, norm_displacementPhase, mul_one, Complex.norm_intCast,
    Complex.norm_I, mul_one]
  exact abs_delayedCoordinateFullPlane_le i start C a b

lemma integrable_fullPlaneDelayedSkeletonPhaseSecond (ω : Environment)
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) :
    Integrable (fun C => ((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
    ((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
    displacementPhase p (displacement start C (a + b) - displacement start C a))
      (skeletonLaw ω start) := by
  apply Integrable.of_bound
    (measurable_fullPlaneDelayedSkeletonPhaseSecond start a b p i).aestronglyMeasurable
    ((b : ℝ) ^ 2)
  filter_upwards with C
  rw [norm_mul, norm_mul, norm_mul, norm_displacementPhase, mul_one,
    Complex.norm_intCast, Complex.norm_I, mul_one]
  have h := abs_delayedCoordinateFullPlane_le i start C a b
  simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma norm_fullPlaneDelayedSkeletonPhaseFirst_le (ω : Environment)
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) :
    ‖fullPlaneDelayedSkeletonPhaseFirst ω start a b p i‖ ≤ (b : ℝ) := by
  unfold fullPlaneDelayedSkeletonPhaseFirst
  have h := norm_integral_le_of_norm_le_const
    (μ := skeletonLaw ω start) (C := (b : ℝ)) (f := fun C =>
      (displacementCoordinate i
        (displacement start C (a + b) - displacement start C a) : ℂ) *
      Complex.I * displacementPhase p
        (displacement start C (a + b) - displacement start C a))
  specialize h (by
    filter_upwards with C
    rw [norm_mul, norm_mul, norm_displacementPhase, mul_one, Complex.norm_intCast,
      Complex.norm_I, mul_one]
    exact abs_delayedCoordinateFullPlane_le i start C a b)
  simpa using h

lemma norm_fullPlaneDelayedSkeletonPhaseSecond_le (ω : Environment)
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) :
    ‖fullPlaneDelayedSkeletonPhaseSecond ω start a b p i‖ ≤ (b : ℝ) ^ 2 := by
  unfold fullPlaneDelayedSkeletonPhaseSecond
  have h := norm_integral_le_of_norm_le_const
    (μ := skeletonLaw ω start) (C := (b : ℝ) ^ 2) (f := fun C =>
      ((displacementCoordinate i
        (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
      ((displacementCoordinate i
        (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
      displacementPhase p (displacement start C (a + b) - displacement start C a))
  specialize h (by
    filter_upwards with C
    rw [norm_mul, norm_mul, norm_mul, norm_displacementPhase, mul_one,
      Complex.norm_intCast, Complex.norm_I, mul_one]
    have hb := abs_delayedCoordinateFullPlane_le i start C a b
    simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2)
  simpa using h

lemma hasDerivAt_integral_fullPlaneDelayedSkeletonPhase
    (ω : Environment) (start : Lattice) (a b : ℕ) (p : Axis → ℝ)
    (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ C, displacementPhase (Function.update p i s)
      (displacement start C (a + b) - displacement start C a) ∂skeletonLaw ω start)
      (fullPlaneDelayedSkeletonPhaseFirst ω start a b (Function.update p i u) i) u := by
  let F : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    displacementPhase (Function.update p i s)
      (displacement start C (a + b) - displacement start C a)
  let F' : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    (displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I *
    displacementPhase (Function.update p i s)
      (displacement start C (a + b) - displacement start C a)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := skeletonLaw ω start) (F := F) (F' := F')
    (bound := fun _ : ℕ → Choice => (b : ℝ))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  specialize h (by
    filter_upwards with s
    exact ((measurable_of_countable (displacementPhase (Function.update p i s))).comp
      (measurable_delayedDisplacement_fullPlane start a b)).aestronglyMeasurable)
  specialize h (integrable_fullPlaneDelayedSkeletonPhase ω start a b (Function.update p i u))
  specialize h (integrable_fullPlaneDelayedSkeletonPhaseFirst ω start a b
    (Function.update p i u) i).1
  specialize h (by
    filter_upwards with C
    intro s _
    dsimp [F']
    rw [norm_mul, norm_mul, norm_displacementPhase, mul_one, Complex.norm_intCast,
      Complex.norm_I, mul_one]
    exact abs_delayedCoordinateFullPlane_le i start C a b)
  specialize h (integrable_const (b : ℝ))
  specialize h (by
    filter_upwards with C
    intro s _
    exact hasDerivAt_displacementPhase_update p i
      (displacement start C (a + b) - displacement start C a) s)
  exact h.2

lemma hasDerivAt_fullPlaneDelayedSkeletonPhaseFirst
    (ω : Environment) (start : Lattice) (a b : ℕ) (p : Axis → ℝ)
    (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => fullPlaneDelayedSkeletonPhaseFirst ω start a b
      (Function.update p i s) i)
      (fullPlaneDelayedSkeletonPhaseSecond ω start a b (Function.update p i u) i) u := by
  let F : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    (displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I *
    displacementPhase (Function.update p i s)
      (displacement start C (a + b) - displacement start C a)
  let F' : ℝ → (ℕ → Choice) → ℂ := fun s C =>
    ((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
    ((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I) *
    displacementPhase (Function.update p i s)
      (displacement start C (a + b) - displacement start C a)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := skeletonLaw ω start) (F := F) (F' := F')
    (bound := fun _ : ℕ → Choice => ((b : ℝ) ^ 2))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  specialize h (by
    filter_upwards with s
    exact (integrable_fullPlaneDelayedSkeletonPhaseFirst ω start a b
      (Function.update p i s) i).1)
  specialize h (integrable_fullPlaneDelayedSkeletonPhaseFirst ω start a b
    (Function.update p i u) i)
  specialize h (integrable_fullPlaneDelayedSkeletonPhaseSecond ω start a b
    (Function.update p i u) i).1
  specialize h (by
    filter_upwards with C
    intro s _
    dsimp [F']
    rw [norm_mul, norm_mul, norm_mul, norm_displacementPhase, mul_one,
      Complex.norm_intCast, Complex.norm_I, mul_one]
    have hb := abs_delayedCoordinateFullPlane_le i start C a b
    simpa only [pow_two, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2)
  specialize h (integrable_const ((b : ℝ) ^ 2))
  specialize h (by
    filter_upwards with C
    intro s _
    have hd := hasDerivAt_displacementPhase_update p i
      (displacement start C (a + b) - displacement start C a) s
    have hc := hd.const_mul
      ((displacementCoordinate i
        (displacement start C (a + b) - displacement start C a) : ℂ) * Complex.I)
    simpa only [F, F', mul_assoc] using hc)
  exact h.2

lemma fullPlaneDelayedPhase_eq_kernel_iterate (ω : Environment) (start : Lattice)
    (a b : ℕ) (p : Axis → ℝ) :
    (∫ C, displacementPhase p
      (displacement start C (a + b) - displacement start C a) ∂skeletonLaw ω start) =
      (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) a)
        ((Nat.iterate (fullPlaneTiltKernel p) b) (fun _ : Environment => (1 : ℂ)))
        (translate start ω) := by
  have h := fullPlaneDelayedCharacteristic_eq_kernel_iterate ω start a b p
    (F := fun _ : Environment => (1 : ℂ)) measurable_const (B := 1) (by intro; simp)
  simpa only [fullPlaneDelayedCharacteristic, mul_one] using h

lemma norm_fullPlaneDelayedPhase_le (ω : Environment) (start : Lattice)
    (a b : ℕ) (p : Axis → ℝ) :
    ‖∫ C, displacementPhase p
      (displacement start C (a + b) - displacement start C a) ∂skeletonLaw ω start‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const
    (μ := skeletonLaw ω start) (C := (1 : ℝ)) (f := fun C =>
      displacementPhase p (displacement start C (a + b) - displacement start C a))
  specialize h (by filter_upwards with C; exact (norm_displacementPhase p _).le)
  simpa using h

lemma measurable_fullPlaneDelayedPhase_environment (start : Lattice)
    (a b : ℕ) (p : Axis → ℝ) :
    Measurable (fun ω => ∫ C, displacementPhase p
      (displacement start C (a + b) - displacement start C a) ∂skeletonLaw ω start) := by
  let one : Environment → ℂ := fun _ => 1
  have hG : Measurable (Nat.iterate (fullPlaneTiltKernel p) b one) :=
    measurable_fullPlaneTiltKernel_iterate measurable_const p b
  have hU : Measurable (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) a
      (Nat.iterate (fullPlaneTiltKernel p) b one)) :=
    measurable_fullPlaneTiltKernel_iterate hG (fun _ => 0) a
  have ht := hU.comp (measurable_translate start)
  rw [show (fun ω => ∫ C, displacementPhase p
      (displacement start C (a + b) - displacement start C a) ∂skeletonLaw ω start) =
      (fun ω => (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) a)
        ((Nat.iterate (fullPlaneTiltKernel p) b) one) (translate start ω)) from by
    funext ω
    exact fullPlaneDelayedPhase_eq_kernel_iterate ω start a b p]
  exact ht

lemma measurable_fullPlaneDelayedSkeletonPhaseFirst_environment
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    Measurable (fun ω => fullPlaneDelayedSkeletonPhaseFirst ω start a b
      (Function.update p i u) i) := by
  let Q : ℝ → Environment → ℂ := fun s ω => ∫ C,
    displacementPhase (Function.update p i s)
      (displacement start C (a + b) - displacement start C a) ∂skeletonLaw ω start
  let Q' : Environment → ℂ := fun ω => fullPlaneDelayedSkeletonPhaseFirst ω start a b
    (Function.update p i u) i
  apply measurable_of_hasDerivAt_pointwise Q u Q'
  · intro s
    exact measurable_fullPlaneDelayedPhase_environment start a b (Function.update p i s)
  · intro ω
    exact hasDerivAt_integral_fullPlaneDelayedSkeletonPhase ω start a b p i u

lemma measurable_fullPlaneDelayedSkeletonPhaseSecond_environment
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) (u : ℝ) :
    Measurable (fun ω => fullPlaneDelayedSkeletonPhaseSecond ω start a b
      (Function.update p i u) i) := by
  let Q : ℝ → Environment → ℂ := fun s ω => fullPlaneDelayedSkeletonPhaseFirst ω start a b
    (Function.update p i s) i
  let Q' : Environment → ℂ := fun ω => fullPlaneDelayedSkeletonPhaseSecond ω start a b
    (Function.update p i u) i
  apply measurable_of_hasDerivAt_pointwise Q u Q'
  · intro s
    exact measurable_fullPlaneDelayedSkeletonPhaseFirst_environment start a b p i s
  · intro ω
    exact hasDerivAt_fullPlaneDelayedSkeletonPhaseFirst ω start a b p i u

/-- Annealed delayed characteristic, with final observable one. -/
noncomputable def fullPlaneAnnealedDelayedCharacteristic (D : StationaryModel)
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) : ℂ :=
  ∫ ω, (∫ C, displacementPhase p
    (displacement start C (a + b) - displacement start C a) ∂skeletonLaw ω start) ∂D.π

noncomputable def fullPlaneAnnealedDelayedPhaseFirst (D : StationaryModel)
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) : ℂ :=
  ∫ ω, fullPlaneDelayedSkeletonPhaseFirst ω start a b p i ∂D.π

noncomputable def fullPlaneAnnealedDelayedPhaseSecond (D : StationaryModel)
    (start : Lattice) (a b : ℕ) (p : Axis → ℝ) (i : Axis) : ℂ :=
  ∫ ω, fullPlaneDelayedSkeletonPhaseSecond ω start a b p i ∂D.π

lemma hasDerivAt_fullPlaneAnnealedDelayedCharacteristic
    (D : StationaryModel) (start : Lattice) (a b : ℕ) (p : Axis → ℝ)
    (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => fullPlaneAnnealedDelayedCharacteristic D start a b
      (Function.update p i s))
      (fullPlaneAnnealedDelayedPhaseFirst D start a b (Function.update p i u) i) u := by
  let F : ℝ → Environment → ℂ := fun s ω => ∫ C,
    displacementPhase (Function.update p i s)
      (displacement start C (a + b) - displacement start C a) ∂skeletonLaw ω start
  let F' : ℝ → Environment → ℂ := fun s ω => fullPlaneDelayedSkeletonPhaseFirst ω start a b
    (Function.update p i s) i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := D.π) (F := F) (F' := F') (bound := fun _ : Environment => (b : ℝ))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  specialize h (by
    filter_upwards with s
    exact (measurable_fullPlaneDelayedPhase_environment start a b
      (Function.update p i s)).aestronglyMeasurable)
  specialize h (Integrable.of_bound
    (measurable_fullPlaneDelayedPhase_environment start a b
      (Function.update p i u)).aestronglyMeasurable 1
    (ae_of_all _ (fun ω => norm_fullPlaneDelayedPhase_le ω start a b (Function.update p i u))))
  specialize h (measurable_fullPlaneDelayedSkeletonPhaseFirst_environment
    start a b p i u).aestronglyMeasurable
  specialize h (by
    filter_upwards with ω
    intro s _
    exact norm_fullPlaneDelayedSkeletonPhaseFirst_le ω start a b (Function.update p i s) i)
  specialize h (integrable_const (b : ℝ))
  specialize h (by
    filter_upwards with ω
    intro s _
    exact hasDerivAt_integral_fullPlaneDelayedSkeletonPhase ω start a b p i s)
  exact h.2

lemma hasDerivAt_fullPlaneAnnealedDelayedPhaseFirst
    (D : StationaryModel) (start : Lattice) (a b : ℕ) (p : Axis → ℝ)
    (i : Axis) (u : ℝ) :
    HasDerivAt (fun s : ℝ => fullPlaneAnnealedDelayedPhaseFirst D start a b
      (Function.update p i s) i)
      (fullPlaneAnnealedDelayedPhaseSecond D start a b (Function.update p i u) i) u := by
  let F : ℝ → Environment → ℂ := fun s ω => fullPlaneDelayedSkeletonPhaseFirst ω start a b
    (Function.update p i s) i
  let F' : ℝ → Environment → ℂ := fun s ω => fullPlaneDelayedSkeletonPhaseSecond ω start a b
    (Function.update p i s) i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := D.π) (F := F) (F' := F') (bound := fun _ : Environment => ((b : ℝ) ^ 2))
    (s := Set.univ) (x₀ := u) (isOpen_univ.mem_nhds (Set.mem_univ u))
  specialize h (by
    filter_upwards with s
    exact (measurable_fullPlaneDelayedSkeletonPhaseFirst_environment
      start a b p i s).aestronglyMeasurable)
  specialize h (Integrable.of_bound
    (measurable_fullPlaneDelayedSkeletonPhaseFirst_environment
      start a b p i u).aestronglyMeasurable (b : ℝ)
    (ae_of_all _ (fun ω => norm_fullPlaneDelayedSkeletonPhaseFirst_le ω start a b
      (Function.update p i u) i)))
  specialize h (measurable_fullPlaneDelayedSkeletonPhaseSecond_environment
    start a b p i u).aestronglyMeasurable
  specialize h (by
    filter_upwards with ω
    intro s _
    exact norm_fullPlaneDelayedSkeletonPhaseSecond_le ω start a b (Function.update p i s) i)
  specialize h (integrable_const ((b : ℝ) ^ 2))
  specialize h (by
    filter_upwards with ω
    intro s _
    exact hasDerivAt_fullPlaneDelayedSkeletonPhaseFirst ω start a b p i s)
  exact h.2

lemma hasDerivAt_deriv_fullPlaneAnnealedDelayedCharacteristic
    (D : StationaryModel) (start : Lattice) (a b : ℕ) (p : Axis → ℝ)
    (i : Axis) (u : ℝ) :
    HasDerivAt (deriv fun s : ℝ => fullPlaneAnnealedDelayedCharacteristic D start a b
      (Function.update p i s))
      (fullPlaneAnnealedDelayedPhaseSecond D start a b (Function.update p i u) i) u := by
  apply (hasDerivAt_fullPlaneAnnealedDelayedPhaseFirst D start a b p i u).congr_of_eventuallyEq
  filter_upwards with s
  exact (hasDerivAt_fullPlaneAnnealedDelayedCharacteristic D start a b p i s).deriv

/-- The negative second derivative at zero tilt is the actual raw coordinate
second moment of the delayed displacement. -/
lemma neg_deriv_deriv_fullPlaneAnnealedDelayedCharacteristic_zero
    (D : StationaryModel) (start : Lattice) (a b : ℕ) (i : Axis) :
    -deriv (deriv fun u : ℝ => fullPlaneAnnealedDelayedCharacteristic D start a b
      (Function.update 0 i u)) 0 =
    ∫ ω, (∫ C, (((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℝ) ^ 2 : ℝ) : ℂ)
      ∂skeletonLaw ω start) ∂D.π := by
  have hd := hasDerivAt_deriv_fullPlaneAnnealedDelayedCharacteristic D start a b 0 i 0
  have hu : Function.update (0 : Axis → ℝ) i 0 = 0 := by apply Function.update_eq_self
  have hd' := hd.deriv
  rw [hu] at hd'
  rw [hd']
  unfold fullPlaneAnnealedDelayedPhaseSecond fullPlaneDelayedSkeletonPhaseSecond
  rw [← MeasureTheory.integral_neg]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← MeasureTheory.integral_neg]
  apply integral_congr_ae
  filter_upwards with C
  push_cast
  ring_nf
  have hp : displacementPhase (0 : Axis → ℝ)
      (displacement start C (a + b) - displacement start C a) = 1 :=
    displacementPhase_zero_vector _
  rw [hp, mul_one, Complex.I_sq]
  ring

lemma fullPlaneAnnealedDelayedCharacteristic_stationarity
    (D : StationaryModel) (start : Lattice) (a b : ℕ) (p : Axis → ℝ) :
    fullPlaneAnnealedDelayedCharacteristic D start a b p =
      fullPlaneAnnealedDelayedCharacteristic D start 0 b p := by
  have h := annealed_fullPlaneDelayedCharacteristic_stationarity D start a b p
    (F := fun _ : Environment => (1 : ℂ)) measurable_const (B := 1) (by intro; simp)
  simpa only [fullPlaneAnnealedDelayedCharacteristic, fullPlaneDelayedCharacteristic, mul_one]
    using h

lemma neg_second_coordinate_derivative_fullPlane_stationarity
    (D : StationaryModel) (start : Lattice) (a b : ℕ) (i : Axis) :
    (∫ ω, (∫ C, (((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℝ) ^ 2 : ℝ) : ℂ)
      ∂skeletonLaw ω start) ∂D.π) =
    ∫ ω, (∫ C, (((displacementCoordinate i (displacement start C b) : ℝ) ^ 2 : ℝ) : ℂ)
      ∂skeletonLaw ω start) ∂D.π := by
  have hfun : (fun u : ℝ => fullPlaneAnnealedDelayedCharacteristic D start a b
      (Function.update 0 i u)) = fun u : ℝ =>
      fullPlaneAnnealedDelayedCharacteristic D start 0 b (Function.update 0 i u) := by
    funext u
    exact fullPlaneAnnealedDelayedCharacteristic_stationarity D start a b _
  have hd := congrArg (fun g : ℝ → ℂ => -deriv (deriv g) 0) hfun
  rw [neg_deriv_deriv_fullPlaneAnnealedDelayedCharacteristic_zero,
    neg_deriv_deriv_fullPlaneAnnealedDelayedCharacteristic_zero] at hd
  simpa only [Nat.zero_add, displacement_zero, sub_zero] using hd

lemma fullPlaneDelayedCoordinateSq_eq_neg_second (ω : Environment)
    (start : Lattice) (a b : ℕ) (i : Axis) :
    (∫ C, (((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℝ) ^ 2 : ℝ) : ℂ)
      ∂skeletonLaw ω start) =
      -fullPlaneDelayedSkeletonPhaseSecond ω start a b (fun _ => 0) i := by
  unfold fullPlaneDelayedSkeletonPhaseSecond
  rw [← MeasureTheory.integral_neg]
  apply integral_congr_ae
  filter_upwards with C
  push_cast
  ring_nf
  rw [displacementPhase_zero_vector, mul_one, Complex.I_sq]
  ring

lemma integrable_fullPlaneDelayedCoordinateSq (ω : Environment)
    (start : Lattice) (a b : ℕ) (i : Axis) :
    Integrable (fun C => (((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℝ) ^ 2 : ℝ) : ℂ))
      (skeletonLaw ω start) := by
  apply Integrable.of_bound ((measurable_of_countable (fun z : Lattice =>
    (((displacementCoordinate i z : ℝ) ^ 2 : ℝ) : ℂ))).comp
      (measurable_delayedDisplacement_fullPlane start a b)).aestronglyMeasurable ((b : ℝ) ^ 2)
  filter_upwards with C
  dsimp only [Function.comp_apply]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_delayedFullPlane_le start C a b)

lemma integrable_annealedFullPlaneDelayedCoordinateSq (D : StationaryModel)
    (start : Lattice) (a b : ℕ) (i : Axis) :
    Integrable (fun ω => ∫ C, (((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℝ) ^ 2 : ℝ) : ℂ)
      ∂skeletonLaw ω start) D.π := by
  have hmeas : Measurable (fun ω => ∫ C, (((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℝ) ^ 2 : ℝ) : ℂ)
      ∂skeletonLaw ω start) := by
    rw [show (fun ω => ∫ C, (((displacementCoordinate i
        (displacement start C (a + b) - displacement start C a) : ℝ) ^ 2 : ℝ) : ℂ)
        ∂skeletonLaw ω start) =
        (fun ω => -fullPlaneDelayedSkeletonPhaseSecond ω start a b (fun _ => 0) i) from by
      funext ω
      exact fullPlaneDelayedCoordinateSq_eq_neg_second ω start a b i]
    change Measurable (-(fun ω =>
      fullPlaneDelayedSkeletonPhaseSecond ω start a b (fun _ => 0) i))
    have hu : Function.update (0 : Axis → ℝ) i 0 = 0 := by apply Function.update_eq_self
    have hm := measurable_fullPlaneDelayedSkeletonPhaseSecond_environment
      start a b (0 : Axis → ℝ) i 0
    rw [hu] at hm
    exact hm.neg
  apply Integrable.of_bound hmeas.aestronglyMeasurable ((b : ℝ) ^ 2)
  filter_upwards with ω
  rw [fullPlaneDelayedCoordinateSq_eq_neg_second, norm_neg]
  exact norm_fullPlaneDelayedSkeletonPhaseSecond_le ω start a b (fun _ => 0) i

/-- Real annealed second moment of the actual delayed full-plane skeleton
increment, written as an iterated integral. -/
noncomputable def fullPlaneAnnealedDelayedSkeletonSecondMoment
    (D : StationaryModel) (start : Lattice) (a b : ℕ) : ℝ :=
  ∫ ω, (∫ C, sqNorm (displacement start C (a + b) - displacement start C a)
    ∂skeletonLaw ω start) ∂D.π

lemma cast_fullPlaneAnnealedDelayedSkeletonSecondMoment
    (D : StationaryModel) (start : Lattice) (a b : ℕ) :
    ((fullPlaneAnnealedDelayedSkeletonSecondMoment D start a b : ℝ) : ℂ) =
      ∫ ω, (∫ C, ((sqNorm
        (displacement start C (a + b) - displacement start C a) : ℝ) : ℂ)
        ∂skeletonLaw ω start) ∂D.π := by
  unfold fullPlaneAnnealedDelayedSkeletonSecondMoment
  calc
    (((∫ ω, (∫ C, sqNorm (displacement start C (a + b) - displacement start C a)
        ∂skeletonLaw ω start) ∂D.π : ℝ)) : ℂ) =
        ∫ ω, (((∫ C, sqNorm (displacement start C (a + b) - displacement start C a)
          ∂skeletonLaw ω start) : ℝ) : ℂ) ∂D.π := integral_ofReal.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      exact integral_ofReal.symm

/-- **Stationary raw second moments of full-plane skeleton increments.**
This is the raw squared Euclidean displacement, not a charged or normalized
surrogate, and it is obtained from the actual delayed characteristic. -/
theorem fullPlaneAnnealedDelayedSkeletonSecondMoment_stationarity
    (D : StationaryModel) (start : Lattice) (a b : ℕ) :
    fullPlaneAnnealedDelayedSkeletonSecondMoment D start a b =
      fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 b := by
  apply Complex.ofReal_inj.mp
  rw [cast_fullPlaneAnnealedDelayedSkeletonSecondMoment,
    cast_fullPlaneAnnealedDelayedSkeletonSecondMoment]
  simp only [Nat.zero_add, displacement_zero, sub_zero]
  let g : Axis → Environment → (ℕ → Choice) → ℂ := fun i ω C =>
    (((displacementCoordinate i
      (displacement start C (a + b) - displacement start C a) : ℝ) ^ 2 : ℝ) : ℂ)
  let g₀ : Axis → Environment → (ℕ → Choice) → ℂ := fun i ω C =>
    (((displacementCoordinate i (displacement start C b) : ℝ) ^ 2 : ℝ) : ℂ)
  have hg (i : Axis) (ω : Environment) : Integrable (g i ω) (skeletonLaw ω start) :=
    integrable_fullPlaneDelayedCoordinateSq ω start a b i
  have hg₀ (i : Axis) (ω : Environment) : Integrable (g₀ i ω) (skeletonLaw ω start) := by
    simpa only [g₀, Nat.zero_add, displacement_zero, sub_zero] using
      integrable_fullPlaneDelayedCoordinateSq ω start 0 b i
  have hG (i : Axis) : Integrable (fun ω => ∫ C, g i ω C ∂skeletonLaw ω start) D.π :=
    integrable_annealedFullPlaneDelayedCoordinateSq D start a b i
  have hG₀ (i : Axis) : Integrable (fun ω => ∫ C, g₀ i ω C ∂skeletonLaw ω start) D.π := by
    simpa only [g₀, Nat.zero_add, displacement_zero, sub_zero] using
      integrable_annealedFullPlaneDelayedCoordinateSq D start 0 b i
  calc
    (∫ ω, (∫ C, ((sqNorm
        (displacement start C (a + b) - displacement start C a) : ℝ) : ℂ)
        ∂skeletonLaw ω start) ∂D.π) =
        ∫ ω, (∑ i, ∫ C, g i ω C ∂skeletonLaw ω start) ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hg i ω)]
      apply integral_congr_ae
      filter_upwards with C
      dsimp [g]
      simp only [sqNorm, Fin.sum_univ_two, displacementCoordinate_zero,
        displacementCoordinate_one]
      push_cast
      rfl
    _ = ∑ i, ∫ ω, (∫ C, g i ω C ∂skeletonLaw ω start) ∂D.π := by
      exact MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hG i)
    _ = ∑ i, ∫ ω, (∫ C, g₀ i ω C ∂skeletonLaw ω start) ∂D.π := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [g, g₀, Nat.zero_add, displacement_zero, sub_zero] using
        neg_second_coordinate_derivative_fullPlane_stationarity D start a b i
    _ = ∫ ω, (∑ i, ∫ C, g₀ i ω C ∂skeletonLaw ω start) ∂D.π := by
      exact (MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hG₀ i)).symm
    _ = ∫ ω, (∫ C, ((sqNorm (displacement start C b : ℤ × ℤ) : ℝ) : ℂ)
        ∂skeletonLaw ω start) ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hg₀ i ω)]
      apply integral_congr_ae
      filter_upwards with C
      dsimp [g₀]
      simp only [sqNorm, Fin.sum_univ_two, displacementCoordinate_zero,
        displacementCoordinate_one]
      push_cast
      rfl

end
end SquareIce.FullPlaneWalk
