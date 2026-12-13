import SquareIce.Probability.FullPlaneStationaryResponse
import SquareIce.Analysis.Resolvent.PathCalculus

/-!
# Annealed stationarity of full-plane skeleton increments

The path law is the actual `FullPlaneWalk.skeletonLaw`. We do not construct a
joint environment/path measure and do not assume that the quenched kernel is
measurable in its environment variable. Instead, the last-choice decomposition
writes every finite-time characteristic as an explicit finite-sum kernel
iterate. Such iterates of measurable bounded observables are measurable and
bounded, so their annealed integrals are defined by iterated integration.

At zero tilt the one-skeleton-step kernel is `F + G F / 2`. The already proved
ice-rule identity `StationaryModel.expectation_G` therefore gives exact
invariance under every stationary full-plane law.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce.Environment
open SquareIce.Environment.Torus

set_option maxHeartbeats 800000

/-- The one-skeleton-step characteristic kernel, with the actual outgoing
square-ice rates and translations. -/
noncomputable def fullPlaneTiltKernel (p : Axis → ℝ)
    (F : Environment → ℂ) (ω : Environment) : ℂ :=
  ∑ c : Choice, ((currentRate ω 0 c / 2 : ℝ) : ℂ) *
    displacementPhase p (spatialJump c) * F (translate (spatialJump c) ω)

lemma measurable_currentRate_complex (c : Choice) :
    Measurable (fun ω : Environment => ((currentRate ω 0 c / 2 : ℝ) : ℂ)) := by
  apply Complex.measurable_ofReal.comp
  rcases c with ⟨i, b⟩
  cases b
  · exact ((measurable_const.sub
      (Int.cast_continuous.measurable.comp (measurable_arrow i (0 - InfiniteVolume.step i)))).div_const 2).div_const 2
  · exact ((measurable_const.add
      (Int.cast_continuous.measurable.comp (measurable_arrow i 0))).div_const 2).div_const 2

@[simp] lemma fullPlaneDisplacementPhase_zero (p : Axis → ℝ) :
    displacementPhase p (0 : Lattice) = 1 := by
  simp [displacementPhase, SquareIce.Environment.Torus.fourier]

@[simp] lemma norm_displacementPhase (p : Axis → ℝ) (x : Lattice) :
    ‖displacementPhase p x‖ = 1 := by
  exact norm_fourier _

lemma measurable_fullPlaneTiltKernel {F : Environment → ℂ}
    (hF : Measurable F) (p : Axis → ℝ) :
    Measurable (fullPlaneTiltKernel p F) := by
  unfold fullPlaneTiltKernel
  apply Finset.measurable_sum
  intro c _
  exact ((measurable_currentRate_complex c).mul measurable_const).mul
    (hF.comp (measurable_translate (spatialJump c)))

lemma norm_fullPlaneTiltKernel_le {F : Environment → ℂ} {B : ℝ}
    (hF : ∀ ω, ‖F ω‖ ≤ B) (p : Axis → ℝ) (ω : Environment) :
    ‖fullPlaneTiltKernel p F ω‖ ≤ B := by
  calc
    ‖fullPlaneTiltKernel p F ω‖ ≤ ∑ c : Choice,
        ‖((currentRate ω 0 c / 2 : ℝ) : ℂ) * displacementPhase p (spatialJump c) *
          F (translate (spatialJump c) ω)‖ := norm_sum_le _ _
    _ = ∑ c : Choice, (currentRate ω 0 c / 2) * ‖F (translate (spatialJump c) ω)‖ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (currentRate_nonneg ω 0 c) (by norm_num)),
        norm_displacementPhase, mul_one]
    _ ≤ ∑ c : Choice, (currentRate ω 0 c / 2) * B := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (hF _)
        (div_nonneg (currentRate_nonneg ω 0 c) (by norm_num))
    _ = B := by rw [← Finset.sum_mul, currentRate_half_sum, one_mul]

lemma integrable_fullPlaneTiltKernel (D : StationaryModel)
    {F : Environment → ℂ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ ω, ‖F ω‖ ≤ B) (p : Axis → ℝ) :
    Integrable (fullPlaneTiltKernel p F) D.π :=
  Integrable.of_bound (measurable_fullPlaneTiltKernel hF p).aestronglyMeasurable B
    (ae_of_all _ (norm_fullPlaneTiltKernel_le hB p))

/-- Choice-sum form of the complex environment generator. -/
lemma complexEnvironmentGenerator_eq_choice (F : Environment → ℂ) (ω : Environment) :
    complexEnvironmentGenerator F ω = ∑ c : Choice,
      (currentRate ω 0 c : ℂ) * (F (translate (spatialJump c) ω) - F ω) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_two, currentRate, spatialJump,
    currentForwardRate, currentBackwardRate, complexEnvironmentGenerator,
    forwardRate, backwardRate]
  simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte]
  push_cast
  rfl

/-- Zero tilt is precisely the rate-two uniformization `F + G F / 2`. -/
theorem fullPlaneTiltKernel_zero (F : Environment → ℂ) (ω : Environment) :
    fullPlaneTiltKernel (fun _ => 0) F ω =
      F ω + complexEnvironmentGenerator F ω / 2 := by
  unfold fullPlaneTiltKernel
  rw [complexEnvironmentGenerator_eq_choice]
  simp only [displacementPhase_zero_vector, mul_one]
  have hsum : (∑ c : Choice, (currentRate ω 0 c : ℂ)) = 2 := by
    exact_mod_cast currentRate_sum ω 0
  have hdiff : (∑ c : Choice, (currentRate ω 0 c : ℂ) *
      (F (translate (spatialJump c) ω) - F ω)) =
      (∑ c : Choice, (currentRate ω 0 c : ℂ) * F (translate (spatialJump c) ω)) -
        2 * F ω := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  rw [hdiff]
  calc
    (∑ c : Choice, ((currentRate ω 0 c / 2 : ℝ) : ℂ) *
        F (translate (spatialJump c) ω)) =
        (1 / 2 : ℂ) * ∑ c : Choice, (currentRate ω 0 c : ℂ) *
          F (translate (spatialJump c) ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      push_cast
      ring
    _ = F ω + (((∑ c : Choice, (currentRate ω 0 c : ℂ) *
        F (translate (spatialJump c) ω)) - 2 * F ω) / 2) := by ring

lemma norm_complexEnvironmentGenerator_le_of_bound (F : Environment → ℂ)
    {B : ℝ} (hF : ∀ ω, ‖F ω‖ ≤ B) (ω : Environment) :
    ‖complexEnvironmentGenerator F ω‖ ≤ 8 * B := by
  have hforward (i : Axis) (z : Lattice) :
      ‖forwardRate i ω * (F (translate z ω) - F ω)‖ ≤ 2 * B := by
    rw [norm_mul]
    have hdiff : ‖F (translate z ω) - F ω‖ ≤ 2 * B := by
      calc
        ‖F (translate z ω) - F ω‖ ≤ ‖F (translate z ω)‖ + ‖F ω‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hF _) (hF _)
        _ = 2 * B := by ring
    calc
      ‖forwardRate i ω‖ * ‖F (translate z ω) - F ω‖ ≤ 1 * (2 * B) :=
        mul_le_mul (norm_forwardRate i ω) hdiff (norm_nonneg _) (by norm_num)
      _ = 2 * B := by ring
  have hbackward (i : Axis) (z : Lattice) :
      ‖backwardRate i ω * (F (translate z ω) - F ω)‖ ≤ 2 * B := by
    rw [norm_mul]
    have hdiff : ‖F (translate z ω) - F ω‖ ≤ 2 * B := by
      calc
        ‖F (translate z ω) - F ω‖ ≤ ‖F (translate z ω)‖ + ‖F ω‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hF _) (hF _)
        _ = 2 * B := by ring
    calc
      ‖backwardRate i ω‖ * ‖F (translate z ω) - F ω‖ ≤ 1 * (2 * B) :=
        mul_le_mul (norm_backwardRate i ω) hdiff (norm_nonneg _) (by norm_num)
      _ = 2 * B := by ring
  calc
    ‖complexEnvironmentGenerator F ω‖ ≤
        ∑ i : Axis, ‖forwardRate i ω * (F (translate (InfiniteVolume.step i) ω) - F ω) +
          backwardRate i ω * (F (translate (-InfiniteVolume.step i) ω) - F ω)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Axis, (4 * B) := by
      apply Finset.sum_le_sum
      intro i _
      exact (norm_add_le _ _).trans
        ((add_le_add (hforward i (InfiniteVolume.step i)) (hbackward i (-InfiniteVolume.step i))).trans_eq (by ring))
    _ = 8 * B := by simp; ring

/-- Generator expectation vanishes for every measurable bounded observable,
not only for a bundled `BoundedCylinder`. -/
theorem integral_complexEnvironmentGenerator_eq_zero_of_bound
    (D : StationaryModel) (F : Environment → ℂ) (hF : Measurable F)
    {B : ℝ} (hB : ∀ ω, ‖F ω‖ ≤ B) :
    ∫ ω, complexEnvironmentGenerator F ω ∂D.π = 0 := by
  let v : D.H := (MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ hB)).toLp F
  have hv : v =ᵐ[D.π] F := MemLp.coeFn_toLp _
  have hgen : (∫ ω, complexEnvironmentGenerator F ω ∂D.π) =
      D.expectation (D.G v) := by
    rw [D.expectation_apply]
    apply integral_congr_ae
    filter_upwards [D.coeFn_G v, hv,
      D.ae_translate (InfiniteVolume.step 0) hv, D.ae_translate (-InfiniteVolume.step 0) hv,
      D.ae_translate (InfiniteVolume.step 1) hv, D.ae_translate (-InfiniteVolume.step 1) hv]
      with ω hG h0 hp0 hn0 hp1 hn1
    rw [hG]
    simp only [complexEnvironmentGenerator, Fin.sum_univ_two]
    rw [hp0, hn0, hp1, hn1, h0]
  rw [hgen, D.expectation_G]

/-- One zero-tilt skeleton step preserves the annealed expectation of every
measurable bounded observable. -/
theorem integral_fullPlaneTiltKernel_zero (D : StationaryModel)
    (F : Environment → ℂ) (hF : Measurable F) {B : ℝ}
    (hB : ∀ ω, ‖F ω‖ ≤ B) :
    ∫ ω, fullPlaneTiltKernel (fun _ => 0) F ω ∂D.π = ∫ ω, F ω ∂D.π := by
  have hFint : Integrable F D.π :=
    Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ hB)
  have hGint : Integrable (complexEnvironmentGenerator F) D.π :=
    Integrable.of_bound (measurable_complexEnvironmentGenerator hF).aestronglyMeasurable
      (8 * B) (ae_of_all _ (norm_complexEnvironmentGenerator_le_of_bound F hB))
  simp_rw [fullPlaneTiltKernel_zero]
  rw [integral_add hFint (hGint.div_const 2), integral_div,
    integral_complexEnvironmentGenerator_eq_zero_of_bound D F hF hB]
  ring

lemma measurable_fullPlaneTiltKernel_iterate {F : Environment → ℂ}
    (hF : Measurable F) (p : Axis → ℝ) (k : ℕ) :
    Measurable (Nat.iterate (fullPlaneTiltKernel p) k F) := by
  induction k generalizing F with
  | zero => simpa using hF
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact measurable_fullPlaneTiltKernel (ih hF) p

lemma norm_fullPlaneTiltKernel_iterate_le {F : Environment → ℂ} {B : ℝ}
    (hF : ∀ ω, ‖F ω‖ ≤ B) (p : Axis → ℝ) (k : ℕ) (ω : Environment) :
    ‖(Nat.iterate (fullPlaneTiltKernel p) k F) ω‖ ≤ B := by
  induction k generalizing F ω with
  | zero => simpa using hF ω
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact norm_fullPlaneTiltKernel_le (fun η => ih hF η) p ω

/-- Every uncharged finite skeleton iterate is expectation preserving. -/
theorem integral_fullPlaneTiltKernel_zero_iterate (D : StationaryModel)
    (F : Environment → ℂ) (hF : Measurable F) {B : ℝ}
    (hB : ∀ ω, ‖F ω‖ ≤ B) (k : ℕ) :
    ∫ ω, (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) k F) ω ∂D.π = ∫ ω, F ω ∂D.π := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [integral_fullPlaneTiltKernel_zero D _ (measurable_fullPlaneTiltKernel_iterate hF _ k)
        (fun ω => norm_fullPlaneTiltKernel_iterate_le hB _ k ω)]
      exact ih _ hF hB

/-! ## Finite-characteristic laws on the actual skeleton -/

/-- Characteristic of the first `k` full-plane skeleton displacements, with a
final observable of the environment seen from the particle. -/
noncomputable def fullPlaneSkeletonCharacteristic (ω : Environment) (start : Lattice)
    (k : ℕ) (p : Axis → ℝ) (F : Environment → ℂ) : ℂ :=
  ∫ C, displacementPhase p (displacement start C k) *
    F (environmentSeen ω start C k) ∂skeletonLaw ω start

/-- Characteristic of the delayed lifted increment `X_{a+b}-X_a`. -/
noncomputable def fullPlaneDelayedCharacteristic (ω : Environment) (start : Lattice)
    (a b : ℕ) (p : Axis → ℝ) (F : Environment → ℂ) : ℂ :=
  ∫ C, displacementPhase p (displacement start C (a + b) - displacement start C a) *
    F (environmentSeen ω start C (a + b)) ∂skeletonLaw ω start

lemma measurable_displacement (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => displacement start C k) := by
  exact (measurable_walkState start k).sub measurable_const

lemma measurable_fullPlaneDelayed_integrand (ω : Environment) (start : Lattice)
    (a b : ℕ) (p : Axis → ℝ) {F : Environment → ℂ} (hF : Measurable F) :
    Measurable (fun C => displacementPhase p
      (displacement start C (a + b) - displacement start C a) *
      F (environmentSeen ω start C (a + b))) := by
  exact ((measurable_of_countable (displacementPhase p)).comp
    ((measurable_displacement start (a + b)).sub (measurable_displacement start a))).mul
      (hF.comp (measurable_environmentSeen ω start (a + b)))

lemma integrable_fullPlaneDelayed_integrand (ω : Environment) (start : Lattice)
    (a b : ℕ) (p : Axis → ℝ) {F : Environment → ℂ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ η, ‖F η‖ ≤ B) :
    Integrable (fun C => displacementPhase p
      (displacement start C (a + b) - displacement start C a) *
      F (environmentSeen ω start C (a + b))) (skeletonLaw ω start) := by
  apply Integrable.of_bound
    (measurable_fullPlaneDelayed_integrand ω start a b p hF).aestronglyMeasurable B
  filter_upwards with C
  rw [norm_mul, norm_displacementPhase, one_mul]
  exact hB _

lemma walkState_prefixChoices_of_le_fullPlane (start : Lattice) (C : ℕ → Choice)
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

lemma walkState_eq_prefixState_fullPlane (start : Lattice) (C : ℕ → Choice) (a : ℕ) :
    walkState start C (a + 1) = prefixState start (frestrictLe a C) := by
  exact walkState_prefixChoices_of_le_fullPlane start C le_rfl

/-- Observable after one final choice following an `Iic q` prefix. -/
noncomputable def nextFullPlaneDelayedSummand (ω : Environment) (start : Lattice)
    (a : ℕ) {q : ℕ} (h : (i : Iic q) → Choice) (p : Axis → ℝ)
    (F : Environment → ℂ) (c : Choice) : ℂ :=
  displacementPhase p
      (((prefixState start h - start) - displacement start (prefixChoices h) a) +
        spatialJump c) *
    F (translate (prefixState start h + spatialJump c) ω)

lemma nextFullPlaneDelayedSummand_integral (ω : Environment) (start : Lattice)
    (a : ℕ) {q : ℕ} (h : (i : Iic q) → Choice) (p : Axis → ℝ)
    (F : Environment → ℂ) :
    ∫ c, nextFullPlaneDelayedSummand ω start a h p F c ∂nextChoiceKernel ω start q h =
      displacementPhase p
        ((prefixState start h - start) - displacement start (prefixChoices h) a) *
      fullPlaneTiltKernel p F (translate (prefixState start h) ω) := by
  change ∫ c, nextFullPlaneDelayedSummand ω start a h p F c ∂
    (choicePMF ω (prefixState start h)).toMeasure = _
  rw [PMF.integral_eq_sum]
  unfold fullPlaneTiltKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg
    (currentRate_nonneg ω (prefixState start h) c) (by norm_num))]
  let x := prefixState start h
  change ((currentRate ω x c / 2 : ℝ) : ℂ) *
    nextFullPlaneDelayedSummand ω start a h p F c = _
  rw [← currentRate_translate]
  unfold nextFullPlaneDelayedSummand
  rw [displacementPhase_add]
  dsimp [x]
  rw [translate_translate, add_comm (spatialJump c) (prefixState start h)]
  ring

lemma integrable_nextFullPlaneDelayedSummand_ofFinite
    (ω : Environment) (start : Lattice) (a : ℕ) {q : ℕ} (p : Axis → ℝ)
    {F : Environment → ℂ} {B : ℝ} (hB : ∀ η, ‖F η‖ ≤ B)
    (ν : Measure (((i : Iic q) → Choice) × Choice)) [IsFiniteMeasure ν] :
    Integrable (fun z : ((i : Iic q) → Choice) × Choice =>
      nextFullPlaneDelayedSummand ω start a z.1 p F z.2) ν := by
  apply Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable B
  filter_upwards with z
  unfold nextFullPlaneDelayedSummand
  rw [norm_mul, norm_displacementPhase, one_mul]
  exact hB _

/-- Last-choice Markov recursion for a delayed full-plane characteristic. -/
lemma fullPlaneDelayedCharacteristic_succ_of_pos (ω : Environment) (start : Lattice)
    (a b : ℕ) (hab : 0 < a + b) (p : Axis → ℝ) {F : Environment → ℂ}
    (hF : Measurable F) {B : ℝ} (hB : ∀ η, ‖F η‖ ≤ B) :
    fullPlaneDelayedCharacteristic ω start a (b + 1) p F =
      fullPlaneDelayedCharacteristic ω start a b p (fullPlaneTiltKernel p F) := by
  let q := a + b - 1
  have hq : q + 1 = a + b := by dsimp [q]; omega
  have hq₂ : q + 2 = a + (b + 1) := by dsimp [q]; omega
  let μ := skeletonLaw ω start
  let κ := nextChoiceKernel ω start
  let H : ((i : Iic q) → Choice) × Choice → ℂ := fun z =>
    nextFullPlaneDelayedSummand ω start a z.1 p F z.2
  let pair : (ℕ → Choice) → ((i : Iic q) → Choice) × Choice := fun C =>
    (frestrictLe q C, C (q + 1))
  have href (C : ℕ → Choice) :
      displacement start (prefixChoices (frestrictLe q C)) a = displacement start C a := by
    have hw := walkState_prefixChoices_of_le_fullPlane start C
      (a := q) (m := a) (by omega)
    exact congrArg (fun z : Lattice => z - start) hw.symm
  have hpair (C : ℕ → Choice) : H (pair C) =
      displacementPhase p (displacement start C (a + (b + 1)) - displacement start C a) *
        F (environmentSeen ω start C (a + (b + 1))) := by
    dsimp [H, pair, nextFullPlaneDelayedSummand]
    rw [← walkState_eq_prefixState_fullPlane start C q, href, ← hq₂]
    simp only [walkState_succ, environmentSeen, displacement]
    congr 2 <;> abel
  letI : IsProbabilityMeasure (μ.map pair) :=
    Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable pair μ)
  calc
    fullPlaneDelayedCharacteristic ω start a (b + 1) p F = ∫ C, H (pair C) ∂μ := by
      unfold fullPlaneDelayedCharacteristic
      apply integral_congr_ae
      filter_upwards with C
      exact (hpair C).symm
    _ = ∫ z, H z ∂μ.map pair := by
      symm
      apply integral_map (by fun_prop : AEMeasurable pair μ)
      exact (integrable_nextFullPlaneDelayedSummand_ofFinite ω start a p hB (μ.map pair)).1
    _ = ∫ z, H z ∂(μ.map (frestrictLe q) ⊗ₘ κ q) := by
      dsimp [μ, κ, pair, skeletonLaw]
      rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    _ = ∫ h, ∫ c, nextFullPlaneDelayedSummand ω start a h p F c ∂κ q h
        ∂μ.map (frestrictLe q) := by
      apply MeasureTheory.Measure.integral_compProd
      letI : IsProbabilityMeasure (μ.map (frestrictLe q)) :=
        Measure.isProbabilityMeasure_map (by fun_prop : AEMeasurable (frestrictLe q) μ)
      exact integrable_nextFullPlaneDelayedSummand_ofFinite ω start a p hB
        (μ.map (frestrictLe q) ⊗ₘ κ q)
    _ = ∫ h, displacementPhase p
        ((prefixState start h - start) - displacement start (prefixChoices h) a) *
        fullPlaneTiltKernel p F (translate (prefixState start h) ω)
        ∂μ.map (frestrictLe q) := by
      apply integral_congr_ae
      filter_upwards with h
      exact nextFullPlaneDelayedSummand_integral ω start a h p F
    _ = ∫ C, displacementPhase p (displacement start C (a + b) - displacement start C a) *
        fullPlaneTiltKernel p F (environmentSeen ω start C (a + b)) ∂μ := by
      rw [integral_map (by fun_prop : AEMeasurable (frestrictLe q) μ)]
      · apply integral_congr_ae
        filter_upwards with C
        rw [← walkState_eq_prefixState_fullPlane start C q, href, hq]
        rfl
      · exact (measurable_of_finite _).aestronglyMeasurable
    _ = fullPlaneDelayedCharacteristic ω start a b p (fullPlaneTiltKernel p F) := rfl

lemma fullPlaneDelayedCharacteristic_zero_left (ω : Environment) (start : Lattice)
    (b : ℕ) (p : Axis → ℝ) (F : Environment → ℂ) :
    fullPlaneDelayedCharacteristic ω start 0 b p F =
      fullPlaneSkeletonCharacteristic ω start b p F := by
  unfold fullPlaneDelayedCharacteristic fullPlaneSkeletonCharacteristic
  simp only [Nat.zero_add, displacement_zero, sub_zero]

lemma fullPlaneDelayedCharacteristic_zero (ω : Environment) (start : Lattice)
    (a : ℕ) (p : Axis → ℝ) (F : Environment → ℂ) :
    fullPlaneDelayedCharacteristic ω start a 0 p F =
      fullPlaneSkeletonCharacteristic ω start a (fun _ => 0) F := by
  unfold fullPlaneDelayedCharacteristic fullPlaneSkeletonCharacteristic
  simp only [Nat.add_zero, sub_self, fullPlaneDisplacementPhase_zero,
    displacementPhase_zero_vector, one_mul]

lemma fullPlaneDelayedCharacteristic_zero_one (ω : Environment) (start : Lattice)
    (p : Axis → ℝ) (F : Environment → ℂ) :
    fullPlaneDelayedCharacteristic ω start 0 1 p F =
      fullPlaneSkeletonCharacteristic ω start 1 p F := by
  exact fullPlaneDelayedCharacteristic_zero_left ω start 1 p F

lemma fullPlaneSkeletonCharacteristic_zero (ω : Environment) (start : Lattice)
    (p : Axis → ℝ) (F : Environment → ℂ) :
    fullPlaneSkeletonCharacteristic ω start 0 p F = F (translate start ω) := by
  unfold fullPlaneSkeletonCharacteristic
  simp [displacement_zero, fullPlaneDisplacementPhase_zero, environmentSeen]

lemma fullPlaneSkeletonCharacteristic_one (ω : Environment) (start : Lattice)
    (p : Axis → ℝ) (F : Environment → ℂ) :
    fullPlaneSkeletonCharacteristic ω start 1 p F =
      fullPlaneTiltKernel p F (translate start ω) := by
  let H : Choice → ℂ := fun c => displacementPhase p (spatialJump c) *
    F (translate (start + spatialJump c) ω)
  have hone : fullPlaneSkeletonCharacteristic ω start 1 p F =
      ∫ c, H c ∂(choicePMF ω start).toMeasure := by
    unfold fullPlaneSkeletonCharacteristic
    have heq : (fun C : ℕ → Choice => displacementPhase p (displacement start C 1) *
        F (environmentSeen ω start C 1)) = fun C => H (C 0) := by
      funext C
      simp only [H, displacement_succ, displacement_zero, zero_add,
        walkState_succ, walkState_zero, environmentSeen]
    rw [heq, ← skeletonLaw_map_zero]
    rw [integral_map (measurable_pi_apply 0).aemeasurable]
    exact measurable_of_finite H |>.aestronglyMeasurable
  rw [hone, PMF.integral_eq_sum]
  unfold fullPlaneTiltKernel
  apply Finset.sum_congr rfl
  intro c _
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg (currentRate_nonneg ω start c) (by norm_num))]
  change ((currentRate ω start c / 2 : ℝ) : ℂ) * H c = _
  dsimp [H]
  rw [← currentRate_translate]
  rw [translate_translate, add_comm (spatialJump c) start]
  ring

/-- Every finite skeleton characteristic is an explicit kernel iterate. -/
theorem fullPlaneSkeletonCharacteristic_eq_kernel_iterate
    (ω : Environment) (start : Lattice) (k : ℕ) (p : Axis → ℝ)
    {F : Environment → ℂ} (hF : Measurable F) {B : ℝ} (hB : ∀ η, ‖F η‖ ≤ B) :
    fullPlaneSkeletonCharacteristic ω start k p F =
      (Nat.iterate (fullPlaneTiltKernel p) k F) (translate start ω) := by
  induction k generalizing F with
  | zero => exact fullPlaneSkeletonCharacteristic_zero ω start p F
  | succ k ih =>
    cases k with
    | zero => exact fullPlaneSkeletonCharacteristic_one ω start p F
    | succ a =>
      have hrec := fullPlaneDelayedCharacteristic_succ_of_pos ω start 0 (a + 1)
        (by omega) p hF hB
      rw [fullPlaneDelayedCharacteristic_zero_left,
        fullPlaneDelayedCharacteristic_zero_left] at hrec
      calc
        fullPlaneSkeletonCharacteristic ω start (a + 1 + 1) p F =
            fullPlaneSkeletonCharacteristic ω start (a + 1) p
              (fullPlaneTiltKernel p F) := hrec
        _ = (Nat.iterate (fullPlaneTiltKernel p) (a + 1))
              (fullPlaneTiltKernel p F) (translate start ω) :=
          ih (measurable_fullPlaneTiltKernel hF p) (norm_fullPlaneTiltKernel_le hB p)
        _ = (Nat.iterate (fullPlaneTiltKernel p) (a + 1 + 1)) F (translate start ω) := by
          exact congrFun (Function.iterate_succ_apply (fullPlaneTiltKernel p)
            (a + 1) F).symm (translate start ω)

/-- Delayed full-plane characteristics factor into an uncharged prefix and a
charged suffix. -/
theorem fullPlaneDelayedCharacteristic_eq_kernel_iterate
    (ω : Environment) (start : Lattice) (a b : ℕ) (p : Axis → ℝ)
    {F : Environment → ℂ} (hF : Measurable F) {B : ℝ} (hB : ∀ η, ‖F η‖ ≤ B) :
    fullPlaneDelayedCharacteristic ω start a b p F =
      (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) a)
        ((Nat.iterate (fullPlaneTiltKernel p) b) F) (translate start ω) := by
  induction b generalizing F with
  | zero =>
      rw [fullPlaneDelayedCharacteristic_zero]
      exact fullPlaneSkeletonCharacteristic_eq_kernel_iterate ω start a _ hF hB
  | succ b ih =>
      by_cases hab : 0 < a + b
      · rw [fullPlaneDelayedCharacteristic_succ_of_pos ω start a b hab p hF hB,
          ih (measurable_fullPlaneTiltKernel hF p) (norm_fullPlaneTiltKernel_le hB p),
          Function.iterate_succ_apply]
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst a
        subst b
        rw [fullPlaneDelayedCharacteristic_zero_one,
          fullPlaneSkeletonCharacteristic_one]
        simp only [Nat.iterate]

/-- **Annealed stationarity of delayed full-plane skeleton characteristics.**
The initial delay is arbitrary; no quenched stationarity is assumed. -/
theorem annealed_fullPlaneDelayedCharacteristic_stationarity
    (D : StationaryModel) (start : Lattice) (a b : ℕ) (p : Axis → ℝ)
    {F : Environment → ℂ} (hF : Measurable F) {B : ℝ} (hB : ∀ η, ‖F η‖ ≤ B) :
    (∫ ω, fullPlaneDelayedCharacteristic ω start a b p F ∂D.π) =
      ∫ ω, fullPlaneDelayedCharacteristic ω start 0 b p F ∂D.π := by
  have hGmeas : Measurable (Nat.iterate (fullPlaneTiltKernel p) b F) :=
    measurable_fullPlaneTiltKernel_iterate hF p b
  have hGbound : ∀ η, ‖(Nat.iterate (fullPlaneTiltKernel p) b F) η‖ ≤ B :=
    fun η => norm_fullPlaneTiltKernel_iterate_le hB p b η
  calc
    (∫ ω, fullPlaneDelayedCharacteristic ω start a b p F ∂D.π) =
        ∫ ω, (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) a)
          ((Nat.iterate (fullPlaneTiltKernel p) b) F) (translate start ω) ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      exact fullPlaneDelayedCharacteristic_eq_kernel_iterate ω start a b p hF hB
    _ = ∫ ω, (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) a)
        ((Nat.iterate (fullPlaneTiltKernel p) b) F) ω ∂D.π :=
      D.integral_translate start _
    _ = ∫ ω, (Nat.iterate (fullPlaneTiltKernel p) b F) ω ∂D.π :=
      integral_fullPlaneTiltKernel_zero_iterate D _ hGmeas hGbound a
    _ = ∫ ω, (Nat.iterate (fullPlaneTiltKernel p) b F) (translate start ω) ∂D.π :=
      (D.integral_translate start _).symm
    _ = ∫ ω, fullPlaneDelayedCharacteristic ω start 0 b p F ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      simpa only [Nat.iterate, id_eq] using
        (fullPlaneDelayedCharacteristic_eq_kernel_iterate ω start 0 b p hF hB).symm

/-- The annealed law of the environment seen from the full-plane particle is
stationary at every finite skeleton time. This is an iterated-integral law
statement, not an assertion of joint-kernel measurability. -/
theorem annealed_fullPlaneEnvironment_stationarity
    (D : StationaryModel) (start : Lattice) (k : ℕ)
    {F : Environment → ℂ} (hF : Measurable F) {B : ℝ} (hB : ∀ η, ‖F η‖ ≤ B) :
    (∫ ω, (∫ C, F (environmentSeen ω start C k) ∂skeletonLaw ω start) ∂D.π) =
      ∫ ω, F ω ∂D.π := by
  calc
    (∫ ω, (∫ C, F (environmentSeen ω start C k) ∂skeletonLaw ω start) ∂D.π) =
        ∫ ω, fullPlaneSkeletonCharacteristic ω start k (fun _ => 0) F ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      unfold fullPlaneSkeletonCharacteristic
      apply integral_congr_ae
      filter_upwards with C
      simp only [displacementPhase_zero_vector, one_mul]
    _ = ∫ ω, (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) k F)
        (translate start ω) ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      exact fullPlaneSkeletonCharacteristic_eq_kernel_iterate ω start k _ hF hB
    _ = ∫ ω, (Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) k F) ω ∂D.π :=
      D.integral_translate start _
    _ = ∫ ω, F ω ∂D.π := integral_fullPlaneTiltKernel_zero_iterate D F hF hB k

/-- **Annealed stationarity of the actual continuous-time environment law.**
The proof integrates the actual rate-two Poisson expansion term by term. -/
theorem annealed_timeEnvironmentLaw_stationarity
    (D : StationaryModel) (start : Lattice) {t : ℝ} (ht : 0 ≤ t)
    {F : Environment → ℂ} (hF : Measurable F) {B : ℝ} (hB : ∀ η, ‖F η‖ ≤ B) :
    (∫ ω, (∫ η, F η ∂timeEnvironmentLaw ω start t ht) ∂D.π) = ∫ ω, F ω ∂D.π := by
  let U : ℕ → Environment → ℂ := fun k =>
    Nat.iterate (fullPlaneTiltKernel (fun _ => 0)) k F
  let G : ℕ → Environment → ℂ := fun k ω =>
    rateTwoPoissonWeight t k • U k (translate start ω)
  have hUmeas (k : ℕ) : Measurable (U k) :=
    measurable_fullPlaneTiltKernel_iterate hF (fun _ => 0) k
  have hUbound (k : ℕ) (η : Environment) : ‖U k η‖ ≤ B :=
    norm_fullPlaneTiltKernel_iterate_le hB (fun _ => 0) k η
  have hGbound (k : ℕ) (ω : Environment) :
      ‖G k ω‖ ≤ rateTwoPoissonWeight t k * |B| := by
    dsimp [G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    calc
      rateTwoPoissonWeight t k * ‖U k (translate start ω)‖ ≤
          rateTwoPoissonWeight t k * B :=
        mul_le_mul_of_nonneg_left (hUbound k _) (rateTwoPoissonWeight_nonneg ht k)
      _ ≤ rateTwoPoissonWeight t k * |B| :=
        mul_le_mul_of_nonneg_left (le_abs_self B) (rateTwoPoissonWeight_nonneg ht k)
  have hGint (k : ℕ) : Integrable (G k) D.π := by
    apply Integrable.of_bound
      (((hUmeas k).comp (measurable_translate start)).const_smul
        (rateTwoPoissonWeight t k)).aestronglyMeasurable
      (rateTwoPoissonWeight t k * |B|)
    exact ae_of_all _ (hGbound k)
  have hsum : Summable (fun k => ∫ ω, ‖G k ω‖ ∂D.π) := by
    apply Summable.of_norm_bounded
      ((summable_rateTwoPoissonWeight t).mul_right |B|)
    intro k
    rw [Real.norm_of_nonneg (integral_nonneg (fun ω => norm_nonneg (G k ω)))]
    calc
      (∫ ω, ‖G k ω‖ ∂D.π) ≤
          ∫ _ω : Environment, rateTwoPoissonWeight t k * |B| ∂D.π := by
        exact integral_mono (hGint k).norm (integrable_const _)
          (fun ω => hGbound k ω)
      _ = rateTwoPoissonWeight t k * |B| := by simp
  have hchar (ω : Environment) (k : ℕ) :
      (∫ C, F (environmentSeen ω start C k) ∂skeletonLaw ω start) = U k (translate start ω) := by
    have hc := fullPlaneSkeletonCharacteristic_eq_kernel_iterate
      ω start k (fun _ => 0) hF hB
    unfold fullPlaneSkeletonCharacteristic at hc
    simpa only [displacementPhase_zero_vector, one_mul, U] using hc
  have htime (ω : Environment) :
      (∫ η, F η ∂timeEnvironmentLaw ω start t ht) = ∑' k, G k ω := by
    rw [integral_timeEnvironmentLaw ω start t ht F
      (integrable_bounded_timeEnvironmentLaw ω start t ht F
        hF.stronglyMeasurable B hB)]
    apply tsum_congr
    intro k
    dsimp [G]
    rw [hchar ω k]
  calc
    (∫ ω, (∫ η, F η ∂timeEnvironmentLaw ω start t ht) ∂D.π) =
        ∫ ω, ∑' k, G k ω ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ htime
    _ = ∑' k, ∫ ω, G k ω ∂D.π :=
      (integral_tsum_of_summable_integral_norm (fun k => hGint k) hsum).symm
    _ = ∑' k, rateTwoPoissonWeight t k • (∫ ω, F ω ∂D.π) := by
      apply tsum_congr
      intro k
      dsimp [G]
      rw [integral_const_mul, D.integral_translate start]
      exact congrArg (fun z : ℂ => rateTwoPoissonWeight t k • z)
        (integral_fullPlaneTiltKernel_zero_iterate D F hF hB k)
    _ = (∑' k, rateTwoPoissonWeight t k) • (∫ ω, F ω ∂D.π) :=
      (summable_rateTwoPoissonWeight t).tsum_smul_const _
    _ = ∫ ω, F ω ∂D.π := by rw [tsum_rateTwoPoissonWeight, one_smul]

end
end SquareIce.FullPlaneWalk
