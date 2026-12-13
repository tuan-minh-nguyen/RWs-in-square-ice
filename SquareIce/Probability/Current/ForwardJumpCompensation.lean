/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.Current.ForwardBackwardCurrent
import SquareIce.Probability.Martingale.CompletedJumpSecondMoment

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Forward qfb compensation on completed clock/choice prefixes

This module evaluates the signed qfb current jump under the actual
history-dependent outgoing-choice kernel. At an augmented state `b`, its
one-choice mean is `qfbForwardCompensator U V b / 2`, and its one-choice second
moment is `qfbForwardBracketDensity U V b / 2`. These are finite calculations
with the two active square-ice choices, not an assumed density formula.

The completed innovation is the signed jump minus its holding time times the
forward compensator. Under the original product kernel of an independent
rate-two holding time and the actual next-choice kernel, its mean vanishes and
its second moment is exactly half the qfb forward bracket density. The raw
innovation is also identified with the terms in the previously proved random-
horizon holding decomposition, leaving the unfinished terminal drift intact.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- State immediately before the next choice following a completed prefix. -/
def qfbPrefixState (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) {k : ℕ} (h : (i : Finset.Iic k) → Choice) :
    Environment × GridOffset U :=
  jointTranslate U (prefixState start h) a

/-- The current jump and completed holding compensation at raw index `k`. -/
def qfbRawCompletedInnovation {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (k : ℕ) : ℝ :=
  qfbSignedJump V (tiledSkeletonState U a start z.2 k) (z.2 k) -
    z.1 k * qfbForwardCompensator U V (tiledSkeletonState U a start z.2 k)

/-- The next completed qfb innovation expressed using only the two revealed
prefixes and the next holding/choice pair. -/
def qfbNextCompletedInnovation {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (q : (((i : Finset.Iic k) → ℝ) × ((i : Finset.Iic k) → Choice)) × (ℝ × Choice)) : ℝ :=
  qfbSignedJump V (qfbPrefixState U a start q.1.2) q.2.2 -
    q.2.1 * qfbForwardCompensator U V (qfbPrefixState U a start q.1.2)

/-- The prefix expression is literally the raw innovation on the original path. -/
theorem qfbNextCompletedInnovation_apply {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (z : QuenchedSpace) :
    qfbNextCompletedInnovation V a start
      (completedJumpPrefix k z, completedJumpNext k z) =
      qfbRawCompletedInnovation V a start z (k + 1) := by
  have hw : walkState start (prefixChoices (frestrictLe k z.2)) (k + 1) =
      walkState start z.2 (k + 1) := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
  unfold qfbNextCompletedInnovation qfbRawCompletedInnovation qfbPrefixState
    completedJumpPrefix completedJumpNext prefixState tiledSkeletonState
  rw [hw]

/-- Real finite-outgoing-choice integral formula, including the rate-two
normalization. -/
theorem integral_nextChoiceKernel_real (ω : Environment) (start : Lattice)
    {k : ℕ} (h : (i : Finset.Iic k) → Choice) (f : Choice → ℝ) :
    ∫ c, f c ∂nextChoiceKernel ω start k h =
      ∑ c : Choice, (currentRate ω (prefixState start h) c / 2) * f c := by
  change ∫ c, f c ∂(choicePMF ω (prefixState start h)).toMeasure = _
  rw [PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro c _hc
  simp only [choicePMF_apply]
  rw [ENNReal.toReal_ofReal
    (div_nonneg (currentRate_nonneg ω (prefixState start h) c) (by norm_num)),
    RCLike.real_smul_eq_coe_mul]
  rfl

/-- The augmented pre-jump state has the outgoing rates used by the actual
next-choice kernel. -/
theorem currentRate_qfbPrefixState {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (h : (i : Finset.Iic k) → Choice) (c : Choice) :
    currentRate a.1 (prefixState start h) c =
      currentRate (qfbPrefixState U a start h).1 0 c := by
  exact currentRate_translate a.1 (prefixState start h) c

/-- Exact outgoing mean of the signed current jump at any augmented state. -/
theorem qfbSignedJump_weightedMean {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (b : Environment × GridOffset U) :
    (∑ c : Choice, (currentRate b.1 0 c / 2) * qfbSignedJump V b c) =
      qfbForwardCompensator U V b / 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, qfbSignedJump, currentRate]
  unfold qfbForwardCompensator
  simp only [Fin.sum_univ_two]
  ring

/-- Exact outgoing second moment of the signed current jump at any augmented
state. Squaring removes the sign of the backward jump. -/
theorem qfbSignedJump_weightedSecondMoment {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (b : Environment × GridOffset U) :
    (∑ c : Choice, (currentRate b.1 0 c / 2) * (qfbSignedJump V b c) ^ 2) =
      qfbForwardBracketDensity U V b / 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, qfbSignedJump, currentRate]
  unfold qfbForwardBracketDensity
  simp only [Fin.sum_univ_two]
  ring

/-- Conditional one-choice qfb drift on any original completed prefix. -/
theorem integral_qfbNextSignedJump {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (h : (i : Finset.Iic k) → Choice) :
    (∫ c, qfbSignedJump V (qfbPrefixState U a start h) c
      ∂nextChoiceKernel a.1 start k h) =
      qfbForwardCompensator U V (qfbPrefixState U a start h) / 2 := by
  rw [integral_nextChoiceKernel_real]
  simp_rw [currentRate_qfbPrefixState]
  exact qfbSignedJump_weightedMean V (qfbPrefixState U a start h)

/-- Conditional one-choice qfb second moment on the same prefix. -/
theorem integral_qfbNextSignedJump_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (h : (i : Finset.Iic k) → Choice) :
    (∫ c, (qfbSignedJump V (qfbPrefixState U a start h) c) ^ 2
      ∂nextChoiceKernel a.1 start k h) =
      qfbForwardBracketDensity U V (qfbPrefixState U a start h) / 2 := by
  rw [integral_nextChoiceKernel_real]
  simp_rw [currentRate_qfbPrefixState]
  exact qfbSignedJump_weightedSecondMoment V (qfbPrefixState U a start h)

/-- First moment of an uncentred rate-two exponential holding time. -/
theorem integral_id_expMeasure_two' :
    (∫ r : ℝ, r ∂expMeasure (2 : ℝ)) = 1 / 2 :=
  SquareIce.Probability.integral_id_expMeasure_two

/-- The rate-two exponential second moment is `1/2`. -/
theorem integral_sq_expMeasure_two :
    (∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ)) = 1 / 2 := by
  rw [SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num) 2]
  norm_num [Nat.factorial]

/-- Zero mean of the completed qfb innovation under the literal product of
its independent rate-two clock and history-dependent next-choice law. -/
theorem integral_qfbNextCompletedInnovation {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : ((i : Finset.Iic k) → ℝ) × ((i : Finset.Iic k) → Choice)) :
    (∫ y, qfbNextCompletedInnovation V a start (p, y)
      ∂completedJumpNextKernel a.1 start k p) = 0 := by
  let b := qfbPrefixState U a start p.2
  let J : Choice → ℝ := qfbSignedJump V b
  let q : ℝ := qfbForwardCompensator U V b
  let ν : Measure Choice := nextChoiceKernel a.1 start k p.2
  have hJ : Integrable (fun y : ℝ × Choice => J y.2)
      ((expMeasure (2 : ℝ)).prod ν) :=
    (Integrable.of_finite : Integrable J ν).comp_snd (expMeasure (2 : ℝ))
  have hH : Integrable (fun y : ℝ × Choice => y.1 * q)
      ((expMeasure (2 : ℝ)).prod ν) :=
    (SquareIce.Probability.integrable_id_expMeasure_two.mul_const q).comp_fst ν
  simp only [qfbNextCompletedInnovation, completedJumpNextKernel,
    Kernel.prod_apply, Kernel.const_apply, Kernel.prodMkLeft_apply]
  change (∫ y, (J y.2 - y.1 * q) ∂((expMeasure (2 : ℝ)).prod ν)) = 0
  rw [integral_sub hJ hH]
  have hJi : (∫ y : ℝ × Choice, J y.2 ∂((expMeasure (2 : ℝ)).prod ν)) = q / 2 := by
    rw [integral_fun_snd, probReal_univ, one_smul]
    exact integral_qfbNextSignedJump V a start p.2
  have hHi : (∫ y : ℝ × Choice, y.1 * q ∂((expMeasure (2 : ℝ)).prod ν)) = q / 2 := by
    rw [integral_prod_mul (fun r : ℝ => r) (fun _c : Choice => q),
      integral_id_expMeasure_two', integral_const, probReal_univ, one_smul]
    ring
  rw [hJi, hHi, sub_self]

/-- Exact completed-prefix second moment: the exponential holding terms cancel
the compensator-square terms, leaving half the raw qfb bracket density. -/
theorem integral_qfbNextCompletedInnovation_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : ((i : Finset.Iic k) → ℝ) × ((i : Finset.Iic k) → Choice)) :
    (∫ y, (qfbNextCompletedInnovation V a start (p, y)) ^ 2
      ∂completedJumpNextKernel a.1 start k p) =
      qfbForwardBracketDensity U V (qfbPrefixState U a start p.2) / 2 := by
  let b := qfbPrefixState U a start p.2
  let J : Choice → ℝ := qfbSignedJump V b
  let q : ℝ := qfbForwardCompensator U V b
  let d : ℝ := qfbForwardBracketDensity U V b
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := nextChoiceKernel a.1 start k p.2
  have hJ : Integrable (fun y : ℝ × Choice => (J y.2) ^ 2) (μ.prod ν) :=
    (Integrable.of_finite : Integrable (fun c => (J c) ^ 2) ν).comp_snd μ
  have hHJ : Integrable (fun y : ℝ × Choice => y.1 * (q * J y.2)) (μ.prod ν) :=
    SquareIce.Probability.integrable_id_expMeasure_two.mul_prod
      ((Integrable.of_finite : Integrable J ν).const_mul q)
  have hH : Integrable (fun y : ℝ × Choice => y.1 ^ 2 * q ^ 2) (μ.prod ν) :=
    (SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2).mul_const
      (q ^ 2) |>.comp_fst ν
  have hexpand (y : ℝ × Choice) : (J y.2 - y.1 * q) ^ 2 =
      (J y.2) ^ 2 - 2 * (y.1 * (q * J y.2)) + y.1 ^ 2 * q ^ 2 := by ring
  simp only [qfbNextCompletedInnovation, completedJumpNextKernel,
    Kernel.prod_apply, Kernel.const_apply, Kernel.prodMkLeft_apply]
  change (∫ y, (J y.2 - y.1 * q) ^ 2 ∂μ.prod ν) = d / 2
  simp_rw [hexpand]
  erw [integral_add (hJ.sub (hHJ.const_mul 2)) hH,
    integral_sub hJ (hHJ.const_mul 2), integral_const_mul]
  have hJi : (∫ y : ℝ × Choice, (J y.2) ^ 2 ∂μ.prod ν) = d / 2 := by
    calc
      _ = μ.real Set.univ • ∫ c, (J c) ^ 2 ∂ν :=
        integral_fun_snd (fun c => (J c) ^ 2)
      _ = _ := by
        rw [probReal_univ, one_smul]
        exact integral_qfbNextSignedJump_sq V a start p.2
  have hHJi : (∫ y : ℝ × Choice, y.1 * (q * J y.2) ∂μ.prod ν) = q ^ 2 / 4 := by
    rw [integral_prod_mul (fun r : ℝ => r) (fun c : Choice => q * J c),
      integral_id_expMeasure_two']
    have hm : (∫ c, q * J c ∂ν) = q ^ 2 / 2 := by
      rw [integral_const_mul]
      change q * (∫ c, J c ∂ν) = q ^ 2 / 2
      rw [show (∫ c, J c ∂ν) = q / 2 from integral_qfbNextSignedJump V a start p.2]
      ring
    rw [hm]
    ring
  have hHi : (∫ y : ℝ × Choice, y.1 ^ 2 * q ^ 2 ∂μ.prod ν) = q ^ 2 / 2 := by
    rw [integral_prod_mul (fun r : ℝ => r ^ 2) (fun _c : Choice => q ^ 2),
      integral_sq_expMeasure_two, integral_const, probReal_univ, one_smul]
    ring
  rw [hJi, hHJi, hHi]
  ring

/-- Sum of raw completed qfb innovations on the unchanged clock/choice path. -/
def qfbRawCompletedProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ)
    (z : QuenchedSpace) : ℝ :=
  ∑ k ∈ Finset.range N, qfbRawCompletedInnovation V a start z k

/-- On a good clock fibre, the random-horizon forward residual is exactly the
raw completed process plus the still unfinished terminal drift. -/
theorem qfbForwardResidual_eq_rawCompletedProcess_sub_unfinished {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {T : ℝ} (hT : 0 ≤ T)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) :
    qfbForwardResidual U V a start T z =
      qfbRawCompletedProcess V a start ((realizedJumpClock z.1).count T) z -
        (T - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count T)) *
          qfbForwardCompensator U V (tiledSkeletonState U a start z.2
            ((realizedJumpClock z.1).count T)) := by
  rw [qfbForwardResidual_eq_holdingSum U V a start z hT]
  have hh (k : ℕ) : (realizedJumpClock z.1).holdingTime k = z.1 k := by
    rw [realizedJumpClock_of_good z.1 hg]
    exact DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg k
  unfold qfbRawCompletedProcess qfbRawCompletedInnovation
  simp_rw [hh]
  rfl

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Signed current jump as a function of the original choice path. -/
def qfbSkeletonJump {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ) : ℝ :=
  qfbSignedJump V (tiledSkeletonState U a start C k) (C k)

/-- Forward drift as a function of the original choice path. -/
def qfbSkeletonDrift {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ) : ℝ :=
  qfbForwardCompensator U V (tiledSkeletonState U a start C k)

/-- The jump at index `k` depends only on choices through `k`. -/
theorem stronglyMeasurable_qfbSkeletonJump {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[Filtration.piLE k] (qfbSkeletonJump V a start · k) := by
  apply stronglyMeasurable_of_dependsOn_piLE
  intro C D hCD
  have hw : walkState start C k = walkState start D k := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    exact hCD j (Nat.le_of_lt hj)
  unfold qfbSkeletonJump tiledSkeletonState
  change qfbSignedJump V (jointTranslate U (walkState start C k) a) (C k) =
    qfbSignedJump V (jointTranslate U (walkState start D k) a) (D k)
  rw [hw, hCD k (by simp)]

/-- The drift at index `k` depends only on choices before `k`. -/
theorem stronglyMeasurable_qfbSkeletonDrift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[Filtration.piLE k] (qfbSkeletonDrift V a start · k) := by
  apply stronglyMeasurable_of_dependsOn_piLE
  intro C D hCD
  have hw : walkState start C k = walkState start D k := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    exact hCD j (Nat.le_of_lt hj)
  unfold qfbSkeletonDrift tiledSkeletonState
  change qfbForwardCompensator U V (jointTranslate U (walkState start C k) a) =
    qfbForwardCompensator U V (jointTranslate U (walkState start D k) a)
  rw [hw]

/-- Product-filtration measurability of the raw qfb innovation. -/
theorem stronglyMeasurable_qfbRawCompletedInnovation_product {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      (fun z : QuenchedSpace => qfbRawCompletedInnovation V a start z k) := by
  have hT : Measurable[Filtration.piLE k (X := fun _ : ℕ => ℝ)]
      (fun T : ℕ → ℝ => T k) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    have hm : Measurable (fun h : (i : Finset.Iic k) → ℝ => h ⟨k, by simp⟩) :=
      measurable_pi_apply _
    exact hm.comp (Measurable.of_comap_le le_rfl)
  have hgap : Measurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
      (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      (fun z : QuenchedSpace => z.1 k) :=
    hT.comp (Measurable.of_comap_le le_sup_left)
  have hJ : StronglyMeasurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
      (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      (fun z : QuenchedSpace => qfbSkeletonJump V a start z.2 k) :=
    (stronglyMeasurable_qfbSkeletonJump V a start k).comp_measurable
      (Measurable.of_comap_le le_sup_right)
  have hq : StronglyMeasurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
      (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      (fun z : QuenchedSpace => qfbSkeletonDrift V a start z.2 k) :=
    (stronglyMeasurable_qfbSkeletonDrift V a start k).comp_measurable
      (Measurable.of_comap_le le_sup_right)
  change StronglyMeasurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
    (Filtration.piLE k (X := fun _ : ℕ => Choice))]
    ((fun z : QuenchedSpace => qfbSkeletonJump V a start z.2 k) -
      (fun z => z.1 k) * (fun z => qfbSkeletonDrift V a start z.2 k))
  exact hJ.sub (hgap.stronglyMeasurable.mul hq)

/-- A uniform current bound bounds every signed jump without destroying the
backward translated value. -/
theorem norm_qfbSkeletonJump_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    ‖qfbSkeletonJump V a start C k‖ ≤ B := by
  rcases hck : C k with ⟨i, s⟩
  cases s
  · simpa [qfbSkeletonJump, qfbSignedJump, qfbCurrentTranslate, hck] using
      hB i (jointTranslate U (-step i) (tiledSkeletonState U a start C k))
  · simpa [qfbSkeletonJump, qfbSignedJump, qfbCurrentTranslate, hck] using
      hB i (tiledSkeletonState U a start C k)

/-- The forward compensator has the explicit bound `4 * B`; both axes and both
outgoing signs are retained. -/
theorem norm_qfbForwardCompensator_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (b : Environment × GridOffset U) :
    ‖qfbForwardCompensator U V b‖ ≤ 4 * B := by
  have hterm (i : Axis) :
      ‖currentForwardRate b.1 0 i * V i b -
        currentBackwardRate b.1 0 i * qfbCurrentTranslate V (-step i) i b‖ ≤ 2 * B := by
    have hf : ‖currentForwardRate b.1 0 i‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (currentForwardRate_nonneg b.1 0 i)]
      exact currentRate_le_one b.1 0 (i, true)
    have hb : ‖currentBackwardRate b.1 0 i‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (currentBackwardRate_nonneg b.1 0 i)]
      exact currentRate_le_one b.1 0 (i, false)
    calc
      _ ≤ ‖currentForwardRate b.1 0 i * V i b‖ +
          ‖currentBackwardRate b.1 0 i * qfbCurrentTranslate V (-step i) i b‖ :=
        norm_sub_le _ _
      _ = ‖currentForwardRate b.1 0 i‖ * ‖V i b‖ +
          ‖currentBackwardRate b.1 0 i‖ * ‖qfbCurrentTranslate V (-step i) i b‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ 1 * B + 1 * B := add_le_add
        (mul_le_mul hf (hB i b) (norm_nonneg _) zero_le_one)
        (mul_le_mul hb (hB i _) (norm_nonneg _) zero_le_one)
      _ = 2 * B := by ring
  unfold qfbForwardCompensator
  calc
    _ ≤ ∑ i : Axis, ‖currentForwardRate b.1 0 i * V i b -
        currentBackwardRate b.1 0 i * qfbCurrentTranslate V (-step i) i b‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Axis, 2 * B := Finset.sum_le_sum (fun i _hi => hterm i)
    _ = 4 * B := by rw [Fin.sum_univ_two]; ring

/-- A raw gap coordinate is square integrable under the original product law. -/
theorem memLp_qfbGapCoordinate (ω : Environment) (start : Lattice) (k : ℕ) :
    MemLp (fun z : QuenchedSpace => z.1 k) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hid : MemLp id 2 (expMeasure (2 : ℝ)) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    simpa only [id_eq] using
      (SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2)
  have hk := hid.comp_measurePreserving
    ((hasLaw_dynkinRateTwoGapLaw_apply k).measurePreserving (measurable_pi_apply k))
  change MemLp (fun z : QuenchedSpace => z.1 k) 2
    (dynkinRateTwoGapLaw.prod (skeletonLaw ω start))
  exact hk.comp_fst (skeletonLaw ω start)

/-- Square integrability of one raw qfb innovation for a uniformly bounded
current. No measurability of `V` itself is needed: only countably many positions
occur at a fixed skeleton time. -/
theorem memLp_qfbRawCompletedInnovation {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) :
    MemLp (fun z => qfbRawCompletedInnovation V a start z k) 2
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hm := (stronglyMeasurable_qfbRawCompletedInnovation_product V a start k).mono
    (completedJumpFiltration.le (k + 1))
  have hJm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonJump V a start z.2 k) := by
    exact (stronglyMeasurable_qfbSkeletonJump V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hqm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonDrift V a start z.2 k) := by
    exact (stronglyMeasurable_qfbSkeletonDrift V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hJ : MemLp (fun z : QuenchedSpace => qfbSkeletonJump V a start z.2 k) 2 P :=
    MemLp.of_bound hJm.aestronglyMeasurable B
      (ae_of_all _ (fun z => norm_qfbSkeletonJump_le V hB a start z.2 k))
  have hprod : MemLp (fun z : QuenchedSpace =>
      z.1 k * qfbSkeletonDrift V a start z.2 k) 2 P := by
    apply (memLp_qfbGapCoordinate a.1 start k).of_le_mul (c := 4 * B)
      (Measurable.mul (measurable_pi_apply k |>.comp measurable_fst) hqm.measurable |>.aestronglyMeasurable)
    filter_upwards with z
    calc
      ‖z.1 k * qfbSkeletonDrift V a start z.2 k‖ =
          ‖z.1 k‖ * ‖qfbSkeletonDrift V a start z.2 k‖ := norm_mul _ _
      _ ≤ ‖z.1 k‖ * (4 * B) := mul_le_mul_of_nonneg_left
        (norm_qfbForwardCompensator_le V hB _) (norm_nonneg _)
      _ = (4 * B) * ‖z.1 k‖ := mul_comm _ _
  exact hJ.sub hprod

/-- Square integrability of every finite raw completed process. -/
theorem memLp_qfbRawCompletedProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (N : ℕ) :
    MemLp (qfbRawCompletedProcess V a start N) 2
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  unfold qfbRawCompletedProcess
  apply memLp_finsetSum (Finset.range N) (p := 2)
  intro k _hk
  exact memLp_qfbRawCompletedInnovation V hB a start k

/-- The raw process is adapted to the filtration containing both completed
clock and choice prefixes. -/
theorem adapted_qfbRawCompletedProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (qfbRawCompletedProcess V a start) := by
  intro N
  cases N with
  | zero =>
      change StronglyMeasurable[⊥] (qfbRawCompletedProcess V a start 0)
      have hz : qfbRawCompletedProcess V a start 0 = (fun _ => (0 : ℝ)) := by
        funext z
        rfl
      rw [hz]
      exact stronglyMeasurable_const
  | succ k =>
      change StronglyMeasurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE k (X := fun _ : ℕ => Choice))]
        (qfbRawCompletedProcess V a start (k + 1))
      unfold qfbRawCompletedProcess
      rw [← Finset.sum_fn]
      exact stronglyMeasurable_sum (Finset.range (k + 1)) (fun j hj =>
        (stronglyMeasurable_qfbRawCompletedInnovation_product V a start j).mono
          (completedJumpMeasurableSpace_prod_mono
            (Filtration.piLE.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
            (Filtration.piLE.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))))

/-- Strong measurability of the local prefix innovation, including its real
holding coordinate. -/
theorem stronglyMeasurable_qfbNextCompletedInnovation {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ} :
    StronglyMeasurable (qfbNextCompletedInnovation V a start (k := k)) := by
  apply StronglyMeasurable.sub
  · exact ((measurable_of_countable (fun q : ((i : Finset.Iic k) → Choice) × Choice =>
      qfbSignedJump V (qfbPrefixState U a start q.1) q.2)).comp
      (by fun_prop : Measurable (fun q :
        (((i : Finset.Iic k) → ℝ) × ((i : Finset.Iic k) → Choice)) × (ℝ × Choice) =>
          (q.1.2, q.2.2)))).stronglyMeasurable
  · apply StronglyMeasurable.mul
    · exact measurable_snd.fst.stronglyMeasurable
    · exact ((measurable_of_countable (fun h : (i : Finset.Iic k) → Choice =>
        qfbForwardCompensator U V (qfbPrefixState U a start h))).comp
        (by fun_prop : Measurable (fun q :
          (((i : Finset.Iic k) → ℝ) × ((i : Finset.Iic k) → Choice)) × (ℝ × Choice) =>
            q.1.2))).stronglyMeasurable

/-- The next raw qfb innovation has zero conditional expectation given both
completed prefixes. -/
theorem condExp_qfbRawCompletedInnovation_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw a.1 start)[
      fun z => qfbRawCompletedInnovation V a start z (k + 1) |
        (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE k (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw a.1 start] 0 := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let X := completedJumpPrefix k
  let Y := completedJumpNext k
  let H := qfbNextCompletedInnovation V a start (k := k)
  have hXY (z : QuenchedSpace) : H (X z, Y z) =
      qfbRawCompletedInnovation V a start z (k + 1) :=
    qfbNextCompletedInnovation_apply V a start z
  have hfun : (fun z => qfbRawCompletedInnovation V a start z (k + 1)) =
      (fun z => H (X z, Y z)) := funext (fun z => (hXY z).symm)
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact (memLp_qfbRawCompletedInnovation V hB a start (k + 1)).integrable one_le_two
  have hX : Measurable X := by
    unfold X completedJumpPrefix
    fun_prop
  have hY : Measurable Y := by
    unfold Y completedJumpNext
    fun_prop
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable
    (stronglyMeasurable_qfbNextCompletedInnovation V a start) hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel a.1 start k :=
    condDistrib_completedJumpNext a.1 start k
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) = completedJumpNextKernel a.1 start k (X z) :=
    ae_of_ae_map hX.aemeasurable hdist
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_qfbNextCompletedInnovation V a start (X z)

/-- Initial outgoing signed-jump mean under the literal first-choice law. -/
theorem integral_qfbSkeletonJump_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    (∫ C, qfbSkeletonJump V a start C 0 ∂skeletonLaw a.1 start) =
      qfbForwardCompensator U V (jointTranslate U start a) / 2 := by
  let b := jointTranslate U start a
  calc
    _ = ∫ c, qfbSignedJump V b c ∂(skeletonLaw a.1 start).map (fun C => C 0) := by
      symm
      exact integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable
    _ = ∫ c, qfbSignedJump V b c ∂(choicePMF a.1 start).toMeasure := by
      rw [skeletonLaw_map_zero]
    _ = ∑ c : Choice, (currentRate a.1 start c / 2) * qfbSignedJump V b c := by
      rw [PMF.integral_eq_sum]
      apply Finset.sum_congr rfl
      intro c _hc
      simp only [choicePMF_apply]
      rw [ENNReal.toReal_ofReal
        (div_nonneg (currentRate_nonneg a.1 start c) (by norm_num)),
        RCLike.real_smul_eq_coe_mul]
      rfl
    _ = ∑ c : Choice, (currentRate b.1 0 c / 2) * qfbSignedJump V b c := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [currentRate_translate]
      rfl
    _ = _ := qfbSignedJump_weightedMean V b

/-- The initial raw innovation also has expectation zero. -/
theorem integral_qfbRawCompletedInnovation_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U) (start : Lattice) :
    (∫ z, qfbRawCompletedInnovation V a start z 0
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) = 0 := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let b := jointTranslate U start a
  let q := qfbForwardCompensator U V b
  have hJm : StronglyMeasurable (fun C => qfbSkeletonJump V a start C 0) :=
    (stronglyMeasurable_qfbSkeletonJump V a start 0).mono (Filtration.piLE.le 0)
  have hJi : Integrable (fun C => qfbSkeletonJump V a start C 0) (skeletonLaw a.1 start) :=
    Integrable.of_bound hJm.aestronglyMeasurable B
      (ae_of_all _ (fun C => norm_qfbSkeletonJump_le V hB a start C 0))
  have hPi : Integrable (fun z => qfbRawCompletedInnovation V a start z 0) P :=
    (memLp_qfbRawCompletedInnovation V hB a start 0).integrable one_le_two
  change (∫ z, qfbRawCompletedInnovation V a start z 0
    ∂dynkinRateTwoGapLaw.prod (skeletonLaw a.1 start)) = 0
  rw [integral_prod _ hPi]
  have hinner (T : ℕ → ℝ) :
      (∫ C, qfbRawCompletedInnovation V a start (T, C) 0 ∂skeletonLaw a.1 start) =
        q / 2 - T 0 * q := by
    change (∫ C, (qfbSkeletonJump V a start C 0 - T 0 * q)
      ∂skeletonLaw a.1 start) = _
    rw [integral_sub hJi (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_qfbSkeletonJump_zero]
  simp_rw [hinner]
  rw [integral_sub (integrable_const _)
    ((integrable_dynkinRateTwoGapLaw_apply 0).mul_const q),
    integral_const, probReal_univ, one_smul, integral_mul_const,
    integral_dynkinRateTwoGapLaw_apply]
  ring

/-- **Forward qfb completed-jump martingale.**  This uses the original
augmented skeleton, the original independent exponential gaps and the actual
history-dependent outgoing choices. -/
theorem martingale_qfbRawCompletedProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U) (start : Lattice) :
    Martingale (qfbRawCompletedProcess V a start) completedJumpFiltration
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  apply martingale_nat (adapted_qfbRawCompletedProcess V a start)
    (fun N => (memLp_qfbRawCompletedProcess V hB a start N).integrable one_le_two)
  intro N
  cases N with
  | zero =>
      change qfbRawCompletedProcess V a start 0 =ᵐ[dynkinQuenchedClockSkeletonLaw a.1 start]
        (dynkinQuenchedClockSkeletonLaw a.1 start)[qfbRawCompletedProcess V a start 1 | ⊥]
      rw [condExp_bot]
      have hsum : qfbRawCompletedProcess V a start 1 =
          fun z => qfbRawCompletedInnovation V a start z 0 := by
        funext z
        simp [qfbRawCompletedProcess]
      rw [hsum, integral_qfbRawCompletedInnovation_zero V hB]
      exact EventuallyEq.rfl
  | succ k =>
      change qfbRawCompletedProcess V a start (k + 1) =ᵐ[
        dynkinQuenchedClockSkeletonLaw a.1 start]
        (dynkinQuenchedClockSkeletonLaw a.1 start)[qfbRawCompletedProcess V a start (k + 2) |
          (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
            (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      have hdecomp : qfbRawCompletedProcess V a start (k + 2) =
          qfbRawCompletedProcess V a start (k + 1) +
            (fun z => qfbRawCompletedInnovation V a start z (k + 1)) := by
        funext z
        simp [qfbRawCompletedProcess, Finset.sum_range_succ]
      rw [hdecomp]
      have hcondM : (dynkinQuenchedClockSkeletonLaw a.1 start)[
          qfbRawCompletedProcess V a start (k + 1) |
            (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
              (Filtration.piLE k (X := fun _ : ℕ => Choice))] =
          qfbRawCompletedProcess V a start (k + 1) :=
        condExp_of_stronglyMeasurable (completedJumpFiltration.le (k + 1))
          (adapted_qfbRawCompletedProcess V a start (k + 1))
          ((memLp_qfbRawCompletedProcess V hB a start (k + 1)).integrable one_le_two)
      filter_upwards [condExp_add
          ((memLp_qfbRawCompletedProcess V hB a start (k + 1)).integrable one_le_two)
          ((memLp_qfbRawCompletedInnovation V hB a start (k + 1)).integrable one_le_two)
          ((Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
            (Filtration.piLE k (X := fun _ : ℕ => Choice))),
        condExp_qfbRawCompletedInnovation_succ V hB a start k] with z hadd hzero
      rw [hadd, hcondM]
      simp only [Pi.add_apply, Pi.zero_apply] at hzero ⊢
      rw [hzero, add_zero]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Predictable qfb bracket increment evaluated on a completed prefix. -/
def qfbNextBracketDensity {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : ((i : Finset.Iic k) → ℝ) × ((i : Finset.Iic k) → Choice)) : ℝ :=
  qfbForwardBracketDensity U V (qfbPrefixState U a start p.2) / 2

/-- **Exact completed-prefix conditional second moment.**  The right side is
literally half `qfbForwardBracketDensity` at the augmented pre-jump state. -/
theorem condExp_qfbRawCompletedInnovation_sq_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw a.1 start)[
      fun z => (qfbRawCompletedInnovation V a start z (k + 1)) ^ 2 |
        (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE k (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw a.1 start]
      fun z => qfbNextBracketDensity V a start (completedJumpPrefix k z) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let X := completedJumpPrefix k
  let Y := completedJumpNext k
  let H : (((i : Finset.Iic k) → ℝ) × ((i : Finset.Iic k) → Choice)) ×
      (ℝ × Choice) → ℝ := fun q => (qfbNextCompletedInnovation V a start q) ^ 2
  have hXY (z : QuenchedSpace) : H (X z, Y z) =
      (qfbRawCompletedInnovation V a start z (k + 1)) ^ 2 := by
    unfold H
    rw [qfbNextCompletedInnovation_apply]
  have hfun : (fun z => (qfbRawCompletedInnovation V a start z (k + 1)) ^ 2) =
      (fun z => H (X z, Y z)) := funext (fun z => (hXY z).symm)
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact (memLp_qfbRawCompletedInnovation V hB a start (k + 1)).integrable_sq
  have hX : Measurable X := by
    unfold X completedJumpPrefix
    fun_prop
  have hY : Measurable Y := by
    unfold Y completedJumpNext
    fun_prop
  have hH : StronglyMeasurable H :=
    (stronglyMeasurable_qfbNextCompletedInnovation V a start).measurable.pow_const 2 |>.stronglyMeasurable
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable hH hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel a.1 start k :=
    condDistrib_completedJumpNext a.1 start k
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) = completedJumpNextKernel a.1 start k (X z) :=
    ae_of_ae_map hX.aemeasurable hdist
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
    fun z => qfbNextBracketDensity V a start (X z)
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_qfbNextCompletedInnovation_sq V a start (X z)

/-- A single bound valid for both components of the literal tiled current. -/
theorem exists_tiledArrowWeightedOriginCurrent_common_bound
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ B : ℝ, ∀ i a, ‖tiledArrowWeightedOriginCurrent G U ν hν P i a‖ ≤ B := by
  let A : Axis → ℝ := fun i => Classical.choose
    (exists_tiledArrowWeightedOriginCurrent_bound G U ν hν P i)
  have hA0 (i : Axis) : 0 ≤ A i :=
    (Classical.choose_spec (exists_tiledArrowWeightedOriginCurrent_bound G U ν hν P i)).1
  have hA (i : Axis) (a : Environment × GridOffset U) :
      ‖tiledArrowWeightedOriginCurrent G U ν hν P i a‖ ≤ A i :=
    (Classical.choose_spec (exists_tiledArrowWeightedOriginCurrent_bound G U ν hν P i)).2 a
  refine ⟨A 0 + A 1, ?_⟩
  intro i a
  fin_cases i
  · exact (hA 0 a).trans (by linarith [hA0 1])
  · exact (hA 1 a).trans (by linarith [hA0 0])

/-- The literal tiled qfb current gives a completed-jump martingale with no
extra boundedness premise. -/
theorem martingale_qfbRawCompletedProcess_tiled
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice) :
    Martingale (qfbRawCompletedProcess (tiledArrowWeightedOriginCurrent G U ν hν P)
      a start) completedJumpFiltration (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  exact martingale_qfbRawCompletedProcess _ hB a start

/-- The literal tiled qfb current has the same exact conditional bracket
identification, again with no extra premise. -/
theorem condExp_qfbRawCompletedInnovation_sq_tiled
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw a.1 start)[
      fun z => (qfbRawCompletedInnovation (tiledArrowWeightedOriginCurrent G U ν hν P)
        a start z (k + 1)) ^ 2 |
        (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE k (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw a.1 start]
      fun z => qfbNextBracketDensity (tiledArrowWeightedOriginCurrent G U ν hν P)
        a start (completedJumpPrefix k z) := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  exact condExp_qfbRawCompletedInnovation_sq_succ _ hB a start k

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
