/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardRealTimeCorrection

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Conditional cancellation of the qfb terminal second-moment defect

The overshoot occupation `O * qfbForwardBracketDensity`, the squared qfb
straddling correction and its mixed term with the stopped completed process
are kept on the same path.  On every fixed real-time stratum their signed
combination has conditional mean zero.  This is the local cancellation behind
the fixed-time occupation identity; it is not yet a summation over the random
count strata or an optional-sampling theorem for the qfb bracket.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Forward bracket density at an augmented skeleton state. -/
def qfbSkeletonBracketDensity {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) : ℝ :=
  qfbForwardBracketDensity U V (tiledSkeletonState U a start C k)

/-- The skeleton bracket is measurable from the choices through its index. -/
theorem stronglyMeasurable_qfbSkeletonBracketDensity {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[Filtration.piLE k]
      (qfbSkeletonBracketDensity V a start · k) := by
  apply stronglyMeasurable_of_dependsOn_piLE
  intro C D hCD
  have hw : walkState start C k = walkState start D k := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    exact hCD j (Nat.le_of_lt hj)
  unfold qfbSkeletonBracketDensity tiledSkeletonState
  change qfbForwardBracketDensity U V (jointTranslate U (walkState start C k) a) =
    qfbForwardBracketDensity U V (jointTranslate U (walkState start D k) a)
  rw [hw]

/-- A uniform bound `B` on current components gives bracket bound `4*B^2`. -/
theorem qfbForwardBracketDensity_le_four_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (b : Environment × GridOffset U) :
    qfbForwardBracketDensity U V b ≤ 4 * B ^ 2 := by
  have hsq (i : Axis) (x : Environment × GridOffset U) : (V i x) ^ 2 ≤ B ^ 2 := by
    calc
      (V i x) ^ 2 = ‖V i x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB i x) 2
  unfold qfbForwardBracketDensity
  calc
    _ ≤ ∑ _i : Axis, (B ^ 2 + B ^ 2) := by
      apply Finset.sum_le_sum
      intro i _hi
      calc
        currentForwardRate b.1 0 i * (V i b) ^ 2 +
            currentBackwardRate b.1 0 i * (qfbCurrentTranslate V (-step i) i b) ^ 2 ≤
            1 * B ^ 2 + 1 * B ^ 2 := add_le_add
          (mul_le_mul (currentRate_le_one b.1 0 (i, true)) (hsq i b)
            (sq_nonneg _) zero_le_one)
          (mul_le_mul (currentRate_le_one b.1 0 (i, false)) (hsq i _)
            (sq_nonneg _) zero_le_one)
        _ = B ^ 2 + B ^ 2 := by ring
    _ = 4 * B ^ 2 := by rw [Fin.sum_univ_two]; ring

/-- Norm form of the explicit bracket bound. -/
theorem norm_qfbForwardBracketDensity_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (b : Environment × GridOffset U) :
    ‖qfbForwardBracketDensity U V b‖ ≤ 4 * B ^ 2 := by
  rw [Real.norm_of_nonneg (qfbForwardBracketDensity_nonneg U V b)]
  exact qfbForwardBracketDensity_le_four_sq V hB b

/-- The residual overshoot on a fixed positive-time stratum is square
integrable under the original conditional exponential law. -/
theorem memLp_qfbOvershoot_cond {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    MemLp (fun z => quenchedOvershoot (s : ℝ) k z) 2
      ((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]) := by
  have hid : MemLp id 2 (expMeasure (2 : ℝ)) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    simpa only [id_eq] using
      (SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2)
  have h := hid.comp_measurePreserving
    ((hasLaw_quenchedOvershoot_cond_straddle a.1 start (s.coe_pos.mpr hs) k).measurePreserving
      (measurable_quenchedOvershoot (s : ℝ) k))
  exact h

/-- Full-space strong measurability of the skeleton bracket along the original
choice path. -/
theorem stronglyMeasurable_qfbSkeletonBracketDensity_path {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonBracketDensity V a start z.2 k) := by
  exact (stronglyMeasurable_qfbSkeletonBracketDensity V a start k).comp_measurable
    (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)

/-- The qfb straddling correction is square integrable on every fixed
positive-time stratum, without any bounded-count premise. -/
theorem memLp_qfbStraddleCorrection_cond {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    MemLp (fun z => qfbStraddleCorrection V a start (s : ℝ) k z) 2
      ((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]) := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  have hJm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonJump V a start z.2 k) :=
    (stronglyMeasurable_qfbSkeletonJump V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hJ : MemLp (fun z : QuenchedSpace => qfbSkeletonJump V a start z.2 k) 2 Q :=
    MemLp.of_bound hJm.aestronglyMeasurable B
      (ae_of_all _ (fun z => norm_qfbSkeletonJump_le V hB a start z.2 k))
  have hqm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonDrift V a start z.2 k) :=
    (stronglyMeasurable_qfbSkeletonDrift V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hO : MemLp (fun z => quenchedOvershoot (s : ℝ) k z) 2 Q :=
    memLp_qfbOvershoot_cond a start hs k
  have hOq : MemLp (fun z => quenchedOvershoot (s : ℝ) k z *
      qfbSkeletonDrift V a start z.2 k) 2 Q := by
    apply hO.of_le_mul (c := 4 * B)
      (((measurable_quenchedOvershoot (s : ℝ) k).mul hqm.measurable).aestronglyMeasurable)
    filter_upwards with z
    calc
      ‖quenchedOvershoot (s : ℝ) k z * qfbSkeletonDrift V a start z.2 k‖ =
          ‖quenchedOvershoot (s : ℝ) k z‖ * ‖qfbSkeletonDrift V a start z.2 k‖ := norm_mul _ _
      _ ≤ ‖quenchedOvershoot (s : ℝ) k z‖ * (4 * B) :=
        mul_le_mul_of_nonneg_left (norm_qfbForwardCompensator_le V hB _) (norm_nonneg _)
      _ = (4 * B) * ‖quenchedOvershoot (s : ℝ) k z‖ := mul_comm _ _
  exact hJ.sub hOq

/-- Remaining overshoot occupation as a function of a positive-count past and
residual/choice pair. -/
def qfbRealTimeOvershootBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (q : ((↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) ×
      (ℝ × Choice)) : ℝ :=
  q.2.1 * qfbForwardBracketDensity U V (qfbPrefixState U a start q.1.2)

/-- Exact kernel integral of the remaining overshoot occupation. -/
theorem integral_qfbRealTimeOvershootBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : (↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) :
    (∫ y, qfbRealTimeOvershootBracket V a start (p, y)
      ∂realTimeNextKernel a.1 start k p) =
      qfbForwardBracketDensity U V (qfbPrefixState U a start p.2) / 2 := by
  let d := qfbForwardBracketDensity U V (qfbPrefixState U a start p.2)
  let ν : Measure Choice := nextChoiceKernel a.1 start k p.2
  have hK : realTimeNextKernel a.1 start k p = (expMeasure (2 : ℝ)).prod ν := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  rw [hK]
  change (∫ y : ℝ × Choice, y.1 * d ∂((expMeasure (2 : ℝ)).prod ν)) = d / 2
  rw [integral_prod_mul (fun r : ℝ => r) (fun _c : Choice => d),
    integral_id_expMeasure_two', integral_const, probReal_univ, one_smul]
  ring

/-- Path form of the positive-count remaining overshoot occupation. -/
theorem qfbRealTimeOvershootBracket_apply {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) {k : ℕ}
    (z : QuenchedSpace) :
    qfbRealTimeOvershootBracket V a start (realTimePast k z, realTimeNext s k z) =
      quenchedOvershoot s (k + 1) z * qfbSkeletonBracketDensity V a start z.2 (k + 1) := by
  have hw : walkState start (prefixChoices (frestrictLe k z.2)) (k + 1) =
      walkState start z.2 (k + 1) := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
  unfold qfbRealTimeOvershootBracket qfbSkeletonBracketDensity qfbPrefixState
    tiledSkeletonState realTimeNext
  change quenchedOvershoot s (k + 1) z * qfbForwardBracketDensity U V
    (jointTranslate U (walkState start (prefixChoices (frestrictLe k z.2)) (k + 1)) a) = _
  rw [hw]

/-- Strong measurability of the positive-count overshoot occupation. -/
theorem stronglyMeasurable_qfbRealTimeOvershootBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ} :
    StronglyMeasurable (qfbRealTimeOvershootBracket V a start (k := k)) := by
  apply StronglyMeasurable.mul
  · exact measurable_snd.fst.stronglyMeasurable
  · exact ((measurable_of_countable (fun h : (j : Finset.Iic k) → Choice =>
      qfbForwardBracketDensity U V (qfbPrefixState U a start h))).comp
      (by fun_prop : Measurable (fun q :
        ((↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) ×
          (ℝ × Choice) => q.1.2))).stronglyMeasurable

/-- The remaining overshoot occupation is square integrable on successor
strata under the uniform current bound. -/
theorem memLp_qfbOvershootBracket_cond_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    MemLp (fun z => quenchedOvershoot (s : ℝ) (k + 1) z *
      qfbSkeletonBracketDensity V a start z.2 (k + 1)) 2
      ((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) (k + 1)]) := by
  let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) (k + 1)]
  have hO : MemLp (fun z => quenchedOvershoot (s : ℝ) (k + 1) z) 2 Q :=
    memLp_qfbOvershoot_cond a start hs (k + 1)
  have hm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonBracketDensity V a start z.2 (k + 1)) :=
    stronglyMeasurable_qfbSkeletonBracketDensity_path V a start (k + 1)
  apply hO.of_le_mul (c := 4 * B ^ 2)
    (((measurable_quenchedOvershoot (s : ℝ) (k + 1)).mul hm.measurable).aestronglyMeasurable)
  filter_upwards with z
  calc
    ‖quenchedOvershoot (s : ℝ) (k + 1) z *
        qfbSkeletonBracketDensity V a start z.2 (k + 1)‖ =
        ‖quenchedOvershoot (s : ℝ) (k + 1) z‖ *
          ‖qfbSkeletonBracketDensity V a start z.2 (k + 1)‖ := norm_mul _ _
    _ ≤ ‖quenchedOvershoot (s : ℝ) (k + 1) z‖ * (4 * B ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_qfbForwardBracketDensity_le V hB _) (norm_nonneg _)
    _ = (4 * B ^ 2) * ‖quenchedOvershoot (s : ℝ) (k + 1) z‖ := mul_comm _ _

/-- Conditional remaining-bracket occupation on successor strata. -/
theorem condExp_qfbOvershootBracket_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) (k + 1)]
    Q[fun z => quenchedOvershoot (s : ℝ) (k + 1) z *
        qfbSkeletonBracketDensity V a start z.2 (k + 1) |
      MeasurableSpace.comap (realTimePast k) inferInstance] =ᵐ[Q]
      fun z => qfbSkeletonBracketDensity V a start z.2 (k + 1) / 2 := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle (s : ℝ) (k + 1)]
  let X := realTimePast k
  let Y := realTimeNext (s : ℝ) k
  let H := qfbRealTimeOvershootBracket V a start (k := k)
  have hfun : (fun z => quenchedOvershoot (s : ℝ) (k + 1) z *
      qfbSkeletonBracketDensity V a start z.2 (k + 1)) =
      (fun z => H (X z, Y z)) := funext fun z =>
    (qfbRealTimeOvershootBracket_apply V a start (s : ℝ) z).symm
  have hfi : Integrable (fun z => H (X z, Y z)) Q := by
    rw [← hfun]
    exact (memLp_qfbOvershootBracket_cond_succ V hB a start hs k).integrable one_le_two
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast k) (measurable_realTimeNext (s : ℝ) k).aemeasurable
    (stronglyMeasurable_qfbRealTimeOvershootBracket V a start) hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel a.1 start k :=
    condDistrib_realTimeNext_succ a.1 start (s.coe_pos.mpr hs) k
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) =
      realTimeNextKernel a.1 start k (X z) :=
    ae_of_ae_map (measurable_realTimePast k).aemeasurable hdist
  have hpast : (fun z => qfbForwardBracketDensity U V
      (qfbPrefixState U a start (X z).2) / 2) =
      (fun z => qfbSkeletonBracketDensity V a start z.2 (k + 1) / 2) := by
    funext z
    have hw : walkState start (prefixChoices (frestrictLe k z.2)) (k + 1) =
        walkState start z.2 (k + 1) := by
      apply walkState_congr_of_choice_prefix
      intro j hj
      simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
    unfold qfbPrefixState qfbSkeletonBracketDensity tiledSkeletonState X realTimePast
    change qfbForwardBracketDensity U V (jointTranslate U
      (walkState start (prefixChoices (frestrictLe k z.2)) (k + 1)) a) / 2 = _
    rw [hw]
  rw [hfun, ← hpast]
  change Q[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[Q]
    fun z => qfbForwardBracketDensity U V (qfbPrefixState U a start (X z).2) / 2
  filter_upwards [hcond, hdist'] with z hz hkern
  rw [hz, hkern]
  exact integral_qfbRealTimeOvershootBracket V a start (X z)

/-- Conditional remaining-bracket occupation on the initial stratum. -/
theorem condExp_qfbOvershootBracket_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) 0]
    Q[fun z => quenchedOvershoot (s : ℝ) 0 z *
        qfbSkeletonBracketDensity V a start z.2 0 | realTimeStratumPast 0] =ᵐ[Q]
      fun z => qfbSkeletonBracketDensity V a start z.2 0 / 2 := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle (s : ℝ) 0]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero a.1 start (s.coe_pos.mpr hs) 0)
  let Y := initialRealTimeNext (s : ℝ)
  let d := qfbForwardBracketDensity U V (jointTranslate U start a)
  let H : ℝ × Choice → ℝ := fun y => y.1 * d
  have hfun : (fun z => quenchedOvershoot (s : ℝ) 0 z *
      qfbSkeletonBracketDensity V a start z.2 0) = (fun z => H (Y z)) := by
    funext z
    rfl
  have hHm : StronglyMeasurable H := measurable_fst.stronglyMeasurable.mul stronglyMeasurable_const
  have hlaw : HasLaw Y ((expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure) Q :=
    hasLaw_initialRealTimeNext_zero a.1 start (s.coe_pos.mpr hs)
  have htransport := hlaw.integral_comp (f := H) hHm.aestronglyMeasurable
  have hconst : (fun _z : QuenchedSpace => d / 2) =
      (fun z => qfbSkeletonBracketDensity V a start z.2 0 / 2) := by
    funext z
    rfl
  rw [← hconst]
  change Q[fun z => quenchedOvershoot (s : ℝ) 0 z *
    qfbSkeletonBracketDensity V a start z.2 0 | ⊥] =ᵐ[Q] fun _ => d / 2
  rw [condExp_bot]
  apply ae_of_all
  intro z
  change (∫ z, quenchedOvershoot (s : ℝ) 0 z *
    qfbSkeletonBracketDensity V a start z.2 0 ∂Q) = d / 2
  rw [hfun]
  rw [show (∫ z, H (Y z) ∂Q) = ∫ y, H y
    ∂(expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure from htransport]
  change (∫ y : ℝ × Choice, y.1 * d
    ∂(expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure) = d / 2
  rw [integral_prod_mul (fun r : ℝ => r) (fun _c : Choice => d),
    integral_id_expMeasure_two', integral_const, probReal_univ, one_smul]
  ring

/-- Unified conditional remaining-bracket occupation on every fixed stratum. -/
theorem condExp_qfbOvershootBracket_stratum {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
    Q[fun z => quenchedOvershoot (s : ℝ) k z *
        qfbSkeletonBracketDensity V a start z.2 k | realTimeStratumPast k] =ᵐ[Q]
      fun z => qfbSkeletonBracketDensity V a start z.2 k / 2 := by
  cases k with
  | zero => exact condExp_qfbOvershootBracket_zero V a start hs
  | succ k => exact condExp_qfbOvershootBracket_succ V hB a start hs k

/-- Age of the holding interval on a fixed stratum. -/
def qfbStraddleAge (s : ℝ) (k : ℕ) (z : QuenchedSpace) : ℝ :=
  match k with
  | 0 => s
  | a + 1 => realTimeCurrentAge s (realTimePast a z).1

/-- Past age times the current qfb forward drift on a fixed stratum. -/
def qfbStraddleAgeDrift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) (k : ℕ)
    (z : QuenchedSpace) : ℝ :=
  qfbStraddleAge s k z * qfbSkeletonDrift V a start z.2 k

/-- Completed raw value before the next jump, minus the past age drift. -/
def qfbStraddleBase {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) (k : ℕ)
    (z : QuenchedSpace) : ℝ :=
  qfbRawCompletedProcess V a start k z - qfbStraddleAgeDrift V a start s k z

/-- The raw process through `a+1` arrivals is measurable from the real-time
past with gaps through `a` and choices through `a`. -/
theorem stronglyMeasurable_qfbRawCompletedProcess_realTimePast {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (realTimePast k) inferInstance]
      (qfbRawCompletedProcess V a start (k + 1)) := by
  apply (adapted_qfbRawCompletedProcess V a start (k + 1)).mono
  change ((Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
    (Filtration.piLE k (X := fun _ : ℕ => Choice))) ≤ _
  rw [completedJumpPast_eq_comap_prefix, completedJumpPrefix_eq_realTimePastToCompletedPrefix]
  exact ((measurable_realTimePastToCompletedPrefix k).comp
    (Measurable.of_comap_le le_rfl)).comap_le

/-- The current drift before jump `a+1` is already determined by the earlier
real-time past; the future outgoing choice is not needed. -/
theorem stronglyMeasurable_qfbSkeletonDrift_realTimePast {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (realTimePast k) inferInstance]
      (fun z : QuenchedSpace => qfbSkeletonDrift V a start z.2 (k + 1)) := by
  have hloc : StronglyMeasurable[Filtration.piLE k]
      (qfbSkeletonDrift V a start · (k + 1)) := by
    apply stronglyMeasurable_of_dependsOn_piLE
    intro C D hCD
    have hw : walkState start C (k + 1) = walkState start D (k + 1) := by
      apply walkState_congr_of_choice_prefix
      intro j hj
      exact hCD j (Nat.le_of_lt_succ hj)
    unfold qfbSkeletonDrift tiledSkeletonState
    change qfbForwardCompensator U V (jointTranslate U (walkState start C (k + 1)) a) =
      qfbForwardCompensator U V (jointTranslate U (walkState start D (k + 1)) a)
    rw [hw]
  have hprod : StronglyMeasurable[completedJumpFiltration (k + 1)]
      (fun z : QuenchedSpace => qfbSkeletonDrift V a start z.2 (k + 1)) :=
    hloc.comp_measurable measurable_snd
  apply hprod.mono
  change ((Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
    (Filtration.piLE k (X := fun _ : ℕ => Choice))) ≤ _
  rw [completedJumpPast_eq_comap_prefix, completedJumpPrefix_eq_realTimePastToCompletedPrefix]
  exact ((measurable_realTimePastToCompletedPrefix k).comp
    (Measurable.of_comap_le le_rfl)).comap_le

/-- The age/drift term is measurable from the literal stratum past. -/
theorem stronglyMeasurable_qfbStraddleAgeDrift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (qfbStraddleAgeDrift V a start s k) := by
  cases k with
  | zero =>
      have hfun : qfbStraddleAgeDrift V a start s 0 = fun _ : QuenchedSpace =>
          s * qfbForwardCompensator U V (jointTranslate U start a) := by
        funext z
        rfl
      rw [hfun]
      exact stronglyMeasurable_const
  | succ k =>
      apply StronglyMeasurable.mul (mα := realTimeStratumPast (k + 1))
      · apply Measurable.stronglyMeasurable
        exact (measurable_realTimeCurrentAge s k).comp
          ((Measurable.of_comap_le le_rfl).fst)
      · exact stronglyMeasurable_qfbSkeletonDrift_realTimePast V a start k

/-- The full pre-jump residual base is measurable from the stratum past. -/
theorem stronglyMeasurable_qfbStraddleBase {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (qfbStraddleBase V a start s k) := by
  cases k with
  | zero =>
      change StronglyMeasurable[⊥] (qfbRawCompletedProcess V a start 0 -
        qfbStraddleAgeDrift V a start s 0)
      have hzero : qfbRawCompletedProcess V a start 0 = (fun _ : QuenchedSpace => (0 : ℝ)) := by
        funext z
        rfl
      rw [hzero]
      exact stronglyMeasurable_const.sub (stronglyMeasurable_qfbStraddleAgeDrift V a start s 0)
  | succ k =>
      exact (stronglyMeasurable_qfbRawCompletedProcess_realTimePast V a start k).sub
        (stronglyMeasurable_qfbStraddleAgeDrift V a start s (k + 1))

/-- On every good fixed stratum the actual qfb residual is the pre-jump base:
no future choice or residual overshoot occurs on its right side. -/
theorem qfbForwardResidual_eq_straddleBase {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ} {k : ℕ}
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hk : z ∈ quenchedStraddle s k) :
    qfbForwardResidual U V a start s z = qfbStraddleBase V a start s k z := by
  have hclock : realizedJumpClock z.1 = goodJumpClock z.1 hg :=
    realizedJumpClock_of_good z.1 hg
  have hcount : (realizedJumpClock z.1).count s = k := by
    rw [hclock]
    exact goodJumpClock_count_eq_of_quenchedStraddle z hg hk
  have hs : 0 ≤ s := (show 0 ≤ SquareIce.PoissonRestart.arrival quenchedGap k z by
    unfold SquareIce.PoissonRestart.arrival
    exact Finset.sum_nonneg fun j _hj => (hg.positive j).le).trans hk.1
  have hstart : (realizedJumpClock z.1).holdingStart k =
      SquareIce.PoissonRestart.arrival quenchedGap k z := by
    rw [hclock]
    exact goodJumpClock_holdingStart_eq_poissonArrival z hg k
  have hAge : s - (realizedJumpClock z.1).holdingStart k = qfbStraddleAge s k z := by
    cases k with
    | zero =>
        simp [qfbStraddleAge, JumpClock.holdingStart]
    | succ k =>
        have hsum : (∑ j : ↥(Finset.range (k + 1)), (realTimePast k z).1 j) =
            SquareIce.PoissonRestart.arrival quenchedGap (k + 1) z := by
          rw [show (∑ j : ↥(Finset.range (k + 1)), (realTimePast k z).1 j) =
            ∑ j ∈ Finset.range (k + 1), z.1 j by
              exact Finset.sum_attach (Finset.range (k + 1)) (fun j => z.1 j)]
          rfl
        change s - (realizedJumpClock z.1).holdingStart (k + 1) =
          realTimeCurrentAge s (realTimePast k z).1
        rw [hstart]
        unfold realTimeCurrentAge
        rw [hsum]
  rw [qfbForwardResidual_eq_rawCompletedProcess_sub_unfinished V a start hs z hg, hcount]
  unfold qfbStraddleBase qfbStraddleAgeDrift qfbSkeletonDrift
  rw [hAge]

/-- The stopped value minus correction is the same past-measurable base. -/
theorem stopped_sub_qfbStraddleCorrection_eq_base {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ} {k : ℕ}
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hk : z ∈ quenchedStraddle s k) :
    stoppedValue (qfbRawCompletedProcess V a start) (firstArrivalAfter s) z -
        qfbStraddleCorrection V a start s k z = qfbStraddleBase V a start s k z := by
  exact (qfbForwardResidual_eq_stopped_sub_straddleCorrection V a start z hg hk).symm.trans
    (qfbForwardResidual_eq_straddleBase V a start z hg hk)

/-- Uniform `L²` bound for the remaining overshoot bracket on every
positive-time stratum. -/
theorem memLp_qfbOvershootBracket_cond {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    MemLp (fun z => quenchedOvershoot (s : ℝ) k z *
      qfbSkeletonBracketDensity V a start z.2 k) 2
      ((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]) := by
  let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
  have hO : MemLp (fun z => quenchedOvershoot (s : ℝ) k z) 2 Q :=
    memLp_qfbOvershoot_cond a start hs k
  have hm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonBracketDensity V a start z.2 k) :=
    stronglyMeasurable_qfbSkeletonBracketDensity_path V a start k
  apply hO.of_le_mul (c := 4 * B ^ 2)
    (((measurable_quenchedOvershoot (s : ℝ) k).mul hm.measurable).aestronglyMeasurable)
  filter_upwards with z
  calc
    ‖quenchedOvershoot (s : ℝ) k z * qfbSkeletonBracketDensity V a start z.2 k‖ =
        ‖quenchedOvershoot (s : ℝ) k z‖ * ‖qfbSkeletonBracketDensity V a start z.2 k‖ :=
      norm_mul _ _
    _ ≤ ‖quenchedOvershoot (s : ℝ) k z‖ * (4 * B ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_qfbForwardBracketDensity_le V hB _) (norm_nonneg _)
    _ = (4 * B ^ 2) * ‖quenchedOvershoot (s : ℝ) k z‖ := mul_comm _ _

/-- The actual stopped raw process is square integrable on each fixed
stratum; on that stratum it is merely the finite process at `k+1`. -/
theorem memLp_qfbStoppedRawProcess_cond {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    MemLp (stoppedValue (qfbRawCompletedProcess V a start) (firstArrivalAfter (s : ℝ))) 2
      ((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]) := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  have hfin : MemLp (qfbRawCompletedProcess V a start (k + 1)) 2 Q :=
    memLp_qfbCond_of_memLp (quenchedStraddle_ne_zero a.1 start (s.coe_pos.mpr hs) k)
      (memLp_qfbRawCompletedProcess V hB a start (k + 1))
  apply hfin.ae_eq
  filter_upwards [ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k),
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (ae_goodRateTwoGaps_quenched a.1 start)] with z hz hgood
  rw [stoppedValue, firstArrivalAfter_eq_of_quenchedStraddle z hgood hz]
  rfl

/-- The past residual base is square integrable on every fixed stratum. -/
theorem memLp_qfbStraddleBase_cond {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    MemLp (qfbStraddleBase V a start (s : ℝ) k) 2
      ((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]) := by
  let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
  have hM := memLp_qfbStoppedRawProcess_cond V hB a start hs k
  have hR := memLp_qfbStraddleCorrection_cond V hB a start hs k
  apply (hM.sub hR).ae_eq
  filter_upwards [ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k),
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (ae_goodRateTwoGaps_quenched a.1 start)] with z hz hgood
  exact stopped_sub_qfbStraddleCorrection_eq_base V a start z hgood hz

/-- Remaining overshoot bracket plus the unfinished self/cross second-moment
residue of the stopped completed process. -/
def qfbStraddleSecondMomentDefect {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) (k : ℕ)
    (z : QuenchedSpace) : ℝ :=
  quenchedOvershoot s k z * qfbSkeletonBracketDensity V a start z.2 k +
    ((qfbStraddleCorrection V a start s k z) ^ 2 -
      2 * stoppedValue (qfbRawCompletedProcess V a start) (firstArrivalAfter s) z *
        qfbStraddleCorrection V a start s k z)

/-- **Exact conditional cancellation of the qfb terminal defect.**  The same
original path supplies all three terms; no independence of the residual from
the stopped value is assumed.  The past-measurable base and the proved zero
mean of the correction cancel precisely the mixed term. -/
theorem condExp_qfbStraddleSecondMomentDefect {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
    Q[qfbStraddleSecondMomentDefect V a start (s : ℝ) k | realTimeStratumPast k] =ᵐ[Q] 0 := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  let U : QuenchedSpace → ℝ := fun z => quenchedOvershoot (s : ℝ) k z *
    qfbSkeletonBracketDensity V a start z.2 k
  let R : QuenchedSpace → ℝ := qfbStraddleCorrection V a start (s : ℝ) k
  let M : QuenchedSpace → ℝ := stoppedValue (qfbRawCompletedProcess V a start)
    (firstArrivalAfter (s : ℝ))
  let X : QuenchedSpace → ℝ := qfbStraddleBase V a start (s : ℝ) k
  let D : QuenchedSpace → ℝ := fun z => qfbSkeletonBracketDensity V a start z.2 k
  have hRmem : MemLp R 2 Q := memLp_qfbStraddleCorrection_cond V hB a start hs k
  have hMmem : MemLp M 2 Q := memLp_qfbStoppedRawProcess_cond V hB a start hs k
  have hXmem : MemLp X 2 Q := memLp_qfbStraddleBase_cond V hB a start hs k
  have hUmem : MemLp U 2 Q := memLp_qfbOvershootBracket_cond V hB a start hs k
  have hUint : Integrable U Q := hUmem.integrable one_le_two
  have hRint : Integrable R Q := hRmem.integrable one_le_two
  have hR2int : Integrable (fun z => (R z) ^ 2) Q := hRmem.integrable_sq
  have hMRint : Integrable (fun z => 2 * M z * R z) Q := by
    apply ((hMmem.integrable_mul hRmem).const_mul 2).congr
    filter_upwards with z
    simp only [Pi.mul_apply]
    ring
  have hXRint : Integrable (fun z => X z * R z) Q := hXmem.integrable_mul hRmem
  have hCint : Integrable (qfbStraddleSecondMomentDefect V a start (s : ℝ) k) Q := by
    exact hUint.add (hR2int.sub hMRint)
  have hrep : (fun z => M z - R z) =ᵐ[Q] X := by
    filter_upwards [ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k),
      ProbabilityTheory.cond_absolutelyContinuous.ae_le
        (ae_goodRateTwoGaps_quenched a.1 start)] with z hz hgood
    exact stopped_sub_qfbStraddleCorrection_eq_base V a start z hgood hz
  have hCsimp : qfbStraddleSecondMomentDefect V a start (s : ℝ) k =ᵐ[Q]
      ((U - fun z => (R z) ^ 2) - (fun z => 2 * (X z * R z))) := by
    filter_upwards [hrep] with z hz
    have hM : M z = X z + R z := by
      have := hz
      linarith
    change U z + (R z ^ 2 - 2 * M z * R z) =
      U z - (R z ^ 2) - 2 * (X z * R z)
    rw [hM]
    ring
  have hRzero : Q[R | realTimeStratumPast k] =ᵐ[Q] 0 :=
    condExp_qfbStraddleCorrection_stratum V hB a start hs k
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℝ) (stronglyMeasurable_qfbStraddleBase V a start (s : ℝ) k)
    hXRint hRint
  have hXRzero : Q[fun z => X z * R z | realTimeStratumPast k] =ᵐ[Q] 0 := by
    filter_upwards [hpull, hRzero] with z hz hzero
    change Q[fun z => X z * R z | realTimeStratumPast k] z = 0
    calc
      _ = X z * Q[R | realTimeStratumPast k] z := hz
      _ = 0 := by rw [hzero]; simp
  have hXR2zero : Q[fun z => 2 * (X z * R z) | realTimeStratumPast k] =ᵐ[Q] 0 := by
    have hsmul := condExp_smul (2 : ℝ) (fun z => X z * R z) (realTimeStratumPast k) (μ := Q)
    filter_upwards [hsmul, hXRzero] with z hz hzero
    simp only [Pi.smul_apply, smul_eq_mul] at hz
    change Q[fun z => 2 * (X z * R z) | realTimeStratumPast k] z = 0
    have heq : (fun z => 2 * (X z * R z)) =
        (2 : ℝ) • (fun z => X z * R z) := by
      funext w
      simp
    rw [heq, hz, hzero]
    simp
  have hU : Q[U | realTimeStratumPast k] =ᵐ[Q] fun z => D z / 2 :=
    condExp_qfbOvershootBracket_stratum V hB a start hs k
  have hR2 : Q[fun z => (R z) ^ 2 | realTimeStratumPast k] =ᵐ[Q] fun z => D z / 2 :=
    condExp_qfbStraddleCorrection_sq_stratum V hB a start hs k
  have hchange := condExp_congr_ae (m := realTimeStratumPast k) (μ := Q) hCsimp
  have hsubOuter := condExp_sub (μ := Q) (hUint.sub hR2int) (hXRint.const_mul 2)
    (realTimeStratumPast k)
  have hinner := condExp_sub (μ := Q) hUint hR2int (realTimeStratumPast k)
  filter_upwards [hchange, hsubOuter, hinner, hU, hR2, hXR2zero] with z
    hzchange hzsub hzinner hzU hzR2 hzXR
  change Q[qfbStraddleSecondMomentDefect V a start (s : ℝ) k | realTimeStratumPast k] z = 0
  rw [hzchange]
  simp only [Pi.sub_apply] at hzsub hzinner
  rw [hzsub, hzinner, hzU, hzR2, hzXR]
  simp

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
