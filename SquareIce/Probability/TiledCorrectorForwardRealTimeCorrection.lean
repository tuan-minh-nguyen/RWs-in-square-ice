/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardJumpCompensation
import SquareIce.Probability.RealTimePreStoppingBridge

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# The qfb correction on the straddling holding interval

On a fixed real-time straddle, the first completed-arrival value after the
horizon differs from the qfb residual by the signed next current jump minus
its residual-overshoot drift.  The original next-choice law and the
memoryless rate-two overshoot give this correction conditional mean zero and
conditional second moment `qfbForwardBracketDensity / 2`.

This is a fixed-stratum terminal calculation.  It retains the random count,
the unfinished age drift and the augmented environment/grid-offset state.  It
is not yet an occupation integral identity, a real-time martingale statement,
or a backward-process theorem.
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

/-- Signed current jump minus residual-overshoot drift on the `k`-th
straddling holding interval. -/
def qfbStraddleCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) (k : ℕ)
    (z : QuenchedSpace) : ℝ :=
  qfbSignedJump V (tiledSkeletonState U a start z.2 k) (z.2 k) -
    quenchedOvershoot s k z *
      qfbForwardCompensator U V (tiledSkeletonState U a start z.2 k)

/-- The same correction as a function of a positive-count real-time past and
its independent residual-overshoot/next-choice pair. -/
def qfbRealTimeNextCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (q : ((↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) ×
      (ℝ × Choice)) : ℝ :=
  qfbSignedJump V (qfbPrefixState U a start q.1.2) q.2.2 -
    q.2.1 * qfbForwardCompensator U V (qfbPrefixState U a start q.1.2)

/-- The functional positive-count correction is the literal path correction. -/
theorem qfbRealTimeNextCorrection_apply {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) {k : ℕ}
    (z : QuenchedSpace) :
    qfbRealTimeNextCorrection V a start
      (realTimePast k z, realTimeNext s k z) =
      qfbStraddleCorrection V a start s (k + 1) z := by
  have hw : walkState start (prefixChoices (frestrictLe k z.2)) (k + 1) =
      walkState start z.2 (k + 1) := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
  unfold qfbRealTimeNextCorrection qfbStraddleCorrection qfbPrefixState
    tiledSkeletonState realTimeNext
  change qfbSignedJump V (jointTranslate U
      (walkState start (prefixChoices (frestrictLe k z.2)) (k + 1)) a) (z.2 (k + 1)) -
    quenchedOvershoot s (k + 1) z * qfbForwardCompensator U V (jointTranslate U
      (walkState start (prefixChoices (frestrictLe k z.2)) (k + 1)) a) = _
  rw [hw]

/-- Exact zero mean of the qfb residual-overshoot correction under the actual
real-time next kernel. -/
theorem integral_qfbRealTimeNextCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : (↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) :
    (∫ y, qfbRealTimeNextCorrection V a start (p, y)
      ∂realTimeNextKernel a.1 start k p) = 0 := by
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
  have hK : realTimeNextKernel a.1 start k p = (expMeasure (2 : ℝ)).prod ν := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  rw [hK]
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

/-- Exact second moment of the qfb residual-overshoot correction.  The
overshoot terms cancel exactly, leaving half the forward bracket density. -/
theorem integral_qfbRealTimeNextCorrection_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (p : (↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) :
    (∫ y, (qfbRealTimeNextCorrection V a start (p, y)) ^ 2
      ∂realTimeNextKernel a.1 start k p) =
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
  have hK : realTimeNextKernel a.1 start k p = μ.prod ν := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  rw [hK]
  change (∫ y, (J y.2 - y.1 * q) ^ 2 ∂μ.prod ν) = d / 2
  simp_rw [hexpand]
  erw [integral_add (hJ.sub (hHJ.const_mul 2)) hH,
    integral_sub hJ (hHJ.const_mul 2), integral_const_mul]
  have hJi : (∫ y : ℝ × Choice, (J y.2) ^ 2 ∂μ.prod ν) = d / 2 := by
    calc
      _ = μ.real Set.univ • ∫ c, (J c) ^ 2 ∂ν := integral_fun_snd _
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

/-- On every good fixed straddle, the qfb residual is the completed-arrival
martingale stopped at the first arrival after the horizon, minus the literal
straddling correction above. -/
theorem qfbForwardResidual_eq_stopped_sub_straddleCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ} {k : ℕ}
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hk : z ∈ quenchedStraddle s k) :
    qfbForwardResidual U V a start s z =
      stoppedValue (qfbRawCompletedProcess V a start) (firstArrivalAfter s) z -
        qfbStraddleCorrection V a start s k z := by
  have hclock : realizedJumpClock z.1 = goodJumpClock z.1 hg :=
    realizedJumpClock_of_good z.1 hg
  have hcount : (realizedJumpClock z.1).count s = k := by
    rw [hclock]
    exact goodJumpClock_count_eq_of_quenchedStraddle z hg hk
  have hstop : stoppedValue (qfbRawCompletedProcess V a start)
      (firstArrivalAfter s) z = qfbRawCompletedProcess V a start (k + 1) z := by
    rw [stoppedValue, firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
    rfl
  have hs : 0 ≤ s := (show 0 ≤ SquareIce.PoissonRestart.arrival quenchedGap k z by
    unfold SquareIce.PoissonRestart.arrival
    exact Finset.sum_nonneg fun j _hj => (hg.positive j).le).trans hk.1
  rw [qfbForwardResidual_eq_rawCompletedProcess_sub_unfinished V a start hs z hg,
    hcount, hstop]
  have hsucc : qfbRawCompletedProcess V a start (k + 1) z =
      qfbRawCompletedProcess V a start k z +
        qfbRawCompletedInnovation V a start z k := by
    simp [qfbRawCompletedProcess, Finset.sum_range_succ]
  rw [hsucc]
  have hstart : (realizedJumpClock z.1).holdingStart k =
      SquareIce.PoissonRestart.arrival quenchedGap k z := by
    rw [hclock]
    exact goodJumpClock_holdingStart_eq_poissonArrival z hg k
  have hover : quenchedOvershoot s k z = z.1 k +
      ((realizedJumpClock z.1).holdingStart k - s) := by
    rw [hstart]
    unfold quenchedOvershoot SquareIce.PoissonRestart.overshoot
    rw [SquareIce.PoissonRestart.arrival_succ]
    change SquareIce.PoissonRestart.arrival quenchedGap k z + z.1 k - s = _
    ring
  unfold qfbStraddleCorrection qfbRawCompletedInnovation
  rw [hover]
  ring

/-- Measurability of the positive-count functional correction. -/
theorem stronglyMeasurable_qfbRealTimeNextCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ} :
    StronglyMeasurable (qfbRealTimeNextCorrection V a start (k := k)) := by
  apply StronglyMeasurable.sub
  · exact ((measurable_of_countable (fun q : ((j : Finset.Iic k) → Choice) × Choice =>
      qfbSignedJump V (qfbPrefixState U a start q.1) q.2)).comp
      (by fun_prop : Measurable (fun q :
        ((↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) ×
          (ℝ × Choice) => (q.1.2, q.2.2)))).stronglyMeasurable
  · apply StronglyMeasurable.mul
    · exact measurable_snd.fst.stronglyMeasurable
    · exact ((measurable_of_countable (fun h : (j : Finset.Iic k) → Choice =>
        qfbForwardCompensator U V (qfbPrefixState U a start h))).comp
        (by fun_prop : Measurable (fun q :
          ((↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) ×
            (ℝ × Choice) => q.1.2))).stronglyMeasurable

/-- Conditioning on a nonzero-probability stratum preserves MemLp. -/
theorem memLp_qfbCond_of_memLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {f : Ω → E} {p : ℝ≥0∞}
    (hA : P A ≠ 0) (hf : MemLp f p P) : MemLp f p (P[|A]) := by
  unfold ProbabilityTheory.cond
  exact (hf.restrict A).smul_measure (by simp [hA])

/-- Positive-count conditional mean on the literal real-time pre-jump past. -/
theorem condExp_qfbStraddleCorrection_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ}
    (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle s (k + 1)]
    Q[fun z => qfbStraddleCorrection V a start s (k + 1) z |
      MeasurableSpace.comap (realTimePast k) inferInstance] =ᵐ[Q] 0 := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle s (k + 1)]
  let X := realTimePast k
  let Y := realTimeNext s k
  let H := qfbRealTimeNextCorrection V a start (k := k)
  have hfun : (fun z => qfbStraddleCorrection V a start s (k + 1) z) =
      (fun z => H (X z, Y z)) := funext fun z =>
    (qfbRealTimeNextCorrection_apply V a start s z).symm
  have hage : Measurable (fun z => realTimeCurrentAge s (X z).1) :=
    (measurable_realTimeCurrentAge s k).comp
      ((measurable_realTimePast k).fst)
  have hq : StronglyMeasurable (fun z : QuenchedSpace => qfbForwardCompensator U V
      (tiledSkeletonState U a start z.2 (k + 1))) :=
    (stronglyMeasurable_qfbSkeletonDrift V a start (k + 1)).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 2)) le_rfl)
  have hraw : MemLp (fun z => qfbRawCompletedInnovation V a start z (k + 1)) 2 P :=
    memLp_qfbRawCompletedInnovation V hB a start (k + 1)
  have hrawQ : Integrable (fun z => qfbRawCompletedInnovation V a start z (k + 1)) Q :=
    integrable_cond_of_integrable (quenchedStraddle_ne_zero a.1 start hs (k + 1))
      (hraw.integrable one_le_two)
  have hageInt : Integrable (fun z => realTimeCurrentAge s (X z).1 *
      qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1))) Q := by
    apply Integrable.of_bound (hage.mul hq.measurable).aestronglyMeasurable
      (s * (4 * B))
    filter_upwards [ae_cond_mem (measurableSet_quenchedStraddle s (k + 1)),
      ProbabilityTheory.cond_absolutelyContinuous.ae_le
        (ae_goodRateTwoGaps_quenched a.1 start)] with z hz hgood
    have hsum : (∑ j : ↥(Finset.range (k + 1)), (X z).1 j) =
        SquareIce.PoissonRestart.arrival quenchedGap (k + 1) z := by
      rw [show (∑ j : ↥(Finset.range (k + 1)), (X z).1 j) =
        ∑ j ∈ Finset.range (k + 1), z.1 j by
          exact Finset.sum_attach (Finset.range (k + 1)) (fun j => z.1 j)]
      rfl
    have hAge0 : 0 ≤ realTimeCurrentAge s (X z).1 := by
      unfold realTimeCurrentAge
      rw [hsum]
      exact sub_nonneg.mpr hz.1
    have hAgeLe : realTimeCurrentAge s (X z).1 ≤ s := by
      exact sub_le_self s (Finset.sum_nonneg fun j _hj => (hgood.positive j).le)
    calc
      ‖realTimeCurrentAge s (X z).1 *
          qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1))‖ =
          realTimeCurrentAge s (X z).1 *
            ‖qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1))‖ := by
              rw [norm_mul, Real.norm_of_nonneg hAge0]
      _ ≤ s * (4 * B) := mul_le_mul hAgeLe
        (norm_qfbForwardCompensator_le V hB _) (norm_nonneg _) hs.le
  have hdecomp : (fun z => H (X z, Y z)) =ᵐ[Q]
      (fun z => qfbRawCompletedInnovation V a start z (k + 1) +
        realTimeCurrentAge s (X z).1 *
          qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1))) := by
    filter_upwards with z
    change qfbRealTimeNextCorrection V a start
      (realTimePast k z, realTimeNext s k z) = _
    rw [qfbRealTimeNextCorrection_apply]
    unfold qfbStraddleCorrection qfbRawCompletedInnovation
    have hagefull := realTimeCurrentAge_add_overshoot s k z
    change qfbSignedJump V (tiledSkeletonState U a start z.2 (k + 1)) (z.2 (k + 1)) -
        quenchedOvershoot s (k + 1) z *
          qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1)) = _
    rw [← hagefull]
    ring
  have hfi : Integrable (fun z => H (X z, Y z)) Q :=
    (hrawQ.add hageInt).congr hdecomp.symm
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast k) (measurable_realTimeNext s k).aemeasurable
    (stronglyMeasurable_qfbRealTimeNextCorrection V a start) hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel a.1 start k :=
    condDistrib_realTimeNext_succ a.1 start hs k
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) =
      realTimeNextKernel a.1 start k (X z) :=
    ae_of_ae_map (measurable_realTimePast k).aemeasurable hdist
  rw [hfun]
  change Q[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[Q] 0
  filter_upwards [hcond, hdist'] with z hz hkern
  rw [hz, hkern]
  exact integral_qfbRealTimeNextCorrection V a start (X z)

/-- Positive-count conditional second moment on the same pre-jump past. -/
theorem condExp_qfbStraddleCorrection_sq_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ}
    (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle s (k + 1)]
    Q[fun z => (qfbStraddleCorrection V a start s (k + 1) z) ^ 2 |
      MeasurableSpace.comap (realTimePast k) inferInstance] =ᵐ[Q]
      fun z => qfbNextBracketDensity V a start (completedJumpPrefix k z) := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle s (k + 1)]
  let X := realTimePast k
  let Y := realTimeNext s k
  let H : ((((↥(Finset.range (k + 1)) → ℝ) × ((j : Finset.Iic k) → Choice)) ×
      (ℝ × Choice))) → ℝ := fun q => (qfbRealTimeNextCorrection V a start q) ^ 2
  have hfun : (fun z => (qfbStraddleCorrection V a start s (k + 1) z) ^ 2) =
      (fun z => H (X z, Y z)) := by
    funext z
    unfold H
    rw [qfbRealTimeNextCorrection_apply]
  have hage : Measurable (fun z => realTimeCurrentAge s (X z).1) :=
    (measurable_realTimeCurrentAge s k).comp ((measurable_realTimePast k).fst)
  have hq : StronglyMeasurable (fun z : QuenchedSpace => qfbForwardCompensator U V
      (tiledSkeletonState U a start z.2 (k + 1))) :=
    (stronglyMeasurable_qfbSkeletonDrift V a start (k + 1)).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 2)) le_rfl)
  have hraw : MemLp (fun z => qfbRawCompletedInnovation V a start z (k + 1)) 2 P :=
    memLp_qfbRawCompletedInnovation V hB a start (k + 1)
  have hrawQ : MemLp (fun z => qfbRawCompletedInnovation V a start z (k + 1)) 2 Q :=
    memLp_qfbCond_of_memLp (quenchedStraddle_ne_zero a.1 start hs (k + 1)) hraw
  have hageMem : MemLp (fun z => realTimeCurrentAge s (X z).1 *
      qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1))) 2 Q := by
    apply MemLp.of_bound (hage.mul hq.measurable).aestronglyMeasurable (s * (4 * B))
    filter_upwards [ae_cond_mem (measurableSet_quenchedStraddle s (k + 1)),
      ProbabilityTheory.cond_absolutelyContinuous.ae_le
        (ae_goodRateTwoGaps_quenched a.1 start)] with z hz hgood
    have hsum : (∑ j : ↥(Finset.range (k + 1)), (X z).1 j) =
        SquareIce.PoissonRestart.arrival quenchedGap (k + 1) z := by
      rw [show (∑ j : ↥(Finset.range (k + 1)), (X z).1 j) =
        ∑ j ∈ Finset.range (k + 1), z.1 j by
          exact Finset.sum_attach (Finset.range (k + 1)) (fun j => z.1 j)]
      rfl
    have hAge0 : 0 ≤ realTimeCurrentAge s (X z).1 := by
      unfold realTimeCurrentAge
      rw [hsum]
      exact sub_nonneg.mpr hz.1
    have hAgeLe : realTimeCurrentAge s (X z).1 ≤ s := by
      exact sub_le_self s (Finset.sum_nonneg fun j _hj => (hgood.positive j).le)
    calc
      ‖realTimeCurrentAge s (X z).1 *
          qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1))‖ =
          realTimeCurrentAge s (X z).1 *
            ‖qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1))‖ := by
              rw [norm_mul, Real.norm_of_nonneg hAge0]
      _ ≤ s * (4 * B) := mul_le_mul hAgeLe
        (norm_qfbForwardCompensator_le V hB _) (norm_nonneg _) hs.le
  have hdecomp : (fun z => qfbStraddleCorrection V a start s (k + 1) z) =ᵐ[Q]
      (fun z => qfbRawCompletedInnovation V a start z (k + 1) +
        realTimeCurrentAge s (X z).1 *
          qfbForwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1))) := by
    filter_upwards with z
    unfold qfbStraddleCorrection qfbRawCompletedInnovation
    have hagefull := realTimeCurrentAge_add_overshoot s k z
    rw [← hagefull]
    ring
  have hRmem : MemLp (fun z => qfbStraddleCorrection V a start s (k + 1) z) 2 Q :=
    (hrawQ.add hageMem).ae_eq hdecomp.symm
  have hfi : Integrable (fun z => H (X z, Y z)) Q := by
    rw [← hfun]
    exact hRmem.integrable_sq
  have hHm : StronglyMeasurable H :=
    (stronglyMeasurable_qfbRealTimeNextCorrection V a start).measurable.pow_const 2 |>.stronglyMeasurable
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast k) (measurable_realTimeNext s k).aemeasurable hHm hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel a.1 start k :=
    condDistrib_realTimeNext_succ a.1 start hs k
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) =
      realTimeNextKernel a.1 start k (X z) :=
    ae_of_ae_map (measurable_realTimePast k).aemeasurable hdist
  have hpast : (fun z => qfbNextBracketDensity V a start (completedJumpPrefix k z)) =
      (fun z => qfbForwardBracketDensity U V (qfbPrefixState U a start (X z).2) / 2) := by
    funext z
    rfl
  rw [hfun, hpast]
  change Q[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[Q]
    fun z => qfbForwardBracketDensity U V (qfbPrefixState U a start (X z).2) / 2
  filter_upwards [hcond, hdist'] with z hz hkern
  rw [hz, hkern]
  exact integral_qfbRealTimeNextCorrection_sq V a start (X z)

/-- Initial residual-overshoot/choice description of the zero-stratum qfb
correction. -/
def qfbInitialRealTimeCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (y : ℝ × Choice) : ℝ :=
  qfbSignedJump V (jointTranslate U start a) y.2 - y.1 *
    qfbForwardCompensator U V (jointTranslate U start a)

/-- The initial functional correction is the literal zero-stratum correction. -/
theorem qfbInitialRealTimeCorrection_apply {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ)
    (z : QuenchedSpace) :
    qfbInitialRealTimeCorrection V a start (initialRealTimeNext s z) =
      qfbStraddleCorrection V a start s 0 z := by
  rfl

/-- Initial outgoing signed-current mean under the literal first-choice law. -/
theorem integral_qfbInitialSignedJump {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    (∫ c, qfbSignedJump V (jointTranslate U start a) c
      ∂(choicePMF a.1 start).toMeasure) =
      qfbForwardCompensator U V (jointTranslate U start a) / 2 := by
  rw [PMF.integral_eq_sum]
  simp only [choicePMF_apply]
  have hrate (c : Choice) : currentRate a.1 start c =
      currentRate (jointTranslate U start a).1 0 c := currentRate_translate a.1 start c
  simp_rw [hrate]
  apply Eq.trans (Finset.sum_congr rfl fun c _hc => by
    rw [ENNReal.toReal_ofReal
      (div_nonneg (currentRate_nonneg _ _ _) (by norm_num)), RCLike.real_smul_eq_coe_mul])
  exact qfbSignedJump_weightedMean V (jointTranslate U start a)

/-- Initial outgoing signed-current second moment under the literal
first-choice law. -/
theorem integral_qfbInitialSignedJump_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    (∫ c, (qfbSignedJump V (jointTranslate U start a) c) ^ 2
      ∂(choicePMF a.1 start).toMeasure) =
      qfbForwardBracketDensity U V (jointTranslate U start a) / 2 := by
  rw [PMF.integral_eq_sum]
  simp only [choicePMF_apply]
  have hrate (c : Choice) : currentRate a.1 start c =
      currentRate (jointTranslate U start a).1 0 c := currentRate_translate a.1 start c
  simp_rw [hrate]
  apply Eq.trans (Finset.sum_congr rfl fun c _hc => by
    rw [ENNReal.toReal_ofReal
      (div_nonneg (currentRate_nonneg _ _ _) (by norm_num)), RCLike.real_smul_eq_coe_mul])
  exact qfbSignedJump_weightedSecondMoment V (jointTranslate U start a)

/-- Zero mean of the initial residual-overshoot correction under its literal
independent exponential/first-choice law. -/
theorem integral_qfbInitialRealTimeCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    (∫ y, qfbInitialRealTimeCorrection V a start y
      ∂(expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure) = 0 := by
  let b := jointTranslate U start a
  let J : Choice → ℝ := qfbSignedJump V b
  let q : ℝ := qfbForwardCompensator U V b
  let ν : Measure Choice := (choicePMF a.1 start).toMeasure
  have hJ : Integrable (fun y : ℝ × Choice => J y.2)
      ((expMeasure (2 : ℝ)).prod ν) :=
    (Integrable.of_finite : Integrable J ν).comp_snd (expMeasure (2 : ℝ))
  have hH : Integrable (fun y : ℝ × Choice => y.1 * q)
      ((expMeasure (2 : ℝ)).prod ν) :=
    (SquareIce.Probability.integrable_id_expMeasure_two.mul_const q).comp_fst ν
  change (∫ y, (J y.2 - y.1 * q) ∂((expMeasure (2 : ℝ)).prod ν)) = 0
  rw [integral_sub hJ hH]
  have hJi : (∫ y : ℝ × Choice, J y.2 ∂((expMeasure (2 : ℝ)).prod ν)) = q / 2 := by
    rw [integral_fun_snd, probReal_univ, one_smul]
    exact integral_qfbInitialSignedJump V a start
  have hHi : (∫ y : ℝ × Choice, y.1 * q ∂((expMeasure (2 : ℝ)).prod ν)) = q / 2 := by
    rw [integral_prod_mul (fun r : ℝ => r) (fun _c : Choice => q),
      integral_id_expMeasure_two', integral_const, probReal_univ, one_smul]
    ring
  rw [hJi, hHi, sub_self]

/-- Exact initial correction second moment, again half the bracket density. -/
theorem integral_qfbInitialRealTimeCorrection_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    (∫ y, (qfbInitialRealTimeCorrection V a start y) ^ 2
      ∂(expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure) =
      qfbForwardBracketDensity U V (jointTranslate U start a) / 2 := by
  let b := jointTranslate U start a
  let J : Choice → ℝ := qfbSignedJump V b
  let q : ℝ := qfbForwardCompensator U V b
  let d : ℝ := qfbForwardBracketDensity U V b
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := (choicePMF a.1 start).toMeasure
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
  change (∫ y, (J y.2 - y.1 * q) ^ 2 ∂μ.prod ν) = d / 2
  simp_rw [hexpand]
  erw [integral_add (hJ.sub (hHJ.const_mul 2)) hH,
    integral_sub hJ (hHJ.const_mul 2), integral_const_mul]
  have hJi : (∫ y : ℝ × Choice, (J y.2) ^ 2 ∂μ.prod ν) = d / 2 := by
    calc
      _ = μ.real Set.univ • ∫ c, (J c) ^ 2 ∂ν := integral_fun_snd _
      _ = _ := by
        rw [probReal_univ, one_smul]
        exact integral_qfbInitialSignedJump_sq V a start
  have hHJi : (∫ y : ℝ × Choice, y.1 * (q * J y.2) ∂μ.prod ν) = q ^ 2 / 4 := by
    rw [integral_prod_mul (fun r : ℝ => r) (fun c : Choice => q * J c),
      integral_id_expMeasure_two']
    have hm : (∫ c, q * J c ∂ν) = q ^ 2 / 2 := by
      rw [integral_const_mul]
      change q * (∫ c, J c ∂ν) = q ^ 2 / 2
      rw [show (∫ c, J c ∂ν) = q / 2 from integral_qfbInitialSignedJump V a start]
      ring
    rw [hm]
    ring
  have hHi : (∫ y : ℝ × Choice, y.1 ^ 2 * q ^ 2 ∂μ.prod ν) = q ^ 2 / 2 := by
    rw [integral_prod_mul (fun r : ℝ => r ^ 2) (fun _c : Choice => q ^ 2),
      integral_sq_expMeasure_two, integral_const, probReal_univ, one_smul]
    ring
  rw [hJi, hHJi, hHi]
  ring

/-- Strong measurability of the initial correction in the residual/choice
experiment. -/
theorem stronglyMeasurable_qfbInitialRealTimeCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    StronglyMeasurable (qfbInitialRealTimeCorrection V a start) := by
  apply StronglyMeasurable.sub
  · exact ((measurable_of_countable (fun c : Choice =>
      qfbSignedJump V (jointTranslate U start a) c)).comp measurable_snd).stronglyMeasurable
  · exact measurable_fst.stronglyMeasurable.mul stronglyMeasurable_const

/-- Zero conditional mean on the initial no-arrival stratum. -/
theorem condExp_qfbStraddleCorrection_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) 0]
    Q[fun z => qfbStraddleCorrection V a start (s : ℝ) 0 z |
      realTimeStratumPast 0] =ᵐ[Q] 0 := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle (s : ℝ) 0]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero a.1 start (s.coe_pos.mpr hs) 0)
  let Y := initialRealTimeNext (s : ℝ)
  let H := qfbInitialRealTimeCorrection V a start
  have hfun : (fun z => qfbStraddleCorrection V a start (s : ℝ) 0 z) =
      (fun z => H (Y z)) := funext fun z =>
    (qfbInitialRealTimeCorrection_apply V a start (s : ℝ) z).symm
  have hlaw : HasLaw Y ((expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure) Q :=
    hasLaw_initialRealTimeNext_zero a.1 start (s.coe_pos.mpr hs)
  have htransport := hlaw.integral_comp (f := H)
    (stronglyMeasurable_qfbInitialRealTimeCorrection V a start).aestronglyMeasurable
  change Q[fun z => qfbStraddleCorrection V a start (s : ℝ) 0 z | ⊥] =ᵐ[Q] 0
  rw [condExp_bot]
  apply ae_of_all
  intro z
  change (∫ z, qfbStraddleCorrection V a start (s : ℝ) 0 z ∂Q) = 0
  rw [hfun]
  rw [show (∫ z, H (Y z) ∂Q) = ∫ y, H y
    ∂(expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure from htransport]
  exact integral_qfbInitialRealTimeCorrection V a start

/-- Exact second moment on the initial no-arrival stratum. -/
theorem condExp_qfbStraddleCorrection_sq_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) 0]
    Q[fun z => (qfbStraddleCorrection V a start (s : ℝ) 0 z) ^ 2 |
      realTimeStratumPast 0] =ᵐ[Q]
      fun z => qfbForwardBracketDensity U V (tiledSkeletonState U a start z.2 0) / 2 := by
  let P := independentQuenchedLaw a.1 start
  let Q := P[|quenchedStraddle (s : ℝ) 0]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero a.1 start (s.coe_pos.mpr hs) 0)
  let Y := initialRealTimeNext (s : ℝ)
  let H : ℝ × Choice → ℝ := fun y => (qfbInitialRealTimeCorrection V a start y) ^ 2
  have hfun : (fun z => (qfbStraddleCorrection V a start (s : ℝ) 0 z) ^ 2) =
      (fun z => H (Y z)) := by
    funext z
    unfold H
    rw [qfbInitialRealTimeCorrection_apply]
  have hHm : StronglyMeasurable H :=
    (stronglyMeasurable_qfbInitialRealTimeCorrection V a start).measurable.pow_const 2 |>.stronglyMeasurable
  have hlaw : HasLaw Y ((expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure) Q :=
    hasLaw_initialRealTimeNext_zero a.1 start (s.coe_pos.mpr hs)
  have htransport := hlaw.integral_comp (f := H) hHm.aestronglyMeasurable
  have hconst : (fun _z : QuenchedSpace =>
      qfbForwardBracketDensity U V (jointTranslate U start a) / 2) =
      (fun z => qfbForwardBracketDensity U V (tiledSkeletonState U a start z.2 0) / 2) := by
    funext z
    rfl
  rw [← hconst]
  change Q[fun z => (qfbStraddleCorrection V a start (s : ℝ) 0 z) ^ 2 | ⊥] =ᵐ[Q]
    fun _ => qfbForwardBracketDensity U V (jointTranslate U start a) / 2
  rw [condExp_bot]
  apply ae_of_all
  intro z
  change (∫ z, (qfbStraddleCorrection V a start (s : ℝ) 0 z) ^ 2 ∂Q) = _
  rw [hfun]
  rw [show (∫ z, H (Y z) ∂Q) = ∫ y, H y
    ∂(expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure from htransport]
  exact integral_qfbInitialRealTimeCorrection_sq V a start

/-- Unified fixed-stratum zero conditional mean for the qfb correction. -/
theorem condExp_qfbStraddleCorrection_stratum {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
    Q[fun z => qfbStraddleCorrection V a start (s : ℝ) k z |
      realTimeStratumPast k] =ᵐ[Q] 0 := by
  cases k with
  | zero => exact condExp_qfbStraddleCorrection_zero V a start hs
  | succ k => exact condExp_qfbStraddleCorrection_succ V hB a start (s.coe_pos.mpr hs) k

/-- Unified exact fixed-stratum conditional second moment. -/
theorem condExp_qfbStraddleCorrection_sq_stratum {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
    Q[fun z => (qfbStraddleCorrection V a start (s : ℝ) k z) ^ 2 |
      realTimeStratumPast k] =ᵐ[Q]
      fun z => qfbForwardBracketDensity U V (tiledSkeletonState U a start z.2 k) / 2 := by
  cases k with
  | zero => exact condExp_qfbStraddleCorrection_sq_zero V a start hs
  | succ k =>
      have hmain := condExp_qfbStraddleCorrection_sq_succ V hB a start (s.coe_pos.mpr hs) k
      have hnext : (fun z : QuenchedSpace => qfbNextBracketDensity V a start
          (completedJumpPrefix k z)) = (fun z => qfbForwardBracketDensity U V
            (tiledSkeletonState U a start z.2 (k + 1)) / 2) := by
        funext z
        have hw : walkState start (prefixChoices (frestrictLe k z.2)) (k + 1) =
            walkState start z.2 (k + 1) := by
          apply walkState_congr_of_choice_prefix
          intro j hj
          simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
        unfold qfbNextBracketDensity qfbPrefixState tiledSkeletonState completedJumpPrefix
        change qfbForwardBracketDensity U V (jointTranslate U
          (walkState start (prefixChoices (frestrictLe k z.2)) (k + 1)) a) / 2 = _
        rw [hw]
      rw [← hnext]
      exact hmain

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
