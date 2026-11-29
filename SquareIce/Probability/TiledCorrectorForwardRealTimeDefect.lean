/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardCompletedBracket

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Integrated qfb first-arrival second-moment defect

The fixed-stratum cancellation is summed over the actual real-time clock
strata.  The realized correction has finite global second moment from the
uniform forward bracket bound, the remaining overshoot bracket is globally
integrable, and their combined stopped self/cross defect has integral zero.
No fixed count is inserted.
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

/-- Evaluation at a measurable natural index preserves strong measurability. -/
theorem stronglyMeasurable_qfb_subordinate_nat
    {Ω : Type*} [MeasurableSpace Ω]
    (k : Ω → ℕ) (hk : Measurable k) (u : ℕ → Ω → ℝ)
    (hu : ∀ n, StronglyMeasurable (u n)) :
    StronglyMeasurable (fun z => u (k z) z) := by
  apply Measurable.stronglyMeasurable
  intro A hA
  have heq : (fun z => u (k z) z) ⁻¹' A =
      ⋃ n, (k ⁻¹' {n}) ∩ (u n ⁻¹' A) := by
    ext z
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (hk (measurableSet_singleton n)).inter ((hu n).measurable hA)

/-- The straddling correction evaluated at the actual totalized real-time
count, not at a deterministic replacement count. -/
def qfbRealizedStraddleCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  qfbStraddleCorrection V a start (s : ℝ) (realTimeStratifiedCount s z) z

/-- The remaining overshoot bracket evaluated at the actual totalized count. -/
def qfbRealizedOvershootBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  quenchedOvershoot (s : ℝ) (realTimeStratifiedCount s z) z *
    qfbSkeletonBracketDensity V a start z.2 (realTimeStratifiedCount s z)

/-- The full local second-moment defect evaluated at the actual count. -/
def qfbRealizedSecondMomentDefect {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  qfbStraddleSecondMomentDefect V a start (s : ℝ) (realTimeStratifiedCount s z) z

/-- Strong measurability of every fixed-index qfb correction. -/
theorem stronglyMeasurable_qfbStraddleCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ) (k : ℕ) :
    StronglyMeasurable (qfbStraddleCorrection V a start s k) := by
  have hJ : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonJump V a start z.2 k) :=
    (stronglyMeasurable_qfbSkeletonJump V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hq : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonDrift V a start z.2 k) :=
    (stronglyMeasurable_qfbSkeletonDrift V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  exact hJ.sub ((measurable_quenchedOvershoot s k).stronglyMeasurable.mul hq)

/-- Strong measurability of the realized qfb correction and overshoot bracket. -/
theorem stronglyMeasurable_qfbRealizedStraddleCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    StronglyMeasurable (qfbRealizedStraddleCorrection V a start s) := by
  exact stronglyMeasurable_qfb_subordinate_nat (realTimeStratifiedCount s)
    (measurable_realTimeStratifiedCount s) _
    (stronglyMeasurable_qfbStraddleCorrection V a start (s : ℝ))

 theorem stronglyMeasurable_qfbRealizedOvershootBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    StronglyMeasurable (qfbRealizedOvershootBracket V a start s) := by
  unfold qfbRealizedOvershootBracket
  apply stronglyMeasurable_qfb_subordinate_nat (realTimeStratifiedCount s)
    (measurable_realTimeStratifiedCount s)
    (fun k z => quenchedOvershoot (s : ℝ) k z * qfbSkeletonBracketDensity V a start z.2 k)
  intro k
  exact (measurable_quenchedOvershoot (s : ℝ) k).stronglyMeasurable.mul
    (stronglyMeasurable_qfbSkeletonBracketDensity_path V a start k)

/-- On a good fixed straddle, totalization selects exactly that stratum. -/
theorem qfbRealizedStraddleCorrection_eq_of_mem {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} {k : ℕ}
    {z : QuenchedSpace} (hg : GoodRateTwoGaps z.1)
    (hk : z ∈ quenchedStraddle (s : ℝ) k) :
    qfbRealizedStraddleCorrection V a start s z =
      qfbStraddleCorrection V a start (s : ℝ) k z := by
  have hc : realTimeStratifiedCount s z = k :=
    realTimeStratifiedCount_eq_of_mem_goodStratum ⟨hk, hg⟩
  unfold qfbRealizedStraddleCorrection
  rw [hc]

 theorem qfbRealizedOvershootBracket_eq_of_mem {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} {k : ℕ}
    {z : QuenchedSpace} (hg : GoodRateTwoGaps z.1)
    (hk : z ∈ quenchedStraddle (s : ℝ) k) :
    qfbRealizedOvershootBracket V a start s z =
      quenchedOvershoot (s : ℝ) k z * qfbSkeletonBracketDensity V a start z.2 k := by
  have hc : realTimeStratifiedCount s z = k :=
    realTimeStratifiedCount_eq_of_mem_goodStratum ⟨hk, hg⟩
  unfold qfbRealizedOvershootBracket
  rw [hc]

/-- Realized-index subordination is integrable once all stratum restrictions
and their norms are controlled. -/
theorem integrable_qfb_subordinate_of_strata
    {U : Rect} (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0)
    (u : ℕ → QuenchedSpace → ℝ)
    (hOn : ∀ k, IntegrableOn (fun z => u (realTimeStratifiedCount s z) z)
      (quenchedStraddle (s : ℝ) k) (independentQuenchedLaw a.1 start))
    (hsummable : Summable (fun k => ∫ z in quenchedStraddle (s : ℝ) k,
      ‖u (realTimeStratifiedCount s z) z‖ ∂independentQuenchedLaw a.1 start)) :
    Integrable (fun z => u (realTimeStratifiedCount s z) z)
      (independentQuenchedLaw a.1 start) := by
  have h := integrableOn_iUnion_of_summable_integral_norm hOn hsummable
  change Integrable (fun z => u (realTimeStratifiedCount s z) z)
    ((independentQuenchedLaw a.1 start).restrict (⋃ k, quenchedStraddle (s : ℝ) k)) at h
  rw [Measure.restrict_eq_self_of_ae_mem (quenchedStraddle_aePartition a.1 start s).2] at h
  exact h

/-- Uniform conditional second-moment envelope of a fixed qfb correction. -/
theorem integral_qfbStraddleCorrection_sq_cond_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    (∫ z, (qfbStraddleCorrection V a start (s : ℝ) k z) ^ 2
      ∂((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k])) ≤
        2 * B ^ 2 := by
  let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero a.1 start (s.coe_pos.mpr hs) k)
  let R : QuenchedSpace → ℝ := qfbStraddleCorrection V a start (s : ℝ) k
  let D : QuenchedSpace → ℝ := fun z => qfbSkeletonBracketDensity V a start z.2 k
  have hR2 := condExp_qfbStraddleCorrection_sq_stratum V hB a start hs k
  have hDint : Integrable (fun z => D z / 2) Q := by
    apply Integrable.of_bound
      ((stronglyMeasurable_qfbSkeletonBracketDensity_path V a start k).measurable.div_const 2 |>.aestronglyMeasurable)
      (2 * B ^ 2)
    filter_upwards with z
    change ‖qfbForwardBracketDensity U V (tiledSkeletonState U a start z.2 k) / 2‖ ≤ 2 * B ^ 2
    rw [Real.norm_of_nonneg (div_nonneg (qfbForwardBracketDensity_nonneg U V _) (by norm_num))]
    have h := qfbForwardBracketDensity_le_four_sq V hB (tiledSkeletonState U a start z.2 k)
    linarith
  calc
    (∫ z, (R z) ^ 2 ∂Q) = ∫ z, Q[fun z => (R z) ^ 2 | realTimeStratumPast k] z ∂Q := by
      symm
      exact integral_condExp (realTimeStratumPast_le k)
    _ = ∫ z, D z / 2 ∂Q := integral_congr_ae hR2
    _ ≤ ∫ _z : QuenchedSpace, 2 * B ^ 2 ∂Q := by
      apply integral_mono hDint (integrable_const _)
      intro z
      have h := qfbForwardBracketDensity_le_four_sq V hB (tiledSkeletonState U a start z.2 k)
      dsimp only [D, qfbSkeletonBracketDensity]
      linarith
    _ = 2 * B ^ 2 := by simp

/-- Conditional mean of the nonnegative remaining bracket on a fixed stratum. -/
theorem integral_qfbOvershootBracket_cond_eq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    (∫ z, quenchedOvershoot (s : ℝ) k z * qfbSkeletonBracketDensity V a start z.2 k
      ∂((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k])) =
      ∫ z, qfbSkeletonBracketDensity V a start z.2 k / 2
        ∂((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]) := by
  let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
  have hcond := condExp_qfbOvershootBracket_stratum V hB a start hs k
  calc
    _ = ∫ z, Q[fun z => quenchedOvershoot (s : ℝ) k z *
        qfbSkeletonBracketDensity V a start z.2 k | realTimeStratumPast k] z ∂Q := by
      symm
      exact integral_condExp (realTimeStratumPast_le k)
    _ = _ := integral_congr_ae hcond

/-- The realized correction is square integrable on every stratum. -/
theorem integrableOn_qfbRealizedCorrection_sq_straddle {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    IntegrableOn (fun z => (qfbRealizedStraddleCorrection V a start s z) ^ 2)
      (quenchedStraddle (s : ℝ) k) (independentQuenchedLaw a.1 start) := by
  let P := independentQuenchedLaw a.1 start
  let E := quenchedStraddle (s : ℝ) k
  have hbase : Integrable (fun z => (qfbStraddleCorrection V a start (s : ℝ) k z) ^ 2)
      (P.restrict E) := by
    by_cases hzero : P E = 0
    · rw [Measure.restrict_eq_zero.mpr hzero]
      exact integrable_zero_measure
    · exact integrable_restrict_of_integrable_cond hzero
        (memLp_qfbStraddleCorrection_cond V hB a start hs k).integrable_sq
  apply hbase.congr
  filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_quenched a.1 start),
    ae_restrict_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
  rw [qfbRealizedStraddleCorrection_eq_of_mem V a start hg hz]

/-- Weighted stratum bound for the realized correction square. -/
theorem setIntegral_qfbRealizedCorrection_sq_straddle_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    (∫ z in quenchedStraddle (s : ℝ) k,
      (qfbRealizedStraddleCorrection V a start s z) ^ 2
        ∂independentQuenchedLaw a.1 start) ≤
      (independentQuenchedLaw a.1 start).real (quenchedStraddle (s : ℝ) k) * (2 * B ^ 2) := by
  let P := independentQuenchedLaw a.1 start
  have hEq : (∫ z in quenchedStraddle (s : ℝ) k,
      (qfbRealizedStraddleCorrection V a start s z) ^ 2 ∂P) =
      P.real (quenchedStraddle (s : ℝ) k) *
        ∫ z, (qfbStraddleCorrection V a start (s : ℝ) k z) ^ 2
          ∂(P[|quenchedStraddle (s : ℝ) k]) := by
    rw [setIntegral_eq_measureReal_mul_cond, smul_eq_mul]
    apply congrArg (P.real (quenchedStraddle (s : ℝ) k) * ·)
    apply integral_congr_ae
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (ae_goodRateTwoGaps_quenched a.1 start), ae_cond_mem
      (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
    rw [qfbRealizedStraddleCorrection_eq_of_mem V a start hg hz]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left (integral_qfbStraddleCorrection_sq_cond_le V hB a start hs k)
    measureReal_nonneg

/-- Global square integrability of the actual count-varying correction. -/
theorem integrable_qfbRealizedStraddleCorrection_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    Integrable (fun z => (qfbRealizedStraddleCorrection V a start s z) ^ 2)
      (independentQuenchedLaw a.1 start) := by
  apply integrable_qfb_subordinate_of_strata a start s
    (fun k z => (qfbStraddleCorrection V a start (s : ℝ) k z) ^ 2)
  · intro k
    exact integrableOn_qfbRealizedCorrection_sq_straddle V hB a start hs k
  · have hmajor : Summable (fun k =>
        (independentQuenchedLaw a.1 start).real (quenchedStraddle (s : ℝ) k) *
          (2 * B ^ 2)) := by
      have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right (2 * B ^ 2)
      apply h.congr
      intro k
      rw [measureReal_quenchedStraddle]
    refine Summable.of_nonneg_of_le
      (f := fun k => (independentQuenchedLaw a.1 start).real
        (quenchedStraddle (s : ℝ) k) * (2 * B ^ 2))
      (g := fun k => ∫ z in quenchedStraddle (s : ℝ) k,
        ‖qfbStraddleCorrection V a start (s : ℝ) (realTimeStratifiedCount s z) z ^ 2‖
          ∂independentQuenchedLaw a.1 start)
      (fun k => integral_nonneg fun z => norm_nonneg _) (fun k => ?_) hmajor
    calc
      _ = ∫ z in quenchedStraddle (s : ℝ) k,
          (qfbRealizedStraddleCorrection V a start s z) ^ 2
            ∂independentQuenchedLaw a.1 start := by
        apply integral_congr_ae
        filter_upwards with z
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rfl
      _ ≤ _ := setIntegral_qfbRealizedCorrection_sq_straddle_le V hB a start hs k

/-- The actual count-varying correction is globally `L²`. -/
theorem memLp_qfbRealizedStraddleCorrection {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    MemLp (qfbRealizedStraddleCorrection V a start s) 2
      (independentQuenchedLaw a.1 start) := by
  apply (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_qfbRealizedStraddleCorrection V a start s).aestronglyMeasurable).2
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_qfbRealizedStraddleCorrection_sq V hB a start hs

/-- The realized overshoot bracket is integrable on every stratum. -/
theorem integrableOn_qfbRealizedOvershootBracket_straddle {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    IntegrableOn (qfbRealizedOvershootBracket V a start s)
      (quenchedStraddle (s : ℝ) k) (independentQuenchedLaw a.1 start) := by
  let P := independentQuenchedLaw a.1 start
  let E := quenchedStraddle (s : ℝ) k
  have hbase : Integrable (fun z => quenchedOvershoot (s : ℝ) k z *
      qfbSkeletonBracketDensity V a start z.2 k) (P.restrict E) := by
    by_cases hzero : P E = 0
    · rw [Measure.restrict_eq_zero.mpr hzero]
      exact integrable_zero_measure
    · exact integrable_restrict_of_integrable_cond hzero
        (show Integrable (fun z => quenchedOvershoot (s : ℝ) k z *
          qfbSkeletonBracketDensity V a start z.2 k) (P[|E]) from
          (memLp_qfbOvershootBracket_cond V hB a start hs k).integrable one_le_two)
  apply hbase.congr
  filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_quenched a.1 start),
    ae_restrict_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
  exact (qfbRealizedOvershootBracket_eq_of_mem V a start hg hz).symm

/-- Weighted stratum bound for the remaining overshoot bracket. -/
theorem setIntegral_norm_qfbRealizedOvershootBracket_straddle_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    (∫ z in quenchedStraddle (s : ℝ) k,
      ‖qfbRealizedOvershootBracket V a start s z‖ ∂independentQuenchedLaw a.1 start) ≤
      (independentQuenchedLaw a.1 start).real (quenchedStraddle (s : ℝ) k) * (2 * B ^ 2) := by
  let P := independentQuenchedLaw a.1 start
  let _ : IsProbabilityMeasure (P[|quenchedStraddle (s : ℝ) k]) :=
    ProbabilityTheory.cond_isProbabilityMeasure
      (quenchedStraddle_ne_zero a.1 start (s.coe_pos.mpr hs) k)
  let D : QuenchedSpace → ℝ := fun z => qfbSkeletonBracketDensity V a start z.2 k
  have hEq : (∫ z in quenchedStraddle (s : ℝ) k,
      ‖qfbRealizedOvershootBracket V a start s z‖ ∂P) =
      P.real (quenchedStraddle (s : ℝ) k) * ∫ z, D z / 2
        ∂(P[|quenchedStraddle (s : ℝ) k]) := by
    calc
      _ = ∫ z in quenchedStraddle (s : ℝ) k, qfbRealizedOvershootBracket V a start s z ∂P := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_quenched a.1 start),
          ae_restrict_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
        rw [qfbRealizedOvershootBracket_eq_of_mem V a start hg hz]
        change ‖quenchedOvershoot (s : ℝ) k z *
          qfbForwardBracketDensity U V (tiledSkeletonState U a start z.2 k)‖ = _
        have hO : 0 ≤ quenchedOvershoot (s : ℝ) k z := by
          unfold quenchedOvershoot SquareIce.PoissonRestart.overshoot
          exact sub_nonneg.mpr hz.2.le
        rw [Real.norm_of_nonneg (mul_nonneg hO
          (qfbForwardBracketDensity_nonneg U V
            (tiledSkeletonState U a start z.2 k)))]
        rfl
      _ = _ := by
        rw [setIntegral_eq_measureReal_mul_cond, smul_eq_mul]
        apply congrArg (P.real (quenchedStraddle (s : ℝ) k) * ·)
        calc
          (∫ z, qfbRealizedOvershootBracket V a start s z ∂(P[|quenchedStraddle (s : ℝ) k])) =
              ∫ z, quenchedOvershoot (s : ℝ) k z * D z ∂(P[|quenchedStraddle (s : ℝ) k]) := by
            apply integral_congr_ae
            filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le
              (ae_goodRateTwoGaps_quenched a.1 start), ae_cond_mem
              (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
            exact qfbRealizedOvershootBracket_eq_of_mem V a start hg hz
          _ = _ := integral_qfbOvershootBracket_cond_eq V hB a start hs k
  rw [hEq]
  have hDint : Integrable (fun z => D z / 2) (P[|quenchedStraddle (s : ℝ) k]) := by
    apply Integrable.of_bound
      ((stronglyMeasurable_qfbSkeletonBracketDensity_path V a start k).measurable.div_const 2 |>.aestronglyMeasurable)
      (2 * B ^ 2)
    filter_upwards with z
    change ‖qfbForwardBracketDensity U V (tiledSkeletonState U a start z.2 k) / 2‖ ≤ 2 * B ^ 2
    rw [Real.norm_of_nonneg (div_nonneg (qfbForwardBracketDensity_nonneg U V _) (by norm_num))]
    have h := qfbForwardBracketDensity_le_four_sq V hB (tiledSkeletonState U a start z.2 k)
    linarith
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  calc
    (∫ z, D z / 2 ∂(P[|quenchedStraddle (s : ℝ) k])) ≤
        ∫ _z : QuenchedSpace, 2 * B ^ 2 ∂(P[|quenchedStraddle (s : ℝ) k]) := by
      apply integral_mono hDint (integrable_const _)
      intro z
      have h := qfbForwardBracketDensity_le_four_sq V hB (tiledSkeletonState U a start z.2 k)
      dsimp only [D, qfbSkeletonBracketDensity]
      linarith
    _ = 2 * B ^ 2 := by simp

/-- Global integrability of the actual remaining overshoot bracket. -/
theorem integrable_qfbRealizedOvershootBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    Integrable (qfbRealizedOvershootBracket V a start s)
      (independentQuenchedLaw a.1 start) := by
  apply integrable_qfb_subordinate_of_strata a start s
    (fun k z => quenchedOvershoot (s : ℝ) k z * qfbSkeletonBracketDensity V a start z.2 k)
  · intro k
    exact integrableOn_qfbRealizedOvershootBracket_straddle V hB a start hs k
  · have hmajor : Summable (fun k =>
        (independentQuenchedLaw a.1 start).real (quenchedStraddle (s : ℝ) k) *
          (2 * B ^ 2)) := by
      have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right (2 * B ^ 2)
      apply h.congr
      intro k
      rw [measureReal_quenchedStraddle]
    exact Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun z => norm_nonneg _)
      (fun k => setIntegral_norm_qfbRealizedOvershootBracket_straddle_le V hB a start hs k) hmajor

/-- The actual count-varying second-moment defect is globally integrable. -/
theorem integrable_qfbRealizedSecondMomentDefect {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    Integrable (qfbRealizedSecondMomentDefect V a start s)
      (independentQuenchedLaw a.1 start) := by
  let P := independentQuenchedLaw a.1 start
  let U := qfbRealizedOvershootBracket V a start s
  let R := qfbRealizedStraddleCorrection V a start s
  let M := stoppedValue (qfbRawCompletedProcess V a start) (firstArrivalAfter (s : ℝ))
  have hU : Integrable U P := integrable_qfbRealizedOvershootBracket V hB a start hs
  have hR : MemLp R 2 P := memLp_qfbRealizedStraddleCorrection V hB a start hs
  have hM : MemLp M 2 P := memLp_qfbRawCompletedProcess_firstArrivalAfter_two V hB a start s
  have hMR : Integrable (fun z => 2 * M z * R z) P := by
    apply ((hM.integrable_mul hR).const_mul 2).congr
    filter_upwards with z
    simp only [Pi.mul_apply]
    ring
  apply (hU.add (hR.integrable_sq.sub hMR)).congr
  filter_upwards with z
  rfl

/-- Every fixed-stratum defect has zero conditional, hence unconditional,
mean under its original conditioned law. -/
theorem integral_qfbStraddleSecondMomentDefect_cond {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    (∫ z, qfbStraddleSecondMomentDefect V a start (s : ℝ) k z
      ∂((independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k])) = 0 := by
  let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (s : ℝ) k]
  have hcond := condExp_qfbStraddleSecondMomentDefect V hB a start hs k
  calc
    (∫ z, qfbStraddleSecondMomentDefect V a start (s : ℝ) k z ∂Q) =
        ∫ z, Q[qfbStraddleSecondMomentDefect V a start (s : ℝ) k |
          realTimeStratumPast k] z ∂Q := by
      symm
      exact integral_condExp (realTimeStratumPast_le k)
    _ = ∫ _z : QuenchedSpace, (0 : ℝ) ∂Q := integral_congr_ae hcond
    _ = 0 := by simp

/-- The realized defect has zero set integral on each fixed stratum. -/
theorem setIntegral_qfbRealizedSecondMomentDefect_straddle {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s)
    (k : ℕ) :
    (∫ z in quenchedStraddle (s : ℝ) k, qfbRealizedSecondMomentDefect V a start s z
      ∂independentQuenchedLaw a.1 start) = 0 := by
  let P := independentQuenchedLaw a.1 start
  rw [setIntegral_eq_measureReal_mul_cond, smul_eq_mul]
  have hzero : (∫ z, qfbRealizedSecondMomentDefect V a start s z
      ∂(P[|quenchedStraddle (s : ℝ) k])) = 0 := by
    calc
      _ = ∫ z, qfbStraddleSecondMomentDefect V a start (s : ℝ) k z
          ∂(P[|quenchedStraddle (s : ℝ) k]) := by
        apply integral_congr_ae
        filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le
          (ae_goodRateTwoGaps_quenched a.1 start), ae_cond_mem
          (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
        unfold qfbRealizedSecondMomentDefect
        rw [realTimeStratifiedCount_eq_of_mem_goodStratum ⟨hz, hg⟩]
      _ = 0 := integral_qfbStraddleSecondMomentDefect_cond V hB a start hs k
  rw [hzero, mul_zero]

/-- **Integrated first-arrival qfb self/cross/overshoot defect is exactly zero.** -/
theorem integral_qfbRealizedSecondMomentDefect {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, qfbRealizedSecondMomentDefect V a start s z
      ∂independentQuenchedLaw a.1 start) = 0 := by
  let P := independentQuenchedLaw a.1 start
  let E : ℕ → Set QuenchedSpace := fun k => quenchedStraddle (s : ℝ) k
  have hdisj := (quenchedStraddle_aePartition a.1 start s).1
  have hcover := (quenchedStraddle_aePartition a.1 start s).2
  have hint := integrable_qfbRealizedSecondMomentDefect V hB a start hs
  have hintOn : IntegrableOn (qfbRealizedSecondMomentDefect V a start s)
      (⋃ k, E k) (independentQuenchedLaw a.1 start) := hint.integrableOn
  calc
    (∫ z, qfbRealizedSecondMomentDefect V a start s z ∂P) =
        ∫ z in ⋃ k, E k, qfbRealizedSecondMomentDefect V a start s z ∂P := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ∑' k, ∫ z in E k, qfbRealizedSecondMomentDefect V a start s z ∂P := by
      exact integral_iUnion_ae (fun k => (measurableSet_quenchedStraddle (s : ℝ) k).nullMeasurableSet)
        hdisj hintOn
    _ = ∑' _k : ℕ, (0 : ℝ) := by
      apply tsum_congr
      intro k
      exact setIntegral_qfbRealizedSecondMomentDefect_straddle V hB a start hs k
    _ = 0 := tsum_zero

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
