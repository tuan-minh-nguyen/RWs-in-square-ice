import SquareIce.Analysis.O2DiscreteEighthMoment
import SquareIce.Analysis.O2DyadicPathMaximum
import SquareIce.Probability.TiledCorrectorForwardJumpCompensation
import SquareIce.Probability.RealizedClockRandomCountOccupation
import SquareIce.Probability.AEIncrementClockBridge
import SquareIce.Probability.TiledCorrectorForwardResidualAnnealed
import SquareIce.Probability.TiledCorrectorBackwardResidualGateA
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Eighth powers of the actual completed-arrival current

We use the existing quenched martingale on the original clock/choice law.
The pointwise moment majorant is local in the pre-jump state. A uniform
bound on the current is used for integrability, not in that majorant.
Annealed occupation, stopping and adjoint transfer remain to be assembled.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid
open SquareIce.Analysis.O2DiscreteEighthMoment
open SquareIce.Analysis.O2DyadicPathMaximum

noncomputable section

/-- Sum of the four absolute incident current values. -/
def currentBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ i : Axis, (‖V i a‖ + ‖qfbCurrentTranslate V (-step i) i a‖)

theorem currentBudget_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) : 0 ≤ currentBudget V a :=
  Finset.sum_nonneg (fun _i _ => add_nonneg (norm_nonneg (V _i a))
    (norm_nonneg (qfbCurrentTranslate V (-step _i) _i a)))

theorem norm_signedJump_le_currentBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (c : Choice) :
    ‖qfbSignedJump V a c‖ ≤ currentBudget V a := by
  rcases c with ⟨i,b⟩
  have h : ‖V i a‖ + ‖qfbCurrentTranslate V (-step i) i a‖ ≤
      currentBudget V a := by
    unfold currentBudget
    exact Finset.single_le_sum
      (fun j _ => add_nonneg (norm_nonneg (V j a))
        (norm_nonneg (qfbCurrentTranslate V (-step j) j a))) (Finset.mem_univ i)
  cases b
  · simp only [qfbSignedJump,norm_neg]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  · simp only [qfbSignedJump]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h

theorem norm_forwardCompensator_le_currentBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    ‖qfbForwardCompensator U V a‖ ≤ currentBudget V a := by
  unfold qfbForwardCompensator currentBudget
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hf : ‖currentForwardRate a.1 0 i‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (currentForwardRate_nonneg a.1 0 i)]
    exact currentRate_le_one a.1 0 (i,true)
  have hb : ‖currentBackwardRate a.1 0 i‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (currentBackwardRate_nonneg a.1 0 i)]
    exact currentRate_le_one a.1 0 (i,false)
  calc
    _ ≤ ‖currentForwardRate a.1 0 i*V i a‖ +
        ‖currentBackwardRate a.1 0 i*qfbCurrentTranslate V (-step i) i a‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul,norm_mul]
      have hf' : ‖currentForwardRate a.1 0 i‖ * ‖V i a‖ ≤ ‖V i a‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg (V i a))
      have hb' : ‖currentBackwardRate a.1 0 i‖ *
          ‖qfbCurrentTranslate V (-step i) i a‖ ≤
          ‖qfbCurrentTranslate V (-step i) i a‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hb
          (norm_nonneg (qfbCurrentTranslate V (-step i) i a))
      exact add_le_add hf' hb'

/-- The eighth moment of a completed innovation is dominated by a product
of an eighth power of the local current and a function of the new holding time.
There is no independence assumption in this pointwise inequality. -/
theorem rawInnovation_eight_le_localBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (k : ℕ) :
    qfbRawCompletedInnovation V a start z k ^8 ≤
      (6+390625*(z.1 k)^8)*
        currentBudget V (tiledSkeletonState U a start z.2 k)^8 := by
  let b := tiledSkeletonState U a start z.2 k
  let B := currentBudget V b
  have hB : 0 ≤ B := currentBudget_nonneg V b
  have h : ‖qfbRawCompletedInnovation V a start z k‖ ≤ B + |z.1 k| *B := by
    unfold qfbRawCompletedInnovation
    calc
      _ ≤ ‖qfbSignedJump V b (z.2 k)‖ +
          ‖z.1 k*qfbForwardCompensator U V b‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul,Real.norm_eq_abs (z.1 k)]
        exact add_le_add (norm_signedJump_le_currentBudget V b _)
          (mul_le_mul_of_nonneg_left (norm_forwardCompensator_le_currentBudget V b)
            (abs_nonneg _))
  calc
    _ = ‖qfbRawCompletedInnovation V a start z k‖^8 := by
      rw [Real.norm_eq_abs,abs_pow_eight]
    _ ≤ (B+|z.1 k| *B)^8 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ 6*B^8+390625*(|z.1 k| *B)^8 :=
      add_pow_eight_le _ _ hB (mul_nonneg (abs_nonneg _) hB)
    _ = _ := by rw [mul_pow,abs_pow_eight]; ring

/-- The actual rate-two gap belongs to L8 on the original product law. -/
theorem memLp_gap_eight (ω : Environment) (start : Lattice) (k : ℕ) :
    MemLp (fun z : QuenchedSpace => z.1 k) 8
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hid : MemLp id 8 (expMeasure (2 : ℝ)) := by
    apply (integrable_norm_rpow_iff (p := (8 : ℝ≥0∞))
      (by fun_prop : AEStronglyMeasurable (id : ℝ → ℝ) (expMeasure (2:ℝ)))
      (by norm_num) (by simp)).1
    have h := SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num : (0:ℝ)<2) 8
    have hp : (8:ℝ≥0∞).toReal = ((8:ℕ):ℝ) := by norm_num
    rw [hp]
    simpa only [id_eq,Real.norm_eq_abs,Real.rpow_natCast,abs_pow_eight] using h
  have hk := hid.comp_measurePreserving
    ((hasLaw_dynkinRateTwoGapLaw_apply k).measurePreserving (measurable_pi_apply k))
  change MemLp (fun z : QuenchedSpace => z.1 k) 8
    (dynkinRateTwoGapLaw.prod (skeletonLaw ω start))
  exact hk.comp_fst (skeletonLaw ω start)

/-- L8 membership of a bounded-current innovation, using the same gap
and choice laws as the audited L2 construction. -/
theorem memLp_rawInnovation_eight {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) :
    MemLp (fun z => qfbRawCompletedInnovation V a start z k) 8
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hJm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonJump V a start z.2 k) := by
    exact (stronglyMeasurable_qfbSkeletonJump V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hqm : StronglyMeasurable (fun z : QuenchedSpace =>
      qfbSkeletonDrift V a start z.2 k) := by
    exact (stronglyMeasurable_qfbSkeletonDrift V a start k).comp_measurable
      (measurable_snd.mono (completedJumpFiltration.le (k + 1)) le_rfl)
  have hJ : MemLp (fun z : QuenchedSpace => qfbSkeletonJump V a start z.2 k) 8 P :=
    MemLp.of_bound hJm.aestronglyMeasurable B
      (ae_of_all _ (fun z => norm_qfbSkeletonJump_le V hB a start z.2 k))
  have hprod : MemLp (fun z : QuenchedSpace =>
      z.1 k * qfbSkeletonDrift V a start z.2 k) 8 P := by
    apply (memLp_gap_eight a.1 start k).of_le_mul (c := 4*B)
      (Measurable.mul (measurable_pi_apply k |>.comp measurable_fst)
        hqm.measurable |>.aestronglyMeasurable)
    filter_upwards with z
    calc
      ‖z.1 k*qfbSkeletonDrift V a start z.2 k‖ =
          ‖z.1 k‖*‖qfbSkeletonDrift V a start z.2 k‖ := norm_mul _ _
      _ ≤ ‖z.1 k‖*(4*B) := mul_le_mul_of_nonneg_left
        (norm_qfbForwardCompensator_le V hB _) (norm_nonneg _)
      _ = (4*B)*‖z.1 k‖ := mul_comm _ _
  exact hJ.sub hprod

theorem memLp_rawCompletedProcess_eight {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (N : ℕ) :
    MemLp (qfbRawCompletedProcess V a start N) 8
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  unfold qfbRawCompletedProcess
  apply memLp_finsetSum (Finset.range N) (p := 8)
  intro k hk
  exact memLp_rawInnovation_eight V hB a start k

/-- A direct client of the discrete martingale estimate on the original
completed-arrival filtration. The eighth-moment premise concerns only
the individual innovations, not the accumulated process. -/
theorem integral_rawCompletedProcess_eight_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ k, (∫ z, qfbRawCompletedInnovation V a start z k ^8
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤ K) (n : ℕ) :
    (∫ z, qfbRawCompletedProcess V a start n z ^8
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤ 4294967296*K*(n:ℝ)^4 := by
  apply terminal_eighth_moment_martingale
    (dynkinQuenchedClockSkeletonLaw a.1 start) completedJumpFiltration
    (qfbRawCompletedProcess V a start) (martingale_qfbRawCompletedProcess V hB a start)
    (memLp_rawCompletedProcess_eight V hB a start)
    (by intro z; simp [qfbRawCompletedProcess]) K hK
  intro k
  have he (z : QuenchedSpace) : qfbRawCompletedProcess V a start (k+1) z -
      qfbRawCompletedProcess V a start k z =
        qfbRawCompletedInnovation V a start z k := by
    simp only [qfbRawCompletedProcess,Finset.sum_range_succ]
    ring
  simpa only [he] using hbound k


/-- Absolute innovation bound before taking moments. This is also useful
on the event of an unusually large completed-arrival count. -/
theorem norm_rawInnovation_le_weightedBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (k : ℕ) :
    ‖qfbRawCompletedInnovation V a start z k‖ ≤
      (1 + |z.1 k|) * currentBudget V
        (tiledSkeletonState U a start z.2 k) := by
  let b := tiledSkeletonState U a start z.2 k
  let B := currentBudget V b
  unfold qfbRawCompletedInnovation
  calc
    _ ≤ ‖qfbSignedJump V b (z.2 k)‖ +
        ‖z.1 k * qfbForwardCompensator U V b‖ := norm_sub_le _ _
    _ ≤ B + |z.1 k| * B := by
      rw [norm_mul, Real.norm_eq_abs (z.1 k)]
      exact add_le_add (norm_signedJump_le_currentBudget V b _)
        (mul_le_mul_of_nonneg_left (norm_forwardCompensator_le_currentBudget V b)
          (abs_nonneg _))
    _ = _ := by dsimp [B,b]; ring

/-- A deterministic completed prefix estimate. On the event that the
first N arrivals occur by t, the sum of the nonnegative gaps is at most t.
The bound is not a uniform quenched estimate on the local current. -/
theorem norm_rawCompletedProcess_le_count_add_time {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (N : ℕ) (t B : ℝ) (hB : 0 ≤ B)
    (hgap : ∀ k ∈ Finset.range N, 0 ≤ z.1 k)
    (htime : (∑ k ∈ Finset.range N, z.1 k) ≤ t)
    (hcurrent : ∀ k ∈ Finset.range N,
      currentBudget V (tiledSkeletonState U a start z.2 k) ≤ B) :
    ‖qfbRawCompletedProcess V a start N z‖ ≤ ((N : ℝ) + t) * B := by
  unfold qfbRawCompletedProcess
  calc
    _ ≤ ∑ k ∈ Finset.range N, ‖qfbRawCompletedInnovation V a start z k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, (1 + z.1 k) * B := by
      apply Finset.sum_le_sum
      intro k hk
      have h := norm_rawInnovation_le_weightedBudget V a start z k
      rw [abs_of_nonneg (hgap k hk)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hcurrent k hk)
        (by linarith only [hgap k hk]))
    _ = ((N : ℝ) + ∑ k ∈ Finset.range N, z.1 k) * B := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right htime _) hB


/-- Measurability of the incident-current budget on the actual joint state. -/
theorem measurable_currentBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) : Measurable (currentBudget V) := by
  unfold currentBudget
  apply Finset.measurable_sum
  intro i hi
  exact (hV i).norm.add
    ((hV i).comp (measurable_qfbJointTranslate U (-step i))).norm

theorem currentBudget_le_four {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U) :
    currentBudget V a ≤ 4 * B := by
  unfold currentBudget
  calc
    _ ≤ ∑ i : Axis, (B+B) := by
      apply Finset.sum_le_sum
      intro i hi
      exact add_le_add (hB i a) (hB i _)
    _ = _ := by simp only [Fin.sum_univ_two]; ring

/-- Real-valued bounded observables inherit the already verified exact
stationarity on the original environment and offset skeleton. -/
theorem integral_skeleton_real_stationary (D : StationaryModel) (U : Rect)
    (f : Environment × GridOffset U → ℝ) (hf : Measurable f)
    {B : ℝ} (hB : ∀ a, ‖f a‖ ≤ B) (start : Lattice) (k : ℕ) :
    (∫ a, ∫ C, f (tiledSkeletonState U a start C k)
      ∂skeletonLaw a.1 start ∂jointLaw D U) =
      ∫ a, f a ∂jointLaw D U := by
  let fc : Environment × GridOffset U → ℂ := fun a => (f a : ℂ)
  have hfc : Measurable fc := Complex.measurable_ofReal.comp hf
  have hBc : ∀ a, ‖fc a‖ ≤ B := by
    intro a
    simpa only [fc, Complex.norm_real] using hB a
  have he (a : Environment × GridOffset U) :
      tiledSkeletonExpectation U fc a start k =
        ((∫ C, f (tiledSkeletonState U a start C k)
          ∂skeletonLaw a.1 start : ℝ) : ℂ) := by
    unfold tiledSkeletonExpectation fc
    exact integral_complex_ofReal
  have h := annealed_tiledSkeletonExpectation_stationarity D U fc hfc hBc start k
  simp_rw [he] at h
  change (∫ a, ((∫ C, f (tiledSkeletonState U a start C k)
    ∂skeletonLaw a.1 start : ℝ) : ℂ) ∂jointLaw D U) =
    ∫ a, (f a : ℂ) ∂jointLaw D U at h
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

/-- Stationary integration of the local eighth-power budget. This is the
actual offset law, not a bound uniform in the initial quenched state. -/
theorem integral_skeleton_currentBudget_eight_stationary
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (k : ℕ) :
    (∫ a, ∫ C, currentBudget V (tiledSkeletonState U a start C k)^8
      ∂skeletonLaw a.1 start ∂jointLaw D U) =
      ∫ a, currentBudget V a ^8 ∂jointLaw D U := by
  apply integral_skeleton_real_stationary D U
    (fun a => currentBudget V a ^8)
    ((measurable_currentBudget V hV).pow_const 8)
    (B := (4*B)^8) _ start k
  intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (currentBudget_nonneg V a) _)]
  exact pow_le_pow_left₀ (currentBudget_nonneg V a)
    (currentBudget_le_four V hB a) 8

/-- The bound on the actual residual retains the unfinished holding interval.
The inequality holds at each time on the same good clock/choice path. -/
theorem norm_forwardResidual_le_completed_add_elapsed {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖qfbForwardResidual U V a start t z‖ ≤
      ‖qfbRawCompletedProcess V a start ((realizedJumpClock z.1).count t) z‖ +
      |t - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count t)| *
        currentBudget V (tiledSkeletonState U a start z.2
          ((realizedJumpClock z.1).count t)) := by
  rw [qfbForwardResidual_eq_rawCompletedProcess_sub_unfinished V a start ht z hg]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Real.norm_eq_abs (t - _)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (norm_forwardCompensator_le_currentBudget V _) (abs_nonneg _)) _


/-- The unfinished part of the actual holding interval is bounded by
the corresponding full gap, not by the length of the time horizon. -/
theorem abs_elapsed_le_current_gap (z : QuenchedSpace)
    (hg : GoodRateTwoGaps z.1) {t : ℝ} (ht : 0 ≤ t) :
    |t - (realizedJumpClock z.1).holdingStart ((realizedJumpClock z.1).count t)| ≤
      z.1 ((realizedJumpClock z.1).count t) := by
  let c := realizedJumpClock z.1
  have hstart := SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation.holdingStart_count_le c ht
  have hgap : c.holdingTime (c.count t) = z.1 (c.count t) := by
    dsimp only [c]
    rw [realizedJumpClock_of_good z.1 hg]
    exact DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg _
  change |t-c.holdingStart (c.count t)| ≤ z.1 (c.count t)
  rw [abs_of_nonneg (sub_nonneg.mpr hstart),← hgap,JumpClock.holdingTime]
  exact sub_le_sub_right (c.lt_jumpTime_count t).le _

/-- Simultaneous bound for all times up to T on the event that the
actual count is at most 2^n. The unfinished term includes every
holding interval encountered by that horizon. -/
theorem forwardResidual_eight_le_dyadic_and_holdingSum {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (n : ℕ) {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hcount : (realizedJumpClock z.1).count T ≤ 2^n) :
    (qfbForwardResidual U V a start t z)^8 ≤
      6*(blockBound (qfbRawCompletedProcess V a start) 0 n z)^8 +
        390625*∑ k ∈ Finset.range ((realizedJumpClock z.1).count T+1),
          (z.1 k)^8*currentBudget V (tiledSkeletonState U a start z.2 k)^8 := by
  let c := realizedJumpClock z.1
  let k := c.count t
  let S := qfbRawCompletedProcess V a start
  let B := fun j => currentBudget V (tiledSkeletonState U a start z.2 j)
  have hkT : k ≤ c.count T := c.monotone_count htT
  have hk : k ≤ 2^n := hkT.trans hcount
  have hzero : S 0 z = 0 := by simp [S,qfbRawCompletedProcess]
  have hblock : ‖S k z‖ ≤ blockBound S 0 n z := by
    have h := abs_increment_le_blockBound S n 0 k z hk
    simpa only [Nat.zero_add,hzero,sub_zero,Real.norm_eq_abs] using h
  have helapsed : |t-c.holdingStart k| ≤ z.1 k :=
    abs_elapsed_le_current_gap z hg ht
  have hB : 0 ≤ B k := currentBudget_nonneg V _
  have hpoint : ‖qfbForwardResidual U V a start t z‖ ≤
      blockBound S 0 n z + z.1 k*B k := by
    apply (norm_forwardResidual_le_completed_add_elapsed V a start z hg ht).trans
    exact add_le_add hblock (mul_le_mul_of_nonneg_right helapsed hB)
  have hsum : (z.1 k)^8*(B k)^8 ≤
      ∑ j ∈ Finset.range (c.count T+1), (z.1 j)^8*(B j)^8 := by
    exact Finset.single_le_sum (f := fun j => (z.1 j)^8*(B j)^8)
      (fun j _ => mul_nonneg (pow_nonneg (hg.positive j).le _) (pow_nonneg (currentBudget_nonneg V _) _))
      (Finset.mem_range.mpr (by omega))
  calc
    _ = ‖qfbForwardResidual U V a start t z‖^8 := by
      rw [Real.norm_eq_abs,abs_pow_eight]
    _ ≤ (blockBound S 0 n z+z.1 k*B k)^8 :=
      pow_le_pow_left₀ (norm_nonneg _) hpoint _
    _ ≤ 6*(blockBound S 0 n z)^8+390625*(z.1 k*B k)^8 :=
      add_pow_eight_le _ _ (blockBound_nonneg S n 0 z)
        (mul_nonneg (hg.positive k).le hB)
    _ ≤ _ := by
      rw [mul_pow]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) _


/-- The eighth-moment constant for the actual independent rate-two gap. -/
def gapWeightMoment : ℝ :=
  6 + 390625 * ((Nat.factorial 8 : ℕ) : ℝ) / (2:ℝ)^8

theorem gapWeightMoment_nonneg : 0 ≤ gapWeightMoment := by
  unfold gapWeightMoment
  positivity

/-- The exact moment of the weight used in the raw innovation bound.
It does not depend on the arrival index. -/
theorem integral_gapWeight (k : ℕ) :
    (∫ g : ℕ → ℝ, 6+390625*(g k)^8 ∂dynkinRateTwoGapLaw) =
      gapWeightMoment := by
  have hm : AEStronglyMeasurable (fun r : ℝ => 6+390625*r^8)
      (expMeasure (2:ℝ)) := (by fun_prop)
  have h := (hasLaw_dynkinRateTwoGapLaw_apply k).integral_comp
    (f := fun r : ℝ => 6+390625*r^8) hm
  change (∫ g : ℕ → ℝ, 6+390625*(g k)^8 ∂dynkinRateTwoGapLaw) =
    ∫ r : ℝ, 6+390625*r^8 ∂expMeasure (2:ℝ) at h
  rw [h,integral_add (integrable_const _)
    ((SquareIce.Probability.integrable_pow_expMeasure_of_pos
      (by norm_num : (0:ℝ)<2) 8).const_mul 390625),
    integral_const,probReal_univ,one_smul,integral_const_mul,
    SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num : (0:ℝ)<2)]
  unfold gapWeightMoment
  ring

/-- At each fixed initial state, integrate the local innovation bound
against the original product law. The bound depends on the expected
local eighth power at that arrival, not on a supremum of the current. -/
theorem integral_rawInnovation_eight_le_skeletonBudget {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) :
    (∫ z, qfbRawCompletedInnovation V a start z k ^8
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      gapWeightMoment * ∫ C,
        currentBudget V (tiledSkeletonState U a start C k)^8
          ∂skeletonLaw a.1 start := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let g : QuenchedSpace → ℝ := fun z => 6+390625*(z.1 k)^8
  let b : QuenchedSpace → ℝ := fun z =>
    currentBudget V (tiledSkeletonState U a start z.2 k)^8
  have hg : Integrable g P :=
    (integrable_const 6).add
      ((integrable_eighth_power (memLp_gap_eight a.1 start k)).const_mul 390625)
  have hb : Measurable b := by
    exact ((measurable_currentBudget V hV).comp
      ((measurable_tiledSkeletonProcess_at U a start k).comp measurable_snd)).pow_const 8
  have hgmeas : Measurable g := by dsimp [g]; fun_prop
  have hgb : Integrable (fun z => g z*b z) P := by
    apply (hg.mul_const ((4*B)^8)).mono_nonneg
      (hgmeas.mul hb).aestronglyMeasurable
    · exact ae_of_all _ (fun z => by dsimp [g,b]; positivity)
    · filter_upwards with z
      apply mul_le_mul_of_nonneg_left _ (by dsimp [g]; positivity)
      exact pow_le_pow_left₀ (currentBudget_nonneg V _)
        (currentBudget_le_four V hB _) 8
  calc
    _ ≤ ∫ z, g z*b z ∂P :=
      integral_mono_ae (integrable_eighth_power
        (memLp_rawInnovation_eight V hB a start k)) hgb
        (ae_of_all _ fun z => rawInnovation_eight_le_localBudget V a start z k)
    _ = (∫ g : ℕ → ℝ, 6+390625*(g k)^8 ∂dynkinRateTwoGapLaw) *
        ∫ C, currentBudget V (tiledSkeletonState U a start C k)^8
          ∂skeletonLaw a.1 start := by
      exact integral_prod_mul (fun g : ℕ → ℝ => 6+390625*(g k)^8)
        (fun C => currentBudget V (tiledSkeletonState U a start C k)^8)
    _ = _ := by rw [integral_gapWeight]


/-- Joint measurability of the actual completed-arrival innovation,
with the initial environment and offset included. -/
theorem measurable_rawInnovation_joint {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (k : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbRawCompletedInnovation V q.1 start q.2 k) := by
  have hp : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.1,q.2.2)) := measurable_fst.prodMk
        (measurable_snd.comp measurable_snd)
  have hstate := (measurable_tiledSkeletonState_uncurry U start k).comp hp
  have hchoice : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      q.2.2 k) := (measurable_pi_apply k).comp
        (measurable_snd.comp measurable_snd)
  have hgap : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      q.2.1 k) := (measurable_pi_apply k).comp
        (measurable_fst.comp measurable_snd)
  unfold qfbRawCompletedInnovation
  exact ((residualIntegrability_measurable_signedJump_uncurried V hV).comp
    (hstate.prodMk hchoice)).sub
      (hgap.mul ((measurable_qfbForwardCompensator V hV).comp hstate))

/-- Eighth powers of the literal innovations are integrable under the
annealed offset law and have a bound independent of the arrival index.
The final right-hand side contains the stationary current moment,
not the uniform bound used to prove integrability. -/
theorem integral_rawInnovation_eight_le_stationaryBudget
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (k : ℕ) :
    let F := fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbRawCompletedInnovation V q.1 start q.2 k ^8
    Integrable F (tiledAugmentedQuenchedLaw D U start) ∧
      (∫ q, F q ∂tiledAugmentedQuenchedLaw D U start) ≤
        gapWeightMoment * ∫ a, currentBudget V a^8 ∂jointLaw D U := by
  dsimp only
  let F := fun q : (Environment × GridOffset U) × QuenchedSpace =>
    qfbRawCompletedInnovation V q.1 start q.2 k ^8
  let f : Environment × GridOffset U → ℝ := fun a => currentBudget V a^8
  let J : Environment × GridOffset U → ℝ := fun a =>
    ∫ C, f (tiledSkeletonState U a start C k) ∂skeletonLaw a.1 start
  let κ := tiledAugmentedQuenchedKernel U start
  have hF : Measurable F := (measurable_rawInnovation_joint V hV start k).pow_const 8
  have hf : Measurable f := (measurable_currentBudget V hV).pow_const 8
  have hfB (a : Environment × GridOffset U) : ‖f a‖ ≤ (4*B)^8 := by
    dsimp [f]
    rw [abs_of_nonneg (pow_nonneg (currentBudget_nonneg V a) _)]
    exact pow_le_pow_left₀ (currentBudget_nonneg V a) (currentBudget_le_four V hB a) 8
  have hJm : Measurable J := by
    let fc : Environment × GridOffset U → ℂ := fun a => (f a : ℂ)
    have hm := measurable_tiledSkeletonExpectation U fc
      (Complex.measurable_ofReal.comp hf) start k
    have he : J = fun a => (tiledSkeletonExpectation U fc a start k).re := by
      funext a
      unfold J tiledSkeletonExpectation fc
      rw [integral_complex_ofReal,Complex.ofReal_re]
    rw [he]
    exact Complex.measurable_re.comp hm
  have hJB (a : Environment × GridOffset U) : ‖J a‖ ≤ (4*B)^8 := by
    simpa only [J,probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := skeletonLaw a.1 start)
        (ae_of_all _ fun C => hfB (tiledSkeletonState U a start C k)))
  have hJi : Integrable J (jointLaw D U) :=
    Integrable.of_bound hJm.aestronglyMeasurable _ (ae_of_all _ hJB)
  have hinner (a : Environment × GridOffset U) :
      Integrable (fun z => F (a,z)) (κ a) := by
    dsimp [κ,F]
    rw [tiledAugmentedQuenchedKernel_apply,DeterministicTime.independentQuenchedLaw_eq_dynkin]
    exact integrable_eighth_power (memLp_rawInnovation_eight V hB a start k)
  have hle (a : Environment × GridOffset U) :
      (∫ z, F (a,z) ∂κ a) ≤ gapWeightMoment*J a := by
    dsimp [κ,F,J,f]
    rw [tiledAugmentedQuenchedKernel_apply,DeterministicTime.independentQuenchedLaw_eq_dynkin]
    exact integral_rawInnovation_eight_le_skeletonBudget V hV hB a start k
  have houter : Integrable (fun a => ∫ z, ‖F (a,z)‖ ∂κ a) (jointLaw D U) := by
    apply Integrable.of_bound
      (hF.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable)
      (gapWeightMoment*(4*B)^8)
    filter_upwards with a
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    have he : (∫ z, ‖F (a,z)‖ ∂κ a) = ∫ z, F (a,z) ∂κ a := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => Real.norm_of_nonneg (by dsimp [F]; positivity)
    rw [he]
    exact (hle a).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hJB a)) gapWeightMoment_nonneg)
  have hi : Integrable F (tiledAugmentedQuenchedLaw D U start) := by
    change Integrable F ((jointLaw D U).compProd κ)
    exact (Measure.integrable_compProd_iff hF.aestronglyMeasurable).2
      ⟨ae_of_all _ hinner,houter⟩
  refine ⟨hi,?_⟩
  change (∫ q, F q ∂tiledAugmentedQuenchedLaw D U start) ≤ _
  rw [tiledAugmentedQuenchedLaw,Measure.integral_compProd hi]
  have hFi : Integrable (fun a => ∫ z, F (a,z) ∂κ a) (jointLaw D U) := by
    apply houter.congr
    filter_upwards with a
    apply integral_congr_ae
    exact ae_of_all _ fun z => Real.norm_of_nonneg (by dsimp [F]; positivity)
  calc
    _ ≤ ∫ a, gapWeightMoment*J a ∂jointLaw D U :=
      integral_mono_ae hFi (hJi.const_mul gapWeightMoment) (ae_of_all _ hle)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_skeleton_currentBudget_eight_stationary D U V hV hB start k


/-- Membership in L8 from the annealed eighth moment just proved. -/
theorem memLp_rawInnovation_eight_annealed
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (k : ℕ) :
    MemLp (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbRawCompletedInnovation V q.1 start q.2 k) 8
      (tiledAugmentedQuenchedLaw D U start) := by
  apply (integrable_norm_rpow_iff (p := (8 : ℝ≥0∞))
    (measurable_rawInnovation_joint V hV start k).aestronglyMeasurable
    (by norm_num) (by simp)).1
  have h := (integral_rawInnovation_eight_le_stationaryBudget D U V hV hB start k).1
  have hp : (8:ℝ≥0∞).toReal = ((8:ℕ):ℝ) := by norm_num
  rw [hp]
  simpa only [Real.norm_eq_abs,Real.rpow_natCast,abs_pow_eight] using h

theorem measurable_rawCompletedProcess_joint {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (n : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbRawCompletedProcess V q.1 start n q.2) := by
  unfold qfbRawCompletedProcess
  exact Finset.measurable_sum _ (fun k _ => measurable_rawInnovation_joint V hV start k)

theorem memLp_rawCompletedProcess_eight_annealed
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (n : ℕ) :
    MemLp (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbRawCompletedProcess V q.1 start n q.2) 8
      (tiledAugmentedQuenchedLaw D U start) := by
  unfold qfbRawCompletedProcess
  apply memLp_finsetSum (Finset.range n) (p := 8)
  intro k hk
  exact memLp_rawInnovation_eight_annealed D U V hV hB start k

/-- The mixed Taylor term is integrable for two L8 functions. -/
private theorem integrable_mixed_eight {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f d : α → ℝ} (hf : MemLp f 8 μ) (hd : MemLp d 8 μ) :
    Integrable (fun x => f x^7*d x) μ := by
  apply ((integrable_eighth_power hf).add (integrable_eighth_power hd)).mono'
    ((hf.aestronglyMeasurable.pow 7).mul hd.aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact abs_mixed_linear_le _ _

/-- Cancellation of the actual mixed term after any deterministic
arrival index l. We first prove it on each quenched fibre with its
original completed-arrival filtration. -/
theorem integral_shifted_rawCompleted_linearTerm_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    {B : ℝ} (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (l n : ℕ) :
    (∫ z, (qfbRawCompletedProcess V a start (l+n) z -
        qfbRawCompletedProcess V a start l z)^7 *
        qfbRawCompletedInnovation V a start z (l+n)
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) = 0 := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let F := completedJumpFiltration
  let M := qfbRawCompletedProcess V a start
  let d := fun z => qfbRawCompletedInnovation V a start z (l+n)
  let f := fun z => M (l+n) z-M l z
  have hM := martingale_qfbRawCompletedProcess V hB a start
  have hmeas : StronglyMeasurable[F (l+n)] f :=
    (hM.stronglyMeasurable (l+n)).sub
      ((hM.stronglyMeasurable l).mono (F.mono (Nat.le_add_right l n)))
  have hf : MemLp f 8 P := (memLp_rawCompletedProcess_eight V hB a start (l+n)).sub
    (memLp_rawCompletedProcess_eight V hB a start l)
  have hd : MemLp d 8 P := memLp_rawInnovation_eight V hB a start (l+n)
  have he : d = M (l+n+1)-M (l+n) := by
    funext z
    simp only [d,M,Pi.sub_apply,qfbRawCompletedProcess,Finset.sum_range_succ]
    ring
  have hc : P[d | F (l+n)] =ᵐ[P] 0 := by
    rw [he]
    filter_upwards [condExp_sub (hM.integrable (l+n+1))
      (hM.integrable (l+n)) (F (l+n)),
      hM.condExp_ae_eq (Nat.le_succ (l+n)),
      hM.condExp_ae_eq (le_refl (l+n))] with z h₀ h₁ h₂
    calc
      _ = P[M (l+n+1) | F (l+n)] z-P[M (l+n) | F (l+n)] z := h₀
      _ = 0 := by rw [h₁,h₂,sub_self]
  exact integral_linear_term_eq_zero P (F (l+n)) (F.le (l+n))
    f d hmeas (hd.integrable (by norm_num)) (integrable_mixed_eight hf hd) hc

/-- Genuine annealed eighth-moment estimate for each deterministic
completed-arrival block. The increment moment is annealed; no uniform
quenched moment bound is substituted for it. -/
theorem integral_rawCompleted_block_eight_annealed
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (l n : ℕ) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbRawCompletedProcess V q.1 start (l+n) q.2 -
        qfbRawCompletedProcess V q.1 start l q.2)^8
          ∂tiledAugmentedQuenchedLaw D U start) ≤
      4294967296*(gapWeightMoment *
        ∫ a, currentBudget V a^8 ∂jointLaw D U)*(n:ℝ)^4 := by
  let μ := tiledAugmentedQuenchedLaw D U start
  let M := fun k (q : (Environment × GridOffset U) × QuenchedSpace) =>
    qfbRawCompletedProcess V q.1 start (l+k) q.2 -
      qfbRawCompletedProcess V q.1 start l q.2
  let d := fun k (q : (Environment × GridOffset U) × QuenchedSpace) =>
    qfbRawCompletedInnovation V q.1 start q.2 (l+k)
  let K := gapWeightMoment * ∫ a, currentBudget V a^8 ∂jointLaw D U
  have hK : 0 ≤ K := mul_nonneg gapWeightMoment_nonneg
    (integral_nonneg (fun a => by positivity))
  have hM (k : ℕ) : MemLp (M k) 8 μ :=
    (memLp_rawCompletedProcess_eight_annealed D U V hV hB start (l+k)).sub
      (memLp_rawCompletedProcess_eight_annealed D U V hV hB start l)
  have hd (k : ℕ) : MemLp (d k) 8 μ :=
    memLp_rawInnovation_eight_annealed D U V hV hB start (l+k)
  have hstep (k : ℕ) (q : (Environment × GridOffset U) × QuenchedSpace) :
      M (k+1) q = M k q+d k q := by
    dsimp only [M,d,qfbRawCompletedProcess]
    rw [show l+(k+1) = (l+k)+1 by omega,Finset.sum_range_succ]
    ring
  have hcancel (k : ℕ) : (∫ q, M k q^7*d k q ∂μ) = 0 := by
    have hi := integrable_mixed_eight (hM k) (hd k)
    change (∫ q, M k q^7*d k q ∂tiledAugmentedQuenchedLaw D U start) = 0
    rw [tiledAugmentedQuenchedLaw,Measure.integral_compProd hi]
    simp_rw [tiledAugmentedQuenchedKernel_apply,DeterministicTime.independentQuenchedLaw_eq_dynkin]
    have he : (fun a => ∫ z, M k (a,z)^7*d k (a,z)
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) = fun _ => (0:ℝ) := by
      funext a
      exact integral_shifted_rawCompleted_linearTerm_zero V hB a start l k
    rw [he,integral_zero]
  have hb (k : ℕ) : (∫ q, d k q^8 ∂μ) ≤ K :=
    (integral_rawInnovation_eight_le_stationaryBudget D U V hV hB start (l+k)).2
  exact terminal_eighth_moment_of_cancellation μ M d K hK
    (fun q => by simp [M]) hstep
    (fun k => integrable_eighth_power (hM k)) (fun k => integrable_eighth_power (hd k))
    (fun k => integrable_mixed_eight (hM k) (hd k)) hcancel hb n

/-- Apply the dyadic pathwise majorant on the actual annealed offset law.
Every deterministic block is controlled, not only the block at index zero. -/
theorem integral_rawCompleted_blockBound_eight_annealed
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (n l : ℕ) :
    let μ := tiledAugmentedQuenchedLaw D U start
    let M := fun k (q : (Environment × GridOffset U) × QuenchedSpace) =>
      qfbRawCompletedProcess V q.1 start k q.2
    let C := 4294967296*(gapWeightMoment *
      ∫ a, currentBudget V a^8 ∂jointLaw D U)
    Integrable (fun q => blockBound M l n q^8) μ ∧
      (∫ q, blockBound M l n q^8 ∂μ) ≤ 100000*C*(2:ℝ)^(4*n) := by
  dsimp only
  let μ := tiledAugmentedQuenchedLaw D U start
  let M := fun k (q : (Environment × GridOffset U) × QuenchedSpace) =>
    qfbRawCompletedProcess V q.1 start k q.2
  let C := 4294967296*(gapWeightMoment *
    ∫ a, currentBudget V a^8 ∂jointLaw D U)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (mul_nonneg gapWeightMoment_nonneg
      (integral_nonneg fun a => by positivity))
  apply integral_blockBound_eight_le μ M
    (measurable_rawCompletedProcess_joint V hV start) C hC
  · intro j k
    have h := integrable_eighth_power
      ((memLp_rawCompletedProcess_eight_annealed D U V hV hB start (j+2^k)).sub
        (memLp_rawCompletedProcess_eight_annealed D U V hV hB start j))
    simpa only [M,Pi.sub_apply,abs_pow_eight] using h
  · intro j k
    have h := integral_rawCompleted_block_eight_annealed D U V hV hB start j (2^k)
    change (∫ q, |M (j+2^k) q-M j q|^8 ∂μ) ≤ C*(2:ℝ)^(4*k)
    simp only [abs_pow_eight]
    calc
      _ ≤ C*((2^k : ℕ):ℝ)^4 := h
      _ = _ := by rw [Nat.cast_pow,Nat.cast_ofNat,←pow_mul,Nat.mul_comm]


/-- The actual start of each holding interval is the sum of all
previous gaps on the good fibre. -/
theorem holdingStart_eq_gapSum (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (k : ℕ) :
    (realizedJumpClock z.1).holdingStart k = ∑ j ∈ Finset.range k, z.1 j := by
  rw [realizedJumpClock_of_good z.1 hg,
    DeterministicTime.goodJumpClock_holdingStart_eq_poissonArrival z hg k]
  rfl

/-- A second simultaneous pathwise estimate, suitable on the event of
a large Poisson count. It uses the sum of local eighth powers and retains
the actual unfinished holding interval. No higher current moment is used. -/
theorem forwardResidual_eight_le_countBudgetSum {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    (qfbForwardResidual U V a start t z)^8 ≤
      (((realizedJumpClock z.1).count T : ℝ)+T)^8 *
      ∑ j ∈ Finset.range ((realizedJumpClock z.1).count T+1),
        currentBudget V (tiledSkeletonState U a start z.2 j)^8 := by
  let c := realizedJumpClock z.1
  let k := c.count t
  let N := c.count T
  let B := fun j => currentBudget V (tiledSkeletonState U a start z.2 j)
  obtain ⟨j,hj,hmax⟩ := (Finset.range (N+1)).exists_max_image B
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hB : 0 ≤ B j := currentBudget_nonneg V _
  have hkN : k ≤ N := c.monotone_count htT
  have hk : k ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
  have hstart := SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation.holdingStart_count_le c ht
  have hprefix : ‖qfbRawCompletedProcess V a start k z‖ ≤
      ((k:ℝ)+c.holdingStart k)*B j := by
    apply norm_rawCompletedProcess_le_count_add_time V a start z k _ _ hB
    · intro i hi
      exact (hg.positive i).le
    · exact le_of_eq (holdingStart_eq_gapSum z hg k).symm
    · intro i hi
      exact hmax i (Finset.mem_range.mpr (by
        have hi' := Finset.mem_range.mp hi
        omega))
  have hres : ‖qfbForwardResidual U V a start t z‖ ≤ ((N:ℝ)+T)*B j := by
    calc
      _ ≤ ((k:ℝ)+c.holdingStart k)*B j +
          |t-c.holdingStart k| *B j := by
        apply (norm_forwardResidual_le_completed_add_elapsed V a start z hg ht).trans
        exact add_le_add hprefix
          (mul_le_mul_of_nonneg_left (hmax k hk) (abs_nonneg _))
      _ = ((k:ℝ)+t)*B j := by
        rw [abs_of_nonneg (sub_nonneg.mpr hstart)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (add_le_add (by exact_mod_cast hkN) htT) hB
  have hsum : (B j)^8 ≤ ∑ i ∈ Finset.range (N+1), (B i)^8 := by
    exact Finset.single_le_sum (f := fun i => (B i)^8)
      (fun i _ => pow_nonneg (currentBudget_nonneg V _) _) hj
  calc
    _ = ‖qfbForwardResidual U V a start t z‖^8 := by
      rw [Real.norm_eq_abs,abs_pow_eight]
    _ ≤ (((N:ℝ)+T)*B j)^8 := pow_le_pow_left₀ (norm_nonneg _) hres _
    _ = ((N:ℝ)+T)^8*(B j)^8 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)


/-- Use the existing finite-offset construction to realize the actual
fair checkerboard phase. The extra independent bit is discarded by
a measure-preserving map, not fixed to a deterministic value. -/
abbrev phaseRect : Rect where
  m := 2
  n := 2
  hm := by decide
  hn := by decide

def phaseOfOffset (a : GridOffset phaseRect) :
    PhaseAugmented.Phase := a.1+a.2

def phaseStateOfOffset (a : Environment × GridOffset phaseRect) :
    PhaseAugmented.Ω := (a.1,phaseOfOffset a.2)

theorem phaseOfOffset_translate (z : Lattice) (a : GridOffset phaseRect) :
    phaseOfOffset (a-offsetCast phaseRect z) =
      PhaseAugmented.phaseIncrement z+phaseOfOffset a := by
  change (a.1-(z.1:ZMod 2))+(a.2-(z.2:ZMod 2)) =
    (z.1:ZMod 2)+(z.2:ZMod 2)+(a.1+a.2)
  have h (b : ZMod 2) : -b = b := by
    exact CharTwo.neg_eq b
  simp only [sub_eq_add_neg,h]
  ac_rfl

theorem phaseStateOfOffset_translate (z : Lattice)
    (a : Environment × GridOffset phaseRect) :
    phaseStateOfOffset (jointTranslate phaseRect z a) =
      PhaseAugmented.augTranslate z (phaseStateOfOffset a) := by
  apply Prod.ext
  · rfl
  · exact phaseOfOffset_translate z a.2

/-- Each fibre of the phase map has exactly two elements. -/
def phaseOffsetFiberEquiv (σ : PhaseAugmented.Phase) :
    (phaseOfOffset ⁻¹' ({σ} : Set PhaseAugmented.Phase)) ≃
      PhaseAugmented.Phase where
  toFun a := a.1.1
  invFun b := ⟨(b,σ-b),by
    change b+(σ-b) = σ
    abel⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h : a.1.1+a.1.2 = σ := a.2
      change σ-a.1.1 = a.1.2
      calc
        _ = (a.1.1+a.1.2)-a.1.1 := congrArg (fun x : PhaseAugmented.Phase => x-a.1.1) h.symm
        _ = _ := by abel
  right_inv _ := rfl

theorem measurePreserving_phaseOfOffset :
    MeasurePreserving phaseOfOffset (offsetLaw phaseRect) PhaseAugmented.phaseLaw := by
  classical
  have hm : Measurable phaseOfOffset := measurable_of_finite _
  refine ⟨hm,?_⟩
  apply Measure.ext_of_singleton
  intro σ
  let _ := Fintype.ofFinite (phaseOfOffset ⁻¹' ({σ} : Set PhaseAugmented.Phase))
  let _ := Fintype.ofFinite ({σ} : Set PhaseAugmented.Phase)
  rw [Measure.map_apply hm (measurableSet_singleton σ)]
  unfold offsetLaw PhaseAugmented.phaseLaw
  rw [PMF.toMeasure_uniformOfFintype_apply _ ((measurableSet_singleton σ).preimage hm),
    PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton σ),
    Fintype.card_congr (phaseOffsetFiberEquiv σ)]
  change (Fintype.card (ZMod 2) : ℝ≥0∞) / Fintype.card (ZMod 2 × ZMod 2) =
    (Fintype.card ({σ} : Set PhaseAugmented.Phase) : ℝ≥0∞) / Fintype.card (ZMod 2)
  simp only [Fintype.card_prod,ZMod.card]
  norm_num [ENNReal.div_eq_inv_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
  norm_num [ENNReal.toReal_mul]

theorem measurePreserving_phaseStateOfOffset (D : StationaryModel) :
    MeasurePreserving phaseStateOfOffset (jointLaw D phaseRect) (PhaseAugmented.law D) := by
  exact (MeasurePreserving.id D.π).prod measurePreserving_phaseOfOffset

/-- A phase-dependent current can be evaluated on the actual offset path
without losing its phase dependence or changing its initial law. -/
def liftPhaseCurrent (V : Axis → PhaseAugmented.Ω → ℝ) :
    Axis → (Environment × GridOffset phaseRect) → ℝ :=
  fun i a => V i (phaseStateOfOffset a)

theorem liftPhaseCurrent_translate (V : Axis → PhaseAugmented.Ω → ℝ)
    (z : Lattice) (i : Axis) (a : Environment × GridOffset phaseRect) :
    qfbCurrentTranslate (liftPhaseCurrent V) z i a =
      V i (PhaseAugmented.augTranslate z (phaseStateOfOffset a)) := by
  change V i (phaseStateOfOffset (jointTranslate phaseRect z a)) = _
  rw [phaseStateOfOffset_translate]

theorem phaseStateOfOffset_skeleton (a : Environment × GridOffset phaseRect)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    phaseStateOfOffset (tiledSkeletonState phaseRect a start C k) =
      PhaseAugmented.augTranslate (walkState start C k) (phaseStateOfOffset a) :=
  phaseStateOfOffset_translate _ _


/-- Exponential tilting of the exact rate-two Poisson mass.
No probabilistic exponential-moment theorem is needed. -/
theorem rateTwoPoissonWeight_double_time (T : ℝ) (n : ℕ) :
    rateTwoPoissonWeight T n =
      Real.exp (2*T)*(1/2:ℝ)^n*rateTwoPoissonWeight (2*T) n := by
  unfold rateTwoPoissonWeight
  have he : Real.exp (-(2*T)) =
      Real.exp (2*T)*Real.exp (-(2*(2*T))) := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hp : (2*T)^n = (1/2:ℝ)^n*(2*(2*T))^n := by
    rw [←mul_pow]
    congr 1
    ring
  rw [he,hp]
  ring

/-- On the large-count event, exponential tilting absorbs the degree-nine
polynomial, using only eighth powers of the spatial current. -/
theorem exists_uniform_largeCount_weight :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ≥ (0:ℝ), ∀ n : ℕ,
      (if 8*T < (n:ℝ) then ((n:ℝ)+T)^8*((n:ℝ)+1) else 0) *
        rateTwoPoissonWeight T n ≤ K*rateTwoPoissonWeight (2*T) n := by
  let f : ℕ → ℝ := fun n => ((n:ℝ)+1)^9*(3/4:ℝ)^n
  have hf : Summable f := by
    have hs : Summable (fun n : ℕ => (n:ℝ)^9*(3/4:ℝ)^n) :=
      summable_pow_mul_geometric_of_norm_lt_one 9 (by norm_num)
    have hs' := (summable_nat_add_iff
      (f := fun n : ℕ => (n:ℝ)^9*(3/4:ℝ)^n) 1).2 hs
    apply (hs'.mul_left (4/3:ℝ)).congr
    intro n
    dsimp [f]
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  have hfn (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  let K := 256 * ∑' n, f n
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (tsum_nonneg hfn)
  refine ⟨K,hK,fun T hT n => ?_⟩
  split_ifs with hn
  · have hlog : (1/3:ℝ) ≤ Real.log (3/2) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
      rw [show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num,Real.log_inv] at h
      linarith
    have hexp : Real.exp (2*T) ≤ (3/2:ℝ)^n := by
      rw [←Real.exp_log (by norm_num : (0:ℝ)<3/2),←Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      nlinarith only [hn,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
    have hpow : ((n:ℝ)+T)^8*((n:ℝ)+1) ≤ 256*((n:ℝ)+1)^9 := by
      have hp := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+T by positivity)
        (show (n:ℝ)+T ≤ 2*((n:ℝ)+1) by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]) 8
      calc
        _ ≤ (2*((n:ℝ)+1))^8*((n:ℝ)+1) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
        _ = _ := by ring
    rw [rateTwoPoissonWeight_double_time T n]
    have he : Real.exp (2*T)*(1/2:ℝ)^n ≤ (3/4:ℝ)^n := by
      calc
        _ ≤ (3/2:ℝ)^n*(1/2:ℝ)^n :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
        _ = _ := by rw [←mul_pow]; norm_num
    have hterm : ((n:ℝ)+T)^8*((n:ℝ)+1)*
        (Real.exp (2*T)*(1/2:ℝ)^n) ≤ K := by
      calc
        _ ≤ (256*((n:ℝ)+1)^9)*(3/4:ℝ)^n :=
          mul_le_mul hpow he (by positivity) (by positivity)
        _ = 256*f n := by dsimp [f]; ring
        _ ≤ K := mul_le_mul_of_nonneg_left (hf.le_tsum n (fun j _ => hfn j))
          (by norm_num)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hterm
      (rateTwoPoissonWeight_nonneg (by positivity) n)
  · rw [zero_mul]
    exact mul_nonneg hK (rateTwoPoissonWeight_nonneg (by positivity) n)

/-- The tail polynomial is integrable under the original Poisson law,
with a bound uniform in the continuous-time horizon. -/
theorem exists_uniform_largeCount_integral :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ) (hT : 0 ≤ T),
      let F := fun n : ℕ =>
        if 8*T < (n:ℝ) then ((n:ℝ)+T)^8*((n:ℝ)+1) else 0
      Integrable F (ProbabilityTheory.poissonMeasure (clockRate T hT)) ∧
        (∫ n, F n ∂ProbabilityTheory.poissonMeasure (clockRate T hT)) ≤ K := by
  obtain ⟨K,hK,hbound⟩ := exists_uniform_largeCount_weight
  refine ⟨K,hK,fun T hT => ?_⟩
  dsimp only
  let F := fun n : ℕ => if 8*T < (n:ℝ) then ((n:ℝ)+T)^8*((n:ℝ)+1) else 0
  have hF (n : ℕ) : 0 ≤ F n := by dsimp [F]; split_ifs <;> positivity
  have hs : Summable (fun n => F n*rateTwoPoissonWeight T n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hF n) (rateTwoPoissonWeight_nonneg hT n))
      (hbound T hT) ((summable_rateTwoPoissonWeight (2*T)).mul_left K)
  have hi : Integrable F (ProbabilityTheory.poissonMeasure (clockRate T hT)) := by
    rw [ProbabilityTheory.integrable_poissonMeasure_iff]
    apply hs.congr
    intro n
    rw [Real.norm_of_nonneg (hF n)]
    simp only [rateTwoPoissonWeight,coe_clockRate]
    ring
  refine ⟨hi,?_⟩
  rw [ProbabilityTheory.integral_poissonMeasure' hi]
  calc
    _ = ∑' n, F n*rateTwoPoissonWeight T n := by
      apply tsum_congr
      intro n
      simp only [rateTwoPoissonWeight,coe_clockRate,smul_eq_mul]
      ring
    _ ≤ ∑' n, K*rateTwoPoissonWeight (2*T) n :=
      Summable.tsum_le_tsum (hbound T hT) hs
        ((summable_rateTwoPoissonWeight (2*T)).mul_left K)
    _ = K := by rw [tsum_mul_left,tsum_rateTwoPoissonWeight,mul_one]


/-- Stationarity for the nonnegative eighth-power budget, before
conversion from the extended nonnegative integral. -/
theorem lintegral_skeletonBudget_eight_stationary
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (k : ℕ) :
    (∫⁻ a, ∫⁻ C, ENNReal.ofReal
      (currentBudget V (tiledSkeletonState U a start C k)^8)
      ∂skeletonLaw a.1 start ∂jointLaw D U) =
      ENNReal.ofReal (∫ a, currentBudget V a^8 ∂jointLaw D U) := by
  let f : Environment × GridOffset U → ℝ := fun a => currentBudget V a^8
  let J : Environment × GridOffset U → ℝ := fun a =>
    ∫ C, f (tiledSkeletonState U a start C k) ∂skeletonLaw a.1 start
  have hf : Measurable f := (measurable_currentBudget V hV).pow_const 8
  have hf0 (a : Environment × GridOffset U) : 0 ≤ f a := by dsimp [f]; positivity
  have hfB (a : Environment × GridOffset U) : ‖f a‖ ≤ (4*B)^8 := by
    rw [Real.norm_of_nonneg (hf0 a)]
    exact pow_le_pow_left₀ (currentBudget_nonneg V a)
      (currentBudget_le_four V hB a) 8
  have hinner (a : Environment × GridOffset U) :
      Integrable (fun C => f (tiledSkeletonState U a start C k)) (skeletonLaw a.1 start) :=
    Integrable.of_bound (hf.comp
      (measurable_tiledSkeletonProcess_at U a start k)).aestronglyMeasurable _
      (ae_of_all _ fun C => hfB _)
  have hJm : Measurable J := by
    let fc : Environment × GridOffset U → ℂ := fun a => (f a : ℂ)
    have hm := measurable_tiledSkeletonExpectation U fc
      (Complex.measurable_ofReal.comp hf) start k
    have he : J = fun a => (tiledSkeletonExpectation U fc a start k).re := by
      funext a
      unfold J tiledSkeletonExpectation fc
      rw [integral_complex_ofReal,Complex.ofReal_re]
    rw [he]
    exact Complex.measurable_re.comp hm
  have hJB (a : Environment × GridOffset U) : ‖J a‖ ≤ (4*B)^8 := by
    simpa only [J,probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := skeletonLaw a.1 start)
        (ae_of_all _ fun C => hfB (tiledSkeletonState U a start C k)))
  have hJi : Integrable J (jointLaw D U) :=
    Integrable.of_bound hJm.aestronglyMeasurable ((4*B)^8) (ae_of_all _ hJB)
  have hJ0 (a : Environment × GridOffset U) : 0 ≤ J a :=
    integral_nonneg fun C => hf0 _
  calc
    _ = ∫⁻ a, ENNReal.ofReal (J a) ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      exact (ofReal_integral_eq_lintegral_ofReal (hinner a)
        (ae_of_all _ fun C => hf0 _)).symm
    _ = ENNReal.ofReal (∫ a, J a ∂jointLaw D U) :=
      (ofReal_integral_eq_lintegral_ofReal hJi (ae_of_all _ hJ0)).symm
    _ = _ := by
      congr 1
      exact integral_skeleton_currentBudget_eight_stationary D U V hV hB start k

/-- Exact separation of any nonnegative measurable clock weight from
the actual stationary spatial eighth moment. The clock weight may
depend on the whole holding-time sequence and its random count. -/
theorem lintegral_clockWeight_mul_budget_eight
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (k : ℕ)
    (g : RateTwoClockSpace → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      g q.2.1 * ENNReal.ofReal
        (currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)^8)
      ∂tiledAugmentedQuenchedLaw D U start) =
      (∫⁻ x, g x ∂rateTwoGapLaw) *
        ENNReal.ofReal (∫ a, currentBudget V a^8 ∂jointLaw D U) := by
  let f : Environment × GridOffset U → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (currentBudget V a^8)
  have hf : Measurable f := ((measurable_currentBudget V hV).pow_const 8).ennreal_ofReal
  have hstate : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      tiledSkeletonState U q.1 start q.2.2 k) :=
    (measurable_tiledSkeletonState_uncurry U start k).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hm : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      g q.2.1*f (tiledSkeletonState U q.1 start q.2.2 k)) :=
    (hg.comp (measurable_fst.comp measurable_snd)).mul (hf.comp hstate)
  change (∫⁻ q, g q.2.1*f (tiledSkeletonState U q.1 start q.2.2 k)
    ∂tiledAugmentedQuenchedLaw D U start) = _
  rw [tiledAugmentedQuenchedLaw,Measure.lintegral_compProd hm]
  simp only [tiledAugmentedQuenchedKernel_apply]
  calc
    _ = ∫⁻ a, (∫⁻ x, g x ∂rateTwoGapLaw) *
        (∫⁻ C, f (tiledSkeletonState U a start C k) ∂skeletonLaw a.1 start)
        ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      rw [independentQuenchedLaw]
      exact lintegral_prod_mul hg.aemeasurable
        (hf.comp (measurable_tiledSkeletonProcess_at U a start k)).aemeasurable
    _ = _ := by
      rw [lintegral_const_mul]
      · congr 1
        exact lintegral_skeletonBudget_eight_stationary D U V hV hB start k
      · let κ : Kernel (Environment × GridOffset U) (ℕ → Choice) :=
          (skeletonKernel start).comap
            (Prod.fst : Environment × GridOffset U → Environment) measurable_fst
        change Measurable (fun a => ∫⁻ C,
          f (tiledSkeletonState U a start C k) ∂κ a)
        apply Measurable.lintegral_kernel_prod_right
        exact hf.comp (measurable_tiledSkeletonState_uncurry U start k)


/-- Tonelli extends the exact clock/spatial separation to an arbitrary
sequence of nonnegative clock weights. -/
theorem lintegral_tsum_clockWeight_mul_budget_eight
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice)
    (g : ℕ → RateTwoClockSpace → ℝ≥0∞) (hg : ∀ k, Measurable (g k)) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ∑' k, g k q.2.1 * ENNReal.ofReal
        (currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)^8)
      ∂tiledAugmentedQuenchedLaw D U start) =
      (∫⁻ x, ∑' k, g k x ∂rateTwoGapLaw) *
        ENNReal.ofReal (∫ a, currentBudget V a^8 ∂jointLaw D U) := by
  have hm (k : ℕ) : Measurable
      (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        g k q.2.1 * ENNReal.ofReal
          (currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)^8)) := by
    have hs := (measurable_tiledSkeletonState_uncurry U start k).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
        Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace => (q.1,q.2.2)))
    exact ((hg k).comp (measurable_fst.comp measurable_snd)).mul
      ((((measurable_currentBudget V hV).comp hs).pow_const 8).ennreal_ofReal)
  rw [lintegral_tsum (fun k => (hm k).aemeasurable),
    lintegral_tsum (fun k => (hg k).aemeasurable)]
  simp_rw [lintegral_clockWeight_mul_budget_eight D U V hV hB start _ _ (hg _)]
  exact ENNReal.tsum_mul_right

/-- A finite deterministic holding sum has expected value exactly its
number of terms times the stationary eighth moment and the eighth gap moment.
This also bounds the unfinished contribution on the small-count event. -/
theorem lintegral_holdingSum_eight
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (N : ℕ) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ∑ k ∈ Finset.range N, ENNReal.ofReal
        ((q.2.1 k)^8*currentBudget V
          (tiledSkeletonState U q.1 start q.2.2 k)^8)
      ∂tiledAugmentedQuenchedLaw D U start) =
      (N:ℝ≥0∞)*ENNReal.ofReal ((Nat.factorial 8:ℝ)/(2:ℝ)^8) *
        ENNReal.ofReal (∫ a, currentBudget V a^8 ∂jointLaw D U) := by
  have hg (k : ℕ) : Measurable
      (fun g : RateTwoClockSpace => ENNReal.ofReal ((g k)^8)) :=
    ((measurable_pi_apply k).pow_const 8).ennreal_ofReal
  have hm (k : ℕ) : Measurable
      (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        ENNReal.ofReal ((q.2.1 k)^8*currentBudget V
          (tiledSkeletonState U q.1 start q.2.2 k)^8)) := by
    have hs := (measurable_tiledSkeletonState_uncurry U start k).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
        Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace => (q.1,q.2.2)))
    exact (((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).pow_const 8 |>.mul
      (((measurable_currentBudget V hV).comp hs).pow_const 8)).ennreal_ofReal
  have hgap (k : ℕ) :
      (∫⁻ g : RateTwoClockSpace, ENNReal.ofReal ((g k)^8) ∂rateTwoGapLaw) =
        ENNReal.ofReal ((Nat.factorial 8:ℝ)/(2:ℝ)^8) := by
    have hmap := (hasLaw_rateTwoGap k).map_eq
    have h := lintegral_map (μ := rateTwoGapLaw)
      (f := fun r : ℝ => ENNReal.ofReal (r^8)) (by fun_prop)
      (measurable_pi_apply k)
    rw [hmap] at h
    rw [← h,← ofReal_integral_eq_lintegral_ofReal
      (SquareIce.Probability.integrable_pow_expMeasure_of_pos
        (by norm_num : (0:ℝ)<2) 8)
      (ae_of_all _ fun r => by positivity),
      SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num : (0:ℝ)<2)]
  rw [lintegral_finsetSum]
  · calc
      _ = ∑ k ∈ Finset.range N,
          (∫⁻ g : RateTwoClockSpace, ENNReal.ofReal ((g k)^8) ∂rateTwoGapLaw) *
            ENNReal.ofReal (∫ a, currentBudget V a^8 ∂jointLaw D U) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (_:ℝ)^8)]
        exact lintegral_clockWeight_mul_budget_eight D U V hV hB start k _ (hg k)
      _ = _ := by simp_rw [hgap]; simp [nsmul_eq_mul,mul_assoc]
  · intro k hk
    exact hm k

/-- Clock weight used on the event of more than eight times the time horizon
arrivals. Every index through the current unfinished interval is included. -/
def largeCountWeight (T : ℝ) (k : ℕ) (g : RateTwoClockSpace) : ℝ≥0∞ :=
  let N := (realizedJumpClock g).count T
  if 8*T < (N:ℝ) ∧ k ≤ N then ENNReal.ofReal (((N:ℝ)+T)^8) else 0

theorem measurable_largeCountWeight (T : ℝ) (k : ℕ) :
    Measurable (largeCountWeight T k) := by
  have hc : Measurable (fun g : RateTwoClockSpace => (realizedJumpClock g).count T) := by
    have he : (fun g : RateTwoClockSpace => (realizedJumpClock g).count T) =
        fun g => ClockBridge.realizedCount g (Real.toNNReal T) :=
      funext fun g => ClockBridge.realizedRealCount_eq_toNNReal g T
    rw [he]
    exact ContinuousNaturalFiltration.measurable_realizedCount _
  let F : ℕ → ℝ≥0∞ := fun N =>
    if 8*T < (N:ℝ) ∧ k ≤ N then ENNReal.ofReal (((N:ℝ)+T)^8) else 0
  exact (measurable_of_countable F).comp hc

theorem tsum_largeCountWeight (T : ℝ) (g : RateTwoClockSpace) :
    (∑' k, largeCountWeight T k g) =
      ENNReal.ofReal (if 8*T < ((realizedJumpClock g).count T:ℝ) then
        (((realizedJumpClock g).count T:ℝ)+T)^8 *
          (((realizedJumpClock g).count T:ℝ)+1) else 0) := by
  let N := (realizedJumpClock g).count T
  change (∑' k, (if 8*T < (N:ℝ) ∧ k ≤ N then
    ENNReal.ofReal (((N:ℝ)+T)^8) else 0)) =
      ENNReal.ofReal (if 8*T < (N:ℝ) then ((N:ℝ)+T)^8*((N:ℝ)+1) else 0)
  rw [tsum_eq_sum (s := Finset.range (N+1))]
  · by_cases h : 8*T < (N:ℝ)
    · rw [if_pos h,ENNReal.ofReal_mul (by positivity)]
      have he (k : ℕ) (hk : k ∈ Finset.range (N+1)) :
          (if 8*T < (N:ℝ) ∧ k ≤ N then ENNReal.ofReal (((N:ℝ)+T)^8) else 0) =
            ENNReal.ofReal (((N:ℝ)+T)^8) :=
        if_pos ⟨h,by have := Finset.mem_range.mp hk; omega⟩
      rw [Finset.sum_congr rfl he]
      simp [nsmul_eq_mul,ENNReal.ofReal_add,Nat.cast_nonneg,mul_comm]
    · simp [h]
  · intro k hk
    have hnk : ¬k ≤ N := by
      intro h
      exact hk (Finset.mem_range.mpr (by omega))
    simp [hnk]

/-- Exact actual-clock integral of the tail weight, bounded by the scalar
Poisson estimate above. -/
theorem exists_uniform_largeCountWeight_lintegral :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ≥ (0:ℝ),
      (∫⁻ g, ∑' k, largeCountWeight T k g ∂rateTwoGapLaw) ≤ ENNReal.ofReal K := by
  obtain ⟨K,hK,hbound⟩ := exists_uniform_largeCount_integral
  refine ⟨K,hK,fun T hT => ?_⟩
  let F : ℕ → ℝ := fun n =>
    if 8*T < (n:ℝ) then ((n:ℝ)+T)^8*((n:ℝ)+1) else 0
  have hF (n : ℕ) : 0 ≤ F n := by dsimp [F]; split_ifs <;> positivity
  have h := hbound T hT
  let t : ℝ≥0 := ⟨T,hT⟩
  have he : (fun g : RateTwoClockSpace => (realizedJumpClock g).count T) =
      fun g => ClockBridge.realizedCount g t := by
    funext g
    have ht : t = Real.toNNReal T := by
      apply NNReal.eq
      change T = (Real.toNNReal T : ℝ)
      exact (Real.coe_toNNReal T hT).symm
    have h := ClockBridge.realizedRealCount_eq_toNNReal g T
    dsimp only [ClockBridge.realizedRealCount] at h
    exact h.trans (congrArg (ClockBridge.realizedCount g) ht.symm)
  have he' (g : RateTwoClockSpace) : (realizedJumpClock g).count T =
      ClockBridge.realizedCount g t := congrFun he g
  simp_rw [tsum_largeCountWeight]
  change (∫⁻ g, ENNReal.ofReal (F ((realizedJumpClock g).count T)) ∂rateTwoGapLaw) ≤ _
  simp_rw [he']
  have hm := lintegral_map (μ := rateTwoGapLaw)
    (f := fun n => ENNReal.ofReal (F n)) (measurable_of_countable _)
      (ContinuousNaturalFiltration.measurable_realizedCount t)
  rw [(ClockBridge.hasLaw_realizedCount t).map_eq] at hm
  rw [← hm]
  have hr : (2:ℝ≥0)*t = clockRate T hT := by
    apply NNReal.eq
    change (2:ℝ)*T = 2*T
    rfl
  rw [hr,← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ hF)]
  exact ENNReal.ofReal_le_ofReal h.2


/-- Evaluation of the recursive dyadic bound commutes with holding the
initial augmented environment fixed. -/
theorem blockBound_joint_eq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (start : Lattice)
    (q : (Environment × GridOffset U) × QuenchedSpace) (n : ℕ) :
    ∀ l, blockBound (fun k (q : (Environment × GridOffset U) × QuenchedSpace) =>
      qfbRawCompletedProcess V q.1 start k q.2) l n q =
        blockBound (qfbRawCompletedProcess V q.1 start) l n q.2 := by
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    simp only [blockBound,ih]

/-- A single measurable nonnegative random variable controls the eighth
power of the actual forward residual simultaneously at every time in [0,T].
The third term is supported only on the large-count event. -/
def forwardMaxMajorant {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (start : Lattice)
    (T : ℝ) (n : ℕ) (q : (Environment × GridOffset U) × QuenchedSpace) : ℝ≥0∞ :=
  6 * ENNReal.ofReal ((blockBound
    (fun k (q : (Environment × GridOffset U) × QuenchedSpace) =>
      qfbRawCompletedProcess V q.1 start k q.2) 0 n q)^8) +
  390625 * (∑ k ∈ Finset.range (2^n+1), ENNReal.ofReal
    ((q.2.1 k)^8*currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)^8)) +
  ∑' k, largeCountWeight T k q.2.1 * ENNReal.ofReal
    (currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)^8)

theorem measurable_forwardMaxMajorant {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ) (n : ℕ) :
    Measurable (forwardMaxMajorant V start T n) := by
  have hs (k : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)) :=
    (measurable_currentBudget V hV).comp
      ((measurable_tiledSkeletonState_uncurry U start k).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hgap (k : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      q.2.1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hd := (measurable_blockBound _
    (measurable_rawCompletedProcess_joint V hV start) n 0).pow_const 8
  unfold forwardMaxMajorant
  exact ((hd.ennreal_ofReal.const_mul 6).add
    ((Finset.measurable_sum _ fun k _ =>
      (((hgap k).pow_const 8).mul ((hs k).pow_const 8)).ennreal_ofReal).const_mul 390625)).add
      (Measurable.tsum fun k => ((measurable_largeCountWeight T k).comp
        (measurable_fst.comp measurable_snd)).mul ((hs k).pow_const 8).ennreal_ofReal)

theorem forwardResidual_eight_le_forwardMaxMajorant {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (start : Lattice)
    (q : (Environment × GridOffset U) × QuenchedSpace)
    (hg : GoodRateTwoGaps q.2.1) (n : ℕ) {T t : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hn : 8*T ≤ (2:ℝ)^n) :

    ENNReal.ofReal ((qfbForwardResidual U V q.1 start t q.2)^8) ≤
      forwardMaxMajorant V start T n q := by
  let N := (realizedJumpClock q.2.1).count T
  let B := fun k => currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)
  by_cases hN : N ≤ 2^n
  · have h := forwardResidual_eight_le_dyadic_and_holdingSum V q.1 start q.2 hg
      n ht htT hN
    have hsum : (∑ k ∈ Finset.range (N+1), (q.2.1 k)^8*(B k)^8) ≤
        ∑ k ∈ Finset.range (2^n+1), (q.2.1 k)^8*(B k)^8 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (Nat.succ_le_succ hN)
      · intro k hk hnot
        positivity
    have hh := h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤390625)) _)
    apply (ENNReal.ofReal_le_ofReal hh).trans
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤390625),
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    unfold forwardMaxMajorant
    rw [blockBound_joint_eq V start q n 0]
    norm_num only [ENNReal.ofReal_ofNat]
    exact le_add_of_nonneg_right zero_le
  · have hN' : 8*T < (N:ℝ) := by
      apply lt_of_le_of_lt hn
      exact_mod_cast (lt_of_not_ge hN)
    have h := forwardResidual_eight_le_countBudgetSum V q.1 start q.2 hg ht htT
    have htail : ENNReal.ofReal (((N:ℝ)+T)^8 *
        ∑ k ∈ Finset.range (N+1), (B k)^8) =
        ∑' k, largeCountWeight T k q.2.1 * ENNReal.ofReal ((B k)^8) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),Finset.mul_sum]
      rw [tsum_eq_sum (s := Finset.range (N+1))]
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ N := by have := Finset.mem_range.mp hk; omega
        simp only [largeCountWeight]
        rw [if_pos (show 8*T < ((realizedJumpClock q.2.1).count T : ℝ) ∧
          k ≤ (realizedJumpClock q.2.1).count T from ⟨hN',hk'⟩)]
      · intro k hk
        have hk' : ¬k ≤ N := by intro hh; exact hk (Finset.mem_range.mpr (by omega))
        simp [largeCountWeight,show ¬k ≤ (realizedJumpClock q.2.1).count T from hk']
    apply (ENNReal.ofReal_le_ofReal h).trans
    change ENNReal.ofReal (((N:ℝ)+T)^8 *
        ∑ k ∈ Finset.range (N+1), (B k)^8) ≤ _
    rw [htail]
    exact le_add_of_nonneg_left zero_le


/-- A dyadic integer within a factor two of the deterministic time cutoff. -/
theorem exists_dyadic_count_cutoff (T : ℝ) (hT : 1 ≤ T) :
    ∃ n : ℕ, 8*T ≤ (2:ℝ)^n ∧ (2:ℝ)^n ≤ 16*T := by
  have hle (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [show 0 ≤ (n:ℝ) by positivity]
  obtain ⟨j,hj⟩ := exists_nat_gt (8*T)
  have hex : ∃ n : ℕ, 8*T ≤ (2:ℝ)^n :=
    ⟨j,by linarith [hle j]⟩
  let n := Nat.find hex
  have hn : 8*T ≤ (2:ℝ)^n := Nat.find_spec hex
  refine ⟨n,hn,?_⟩
  cases he : n with
  | zero => simp only [pow_zero]; linarith
  | succ k =>
    have hk : (2:ℝ)^k < 8*T := by
      apply lt_of_not_ge
      intro h
      have hmin := Nat.find_min' hex h
      change n ≤ k at hmin
      omega
    rw [pow_succ]
    linarith

/-- Integrate the common maximal majorant on the original annealed law.
All three terms have finite expectation. The estimate is uniform in
the bounded-current cap, which is used only for integrability. -/
theorem exists_integral_forwardMaxMajorant_le
    (D : StationaryModel) (U : Rect) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i)) (B : ℝ)
      (_hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ),
      1 ≤ T → ∃ n : ℕ, 8*T ≤ (2:ℝ)^n ∧
        (∫⁻ q, forwardMaxMajorant V start T n q
          ∂tiledAugmentedQuenchedLaw D U start) ≤
        ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨K,hK,htail⟩ := exists_uniform_largeCountWeight_lintegral
  let d : ℝ := (Nat.factorial 8:ℝ)/(2:ℝ)^8
  let A : ℝ := 100000*4294967296*gapWeightMoment
  let C : ℝ := 6*A*16^4+390625*17*d+K
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hA : 0 ≤ A := by dsimp [A]; exact mul_nonneg (by norm_num) gapWeightMoment_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro V _hV B _hB start T hT
  obtain ⟨n,hn,hn'⟩ := exists_dyadic_count_cutoff T hT
  refine ⟨n,hn,?_⟩
  let μ := tiledAugmentedQuenchedLaw D U start
  let b : ℝ := ∫ a, currentBudget V a^8 ∂jointLaw D U
  have hb : 0 ≤ b := integral_nonneg (fun a => by positivity)
  let M := fun k (q : (Environment × GridOffset U) × QuenchedSpace) =>
    qfbRawCompletedProcess V q.1 start k q.2
  let F := fun q => ENNReal.ofReal (blockBound M 0 n q^8)
  let G := fun q : (Environment × GridOffset U) × QuenchedSpace =>
    ∑ k ∈ Finset.range (2^n+1), ENNReal.ofReal
      ((q.2.1 k)^8*currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)^8)
  let H := fun q : (Environment × GridOffset U) × QuenchedSpace =>
    ∑' k, largeCountWeight T k q.2.1 * ENNReal.ofReal
      (currentBudget V (tiledSkeletonState U q.1 start q.2.2 k)^8)
  have hFm : Measurable F := ((measurable_blockBound M
    (measurable_rawCompletedProcess_joint V _hV start) n 0).pow_const 8).ennreal_ofReal
  have hGm : Measurable G := by
    unfold G
    apply Finset.measurable_sum
    intro k hk
    have hs := (measurable_tiledSkeletonState_uncurry U start k).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
        Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace => (q.1,q.2.2)))
    exact ((((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).pow_const 8).mul
      (((measurable_currentBudget V _hV).comp hs).pow_const 8)).ennreal_ofReal
  have hblock := integral_rawCompleted_blockBound_eight_annealed D U V _hV _hB start n 0
  have hF : (∫⁻ q, F q ∂μ) ≤ ENNReal.ofReal (A*(16*T)^4*b) := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal hblock.1 (ae_of_all _ fun q => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := hblock.2
    change (∫ q, blockBound M 0 n q^8 ∂μ) ≤
      100000*(4294967296*(gapWeightMoment*b))*(2:ℝ)^(4*n) at h
    have hp : (2:ℝ)^(4*n) ≤ (16*T)^4 := by
      rw [Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hn' 4
    calc
      _ ≤ A*b*(2:ℝ)^(4*n) := by
        dsimp [A]
        ring_nf at h ⊢
        exact h
      _ ≤ A*b*(16*T)^4 := mul_le_mul_of_nonneg_left hp (mul_nonneg hA hb)
      _ = _ := by ring
  have hG : (∫⁻ q, G q ∂μ) ≤ ENNReal.ofReal (17*T*d*b) := by
    unfold G
    rw [lintegral_holdingSum_eight D U V _hV _hB start (2^n+1)]
    change ((2^n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal d*ENNReal.ofReal b ≤ _
    have hnum : ((2^n+1:ℕ):ℝ) ≤ 17*T := by
      push_cast
      linarith
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnum hd) hb)
  have hH : (∫⁻ q, H q ∂μ) ≤ ENNReal.ofReal (K*b) := by
    unfold H
    rw [lintegral_tsum_clockWeight_mul_budget_eight D U V _hV _hB start
      (largeCountWeight T) (measurable_largeCountWeight T),
      ENNReal.ofReal_mul hK]
    exact mul_le_mul_left (htail T (by linarith)) _
  change (∫⁻ q, 6*F q+390625*G q+H q ∂μ) ≤ _
  calc
    _ = (∫⁻ q, 6*F q+390625*G q ∂μ) + ∫⁻ q, H q ∂μ :=
      lintegral_add_left ((hFm.const_mul 6).add (hGm.const_mul 390625)) _
    _ = 6*(∫⁻ q, F q ∂μ) + 390625*(∫⁻ q, G q ∂μ) + ∫⁻ q, H q ∂μ := by
      rw [lintegral_add_left (hFm.const_mul 6),
        lintegral_const_mul _ hFm,lintegral_const_mul _ hGm]
    _ ≤ 6*ENNReal.ofReal (A*(16*T)^4*b) +
        390625*ENNReal.ofReal (17*T*d*b) + ENNReal.ofReal (K*b) := by
      gcongr
    _ = ENNReal.ofReal (6*(A*(16*T)^4*b)+390625*(17*T*d*b)+K*b) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤390625)]
      norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hT4 : T ≤ T^4 := by
        simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ 4)
      have hT4' : 1 ≤ T^4 := hT.trans hT4
      change _ ≤ C*T^4*b
      dsimp [C]
      nlinarith only [mul_le_mul_of_nonneg_right hT4
        (show 0 ≤ 390625*17*d*b by positivity),
        mul_le_mul_of_nonneg_right hT4' (mul_nonneg hK hb)]

/-- Bounded real currents: the eighth moment of the forward path supremum
on the actual augmented law, with the required fourth power in time.
The extended integral also bounds every measurable version of the maximum. -/
theorem exists_forward_path_eighth_moment_le
    (D : StationaryModel) (U : Rect) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i)) (B : ℝ)
      (_hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ),
      1 ≤ T →
      (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal
          ((qfbForwardResidual U V q.1 start t.1 q.2)^8)
        ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C,hC,hbound⟩ := exists_integral_forwardMaxMajorant_le D U
  refine ⟨C,hC,?_⟩
  intro V _hV B _hB start T hT
  obtain ⟨n,hn,hi⟩ := hbound V _hV B _hB start T hT
  refine (lintegral_mono_ae ?_).trans hi
  filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
  apply iSup_le
  intro t
  exact forwardResidual_eight_le_forwardMaxMajorant V start q hg n t.2.1 t.2.2 hn


open SquareIce.PoissonRestart

/-- The eighth-power terminal residual on each positive-count stratum
uses the exact same measurable reversal as the audited square identity.
No conditional martingale estimate on the count stratum is asserted. -/
theorem lintegral_restrict_qfbBackwardResidual_eight_eq_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (start : Lattice) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 8)
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
      ENNReal.ofReal ((qfbAdjointResidual U V a 0 T z) ^ 8)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((qfbAdjointResidualOnPrefix U V T w) ^ 8)
  have hH : Measurable H := ENNReal.measurable_ofReal.comp
    ((measurable_qfbAdjointResidualOnPrefix U V _hV T).pow_const 8)
  calc
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
        H (qfbFiniteClockPathChoiceData U a 0 k z)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_restrict_original_eq_adjoint_of_pointwise D U start k T
        (fun q => ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 8)) H hH
      intro q hg hcount
      dsimp only [H]
      rw [qfbBackwardResidual_eq_adjointResidualOnPrefix_of_count_eq_succ
        U V q.1 start q.2 hg hT hcount]
      unfold qfbAdjointResidualOnPrefix qfbFinitePathChoiceMark
      rw [qfbFiniteStatePath_reverse]
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_restrict_adjoint_onPrefix_eq_of_pointwise U a 0 k T
        (fun z => ENNReal.ofReal ((qfbAdjointResidual U V a 0 T z) ^ 8)) H
      intro z hg hcount
      rw [qfbAdjointResidual_eq_onPrefix_of_count_eq_succ U V a 0 z hg hT hcount]


/-- A reversed cumulative increment is a difference of two values of the
adjoint cumulative process. This is the deterministic estimate needed for
passing from the terminal reversal to a path maximum. -/
theorem reversed_difference_eight_le (x y M : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    (x-y)^8 ≤ 256*M^8 := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  have h : ‖x-y‖ ≤ 2*M := by
    calc
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ M+M := add_le_add hx hy
      _ = _ := by ring
  have hp := pow_le_pow_left₀ (norm_nonneg (x-y)) h 8
  rw [Real.norm_eq_abs,abs_pow_eight] at hp
  calc
    _ ≤ (2*M)^8 := hp
    _ = _ := by ring


/-- Partial compensated sum at an arrival and at the end of its holding
interval. The latter is the value before the next jump, or at the final
horizon for the last state. The array J already includes the jump sign. -/
def finiteArrival {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ)
    (i : Fin (N+1)) : ℝ :=
  (∑ j : Fin N, if j.val < i.val then J j else 0) -
    ∑ j : Fin (N+1), if j.val < i.val then D j else 0

def finiteDeparture {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ)
    (i : Fin (N+1)) : ℝ :=
  (∑ j : Fin N, if j.val < i.val then J j else 0) -
    ∑ j : Fin (N+1), if j.val ≤ i.val then D j else 0

theorem finiteDeparture_eq_arrival_sub {N : ℕ} (J : Fin N → ℝ)
    (D : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    finiteDeparture J D i = finiteArrival J D i - D i := by
  have he : (∑ j : Fin (N+1), if j.val ≤ i.val then D j else 0) =
      (∑ j : Fin (N+1), if j.val < i.val then D j else 0) + D i := by
    have hs : (∑ j : Fin (N+1), if j = i then D j else 0) = D i := by simp
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
      by_cases hlt : j.val < i.val
      · simp [hlt,hlt.le,hji]
      · have hn : ¬j.val ≤ i.val := by omega
        simp [hlt,hn,hji]
  unfold finiteDeparture finiteArrival
  rw [he]
  ring

theorem finiteDeparture_last {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ) :
    finiteDeparture J D (Fin.last N) = (∑ j, J j) - ∑ j, D j := by
  unfold finiteDeparture
  simp only [Fin.val_last]
  simp_rw [if_pos (Fin.isLt _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact if_pos (by omega)

theorem finite_jump_prefix_reverse_sum {N : ℕ} (J : Fin N → ℝ)
    (i : Fin (N+1)) :
    (∑ j : Fin N, if j.val < i.val then J j else 0) +
      (∑ j : Fin N, if j.val < i.rev.val then J j.rev else 0) =
      ∑ j : Fin N, J j.rev := by
  have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))
    (fun j : Fin N => if j.val < i.val then J j else 0)
  rw [← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro (j : Fin N) hj
  change (if j.rev.val < i.val then J j.rev else 0) +
    (if j.val < i.rev.val then J j.rev else 0) = J j.rev
  have hji : j.rev.val < i.val ↔ ¬j.val < i.rev.val := by
    simp only [Fin.val_rev]
    omega
  by_cases hj' : j.val < i.rev.val
  · have hn : ¬j.rev.val < i.val := fun h => (hji.mp h) hj'
    rw [if_neg hn,if_pos hj',zero_add]
  · rw [if_pos (hji.mpr hj'),if_neg hj',add_zero]

theorem finite_holding_prefix_reverse_sum {N : ℕ} (D : Fin (N+1) → ℝ)
    (i : Fin (N+1)) :
    (∑ j : Fin (N+1), if j.val < i.val then D j else 0) +
      (∑ j : Fin (N+1), if j.val ≤ i.rev.val then D j.rev else 0) =
      ∑ j : Fin (N+1), D j.rev := by
  have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (N+1)))
    (fun j : Fin (N+1) => if j.val < i.val then D j else 0)
  rw [← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro (j : Fin (N+1)) hj
  change (if j.rev.val < i.val then D j.rev else 0) +
    (if j.val ≤ i.rev.val then D j.rev else 0) = D j.rev
  have hji : j.rev.val < i.val ↔ ¬j.val ≤ i.rev.val := by
    simp only [Fin.val_rev]
    omega
  by_cases hj' : j.val ≤ i.rev.val
  · have hn : ¬j.rev.val < i.val := fun h => (hji.mp h) hj'
    rw [if_neg hn,if_pos hj',zero_add]
  · rw [if_pos (hji.mpr hj'),if_neg hj',add_zero]

theorem finite_holding_prefix_reverse_sum' {N : ℕ} (D : Fin (N+1) → ℝ)
    (i : Fin (N+1)) :
    (∑ j : Fin (N+1), if j.val ≤ i.val then D j else 0) +
      (∑ j : Fin (N+1), if j.val < i.rev.val then D j.rev else 0) =
      ∑ j : Fin (N+1), D j.rev := by
  have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (N+1)))
    (fun j : Fin (N+1) => if j.val ≤ i.val then D j else 0)
  rw [← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro (j : Fin (N+1)) hj
  change (if j.rev.val ≤ i.val then D j.rev else 0) +
    (if j.val < i.rev.val then D j.rev else 0) = D j.rev
  have hji : j.rev.val ≤ i.val ↔ ¬j.val < i.rev.val := by
    simp only [Fin.val_rev]
    omega
  by_cases hj' : j.val < i.rev.val
  · have hn : ¬j.rev.val ≤ i.val := fun h => (hji.mp h) hj'
    rw [if_neg hn,if_pos hj',zero_add]
  · rw [if_pos (hji.mpr hj'),if_neg hj',add_zero]

/-- Under simultaneous reversal, each original arrival equals the
terminal reversed sum minus a reversed departure, and conversely. -/
theorem finiteArrival_reverse {N : ℕ} (J : Fin N → ℝ)
    (D : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    finiteArrival J D i =
      finiteDeparture (J ∘ Fin.rev) (D ∘ Fin.rev) (Fin.last N) -
        finiteDeparture (J ∘ Fin.rev) (D ∘ Fin.rev) i.rev := by
  rw [finiteDeparture_last]
  unfold finiteArrival finiteDeparture
  simp only [Function.comp_apply]
  have hJ := finite_jump_prefix_reverse_sum J i
  have hD := finite_holding_prefix_reverse_sum D i
  linear_combination hJ-hD

theorem finiteDeparture_reverse {N : ℕ} (J : Fin N → ℝ)
    (D : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    finiteDeparture J D i =
      finiteDeparture (J ∘ Fin.rev) (D ∘ Fin.rev) (Fin.last N) -
        finiteArrival (J ∘ Fin.rev) (D ∘ Fin.rev) i.rev := by
  rw [finiteDeparture_last]
  unfold finiteArrival finiteDeparture
  simp only [Function.comp_apply]
  have hJ := finite_jump_prefix_reverse_sum J i
  have hD := finite_holding_prefix_reverse_sum' D i
  linear_combination hJ-hD

/-- An extended-real finite maximum. Its definition does not require a
choice of representatives at discontinuity times. -/
def finiteEndpointMoment {N : ℕ} (J : Fin N → ℝ) (D : Fin (N+1) → ℝ) : ℝ≥0∞ :=
  ⨆ i : Fin (N+1), max (ENNReal.ofReal ((finiteArrival J D i)^8))
    (ENNReal.ofReal ((finiteDeparture J D i)^8))

theorem measurable_finiteEndpointMoment {α : Type*} [MeasurableSpace α] {N : ℕ}
    (J : α → Fin N → ℝ) (D : α → Fin (N+1) → ℝ)
    (hJ : ∀ i, Measurable (fun a => J a i))
    (hD : ∀ i, Measurable (fun a => D a i)) :
    Measurable (fun a => finiteEndpointMoment (J a) (D a)) := by
  unfold finiteEndpointMoment
  apply Measurable.iSup
  intro i
  apply Measurable.max
  · apply Measurable.ennreal_ofReal
    apply Measurable.pow_const
    unfold finiteArrival
    apply Measurable.sub <;> apply Finset.measurable_sum <;> intro j hj
    · by_cases h : j.val < i.val
      · simpa [h] using hJ j
      · simp [h]
    · by_cases h : j.val < i.val
      · simpa [h] using hD j
      · simp [h]
  · apply Measurable.ennreal_ofReal
    apply Measurable.pow_const
    unfold finiteDeparture
    apply Measurable.sub <;> apply Finset.measurable_sum <;> intro j hj
    · by_cases h : j.val < i.val
      · simpa [h] using hJ j
      · simp [h]
    · by_cases h : j.val ≤ i.val
      · simpa [h] using hD j
      · simp [h]

/-- All endpoint moments of the original path are dominated by a fixed
constant times the corresponding reversed maximum. -/
theorem finiteEndpointMoment_reverse_le {N : ℕ} (J : Fin N → ℝ)
    (D : Fin (N+1) → ℝ) :
    finiteEndpointMoment J D ≤ 781250 *
      finiteEndpointMoment (J ∘ Fin.rev) (D ∘ Fin.rev) := by
  let J' := J ∘ Fin.rev
  let D' := D ∘ Fin.rev
  let M := finiteEndpointMoment J' D'
  have hA (i : Fin (N+1)) : ENNReal.ofReal ((finiteArrival J' D' i)^8) ≤ M := by
    exact (le_max_left _ _).trans (le_iSup (fun j : Fin (N+1) =>
      max (ENNReal.ofReal ((finiteArrival J' D' j)^8))
        (ENNReal.ofReal ((finiteDeparture J' D' j)^8))) i)
  have _hB (i : Fin (N+1)) : ENNReal.ofReal ((finiteDeparture J' D' i)^8) ≤ M := by
    exact (le_max_right _ _).trans (le_iSup (fun j : Fin (N+1) =>
      max (ENNReal.ofReal ((finiteArrival J' D' j)^8))
        (ENNReal.ofReal ((finiteDeparture J' D' j)^8))) i)
  have hdiff (x y : ℝ) (hx : ENNReal.ofReal (x^8) ≤ M)
      (hy : ENNReal.ofReal (y^8) ≤ M) :
      ENNReal.ofReal ((x-y)^8) ≤ 781250 * M := by
    have hp := pow_le_pow_left₀ (norm_nonneg (x-y)) (norm_sub_le x y) 8
    have h := hp.trans (add_pow_eight_le ‖x‖ ‖y‖ (norm_nonneg _) (norm_nonneg _))
    simp only [Real.norm_eq_abs,abs_pow_eight] at h
    apply (ENNReal.ofReal_le_ofReal h).trans
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 390625)]
    norm_num only [ENNReal.ofReal_ofNat]
    calc
      _ ≤ 6*M + 390625*M := add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _)
      _ = (6+390625)*M := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_left (by norm_num) _
  unfold finiteEndpointMoment
  apply iSup_le
  intro i
  apply max_le
  · rw [finiteArrival_reverse]
    exact hdiff _ _ (_hB (Fin.last N)) (_hB i.rev)
  · rw [finiteDeparture_reverse]
    exact hdiff _ _ (_hB (Fin.last N)) (hA i.rev)


/-- The finite sums in the endpoint expressions reduce to the genuine
natural-number skeleton prefix. -/
theorem sum_fin_lt_eq_sum_range (f : ℕ → ℝ) (N j : ℕ) (hj : j ≤ N) :
    (∑ i : Fin N, if i.val < j then f i.val else 0) =
      ∑ i ∈ Finset.range j, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < j then f i else 0) N,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

/-- The same algebraic expression covers both signs of the compensated
current on a finite time interval. -/
def signedResidual {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (s : ℝ) (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (t : ℝ) (z : QuenchedSpace) : ℝ :=
  s * qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count t) z.2 -
    qfbCurrentOccupation U Φ a start t z

def finitePathJumps {U : Rect} {N : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Z : Fin (N+1) → Environment × GridOffset U) (E : Fin N → Choice) :
    Fin N → ℝ := fun i => s*qfbSignedJump V (Z i.castSucc) (E i)

def finitePathDrifts {U : Rect} {N : ℕ}
    (Φ : Environment × GridOffset U → ℝ)
    (Z : Fin (N+1) → Environment × GridOffset U) (d : Fin (N+1) → ℝ) :
    Fin (N+1) → ℝ := fun i => d i * Φ (Z i)

theorem measurable_finitePathEndpointMoment {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ) (T : ℝ) :
    Measurable (fun w : ClockPrefix k × ((Fin (k+2) → Environment × GridOffset U) ×
        (Fin (k+1) → Choice)) =>
      finiteEndpointMoment (finitePathJumps V s w.2.1 w.2.2)
        (finitePathDrifts Φ w.2.1 (clippedHoldingTimes T w.1))) := by
  apply measurable_finiteEndpointMoment
  · intro i
    unfold finitePathJumps
    apply Measurable.const_mul
    have hm : Measurable (fun w : ClockPrefix k × ((Fin (k+2) →
        Environment × GridOffset U) × (Fin (k+1) → Choice)) =>
        (w.2.1 i.castSucc,w.2.2 i)) :=
      ((measurable_pi_apply i.castSucc).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact (measurable_qfbSignedJump_uncurried V _hV).comp hm
  · intro i
    unfold finitePathDrifts
    exact ((measurable_clippedHoldingTimes_apply T i).comp measurable_fst).mul
      (hΦ.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

/-- All holding intervals, including the terminal clipped interval, have
the exact physical length needed for the endpoint formula. -/
theorem clippedHoldingTimes_eq_actual_duration {k : ℕ}
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (T : ℝ)
    (i : Fin (k+2)) :
    clippedHoldingTimes T (rateTwoClockPrefix k z.1) i =
      if i.val < k+1 then (realizedJumpClock z.1).holdingTime i.val
      else T-(realizedJumpClock z.1).holdingStart (k+1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [clippedHoldingTimes,Fin.snoc_last,Fin.val_last,lt_self_iff_false,
      if_false]
    rw [holdingStart_eq_gapSum z hg (k+1),rateTwoClockPrefix,
      Fin.sum_univ_eq_sum_range]
  · simp only [clippedHoldingTimes,Fin.snoc_castSucc,rateTwoClockPrefix,
      Fin.val_castSucc,j.isLt,if_true]
    rw [realizedJumpClock_of_good z.1 hg]
    exact (DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg j.val).symm

theorem finiteArrival_actual_prefix {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (T : ℝ)
    (i : Fin (k+2)) :
    finiteArrival
      (finitePathJumps V s (qfbFiniteStatePath U a start z.2 (k+1))
        (fun j => z.2 j.val))
      (finitePathDrifts Φ (qfbFiniteStatePath U a start z.2 (k+1))
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1))) i =
      s*qfbSignedJumpSum U V a start i.val z.2 -
        ∑ j ∈ Finset.range i.val, (realizedJumpClock z.1).holdingTime j *
          Φ (tiledSkeletonState U a start z.2 j) := by
  have hi : i.val ≤ k+1 := by omega
  unfold finiteArrival finitePathJumps finitePathDrifts
  have hD : (∑ j : Fin (k+2), if j.val < i.val then
        clippedHoldingTimes T (rateTwoClockPrefix k z.1) j *
          Φ (qfbFiniteStatePath U a start z.2 (k+1) j) else 0) =
      ∑ j : Fin (k+2), if j.val < i.val then
        (realizedJumpClock z.1).holdingTime j.val *
          Φ (tiledSkeletonState U a start z.2 j.val) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j.val < i.val
    · rw [if_pos hji,if_pos hji,clippedHoldingTimes_eq_actual_duration z hg,
        if_pos (hji.trans_le hi)]
      rfl
    · simp [hji]
  rw [hD,sum_fin_lt_eq_sum_range
    (fun j => (realizedJumpClock z.1).holdingTime j *
      Φ (tiledSkeletonState U a start z.2 j)) (k+2) i.val (by omega)]
  simp only [qfbFiniteStatePath,Fin.val_castSucc]
  rw [sum_fin_lt_eq_sum_range
    (fun j => s*qfbSignedJump V (tiledSkeletonState U a start z.2 j) (z.2 j))
    (k+1) i.val hi,← Finset.mul_sum]
  rfl

/-- A linear compensated segment is bounded by its two endpoint values.
No continuity of the jump process at a departure time is assumed. -/
theorem abs_linear_segment_le (A c d r : ℝ) (hr : 0 ≤ r) (hrd : r ≤ d) :
    |A-r*c| ≤ max |A| |A-d*c| := by
  have hA := le_max_left |A| |A-d*c|
  have _hB := le_max_right |A| |A-d*c|
  have ha := abs_le.mp hA
  have hb := abs_le.mp _hB
  apply abs_le.mpr
  rcases le_total 0 c with hc | hc
  · have h1 := mul_nonneg hr hc
    have h2 := mul_le_mul_of_nonneg_right hrd hc
    constructor <;> linarith
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hr hc
    have h2 := mul_le_mul_of_nonpos_right hrd hc
    constructor <;> linarith

/-- On every positive-count stratum, the finite endpoint maximum controls
the whole actual signed residual, including its unfinished interval. -/
theorem signedResidual_eight_le_finiteEndpointMoment {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) {T t : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hN : (realizedJumpClock z.1).count T = k+1) :
    ENNReal.ofReal ((signedResidual V s Φ a start t z)^8) ≤
      finiteEndpointMoment
        (finitePathJumps V s (qfbFiniteStatePath U a start z.2 (k+1))
          (fun j => z.2 j.val))
        (finitePathDrifts Φ (qfbFiniteStatePath U a start z.2 (k+1))
          (clippedHoldingTimes T (rateTwoClockPrefix k z.1))) := by
  let c := realizedJumpClock z.1
  have hj : c.count t ≤ k+1 := (c.monotone_count htT).trans (le_of_eq hN)
  let i : Fin (k+2) := ⟨c.count t,by omega⟩
  let Z := qfbFiniteStatePath U a start z.2 (k+1)
  let d := clippedHoldingTimes T (rateTwoClockPrefix k z.1)
  let J := finitePathJumps V s Z (fun j => z.2 j.val)
  let D := finitePathDrifts Φ Z d
  have hstart := SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation.holdingStart_count_le c ht
  have hrd : t-c.holdingStart i.val ≤ d i := by
    dsimp [d]
    rw [clippedHoldingTimes_eq_actual_duration z hg]
    split_ifs with h
    · unfold JumpClock.holdingTime
      exact sub_le_sub_right (c.lt_jumpTime_count t).le _
    · have he : i.val = k+1 := by dsimp [i] at *; omega
      rw [he]
      exact sub_le_sub_right htT _
  have hA := finiteArrival_actual_prefix V s Φ a start z hg T i
  have he : signedResidual V s Φ a start t z =
      finiteArrival J D i - (t-c.holdingStart i.val)*Φ (Z i) := by
    unfold signedResidual
    rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z ht]
    change _ = finiteArrival
      (finitePathJumps V s (qfbFiniteStatePath U a start z.2 (k+1))
        (fun j => z.2 j.val))
      (finitePathDrifts Φ (qfbFiniteStatePath U a start z.2 (k+1))
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1))) i - _
    rw [hA]
    simp only [i,Z,qfbFiniteStatePath,smul_eq_mul]
    ring
  have hb := abs_linear_segment_le (finiteArrival J D i) (Φ (Z i))
    (d i) (t-c.holdingStart i.val) (sub_nonneg.mpr hstart) hrd
  rw [← he,← show finiteDeparture J D i =
      finiteArrival J D i-d i*Φ (Z i) from finiteDeparture_eq_arrival_sub J D i] at hb
  have hp := pow_le_pow_left₀ (abs_nonneg _) hb 8
  rw [abs_pow_eight] at hp
  apply (ENNReal.ofReal_le_ofReal hp).trans
  rcases le_total |finiteArrival J D i| |finiteDeparture J D i| with h | h
  · rw [max_eq_right h,abs_pow_eight]
    exact (le_max_right _ _).trans (le_iSup (fun j : Fin (k+2) =>
      max (ENNReal.ofReal ((finiteArrival J D j)^8))
        (ENNReal.ofReal ((finiteDeparture J D j)^8))) i)
  · rw [max_eq_left h,abs_pow_eight]
    exact (le_max_left _ _).trans (le_iSup (fun j : Fin (k+2) =>
      max (ENNReal.ofReal ((finiteArrival J D j)^8))
        (ENNReal.ofReal ((finiteDeparture J D j)^8))) i)

/-- The reversed finite maximum uses exactly the adjoint signed jumps and
clipped durations on the canonical reversed data. -/
theorem finiteEndpointMoment_backward_le_reversed {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    (T : ℝ) (p : ClockPrefix k) :
    let Z := qfbFiniteStatePath U a start C (k+1)
    let E : Fin (k+1) → Choice := fun j => C j.val
    let R : Fin (k+1) → Choice := fun j => qfbReverseChoices (k+1) C j.val
    finiteEndpointMoment (finitePathJumps V (-1) Z E)
      (finitePathDrifts (qfbBackwardCompensator U V) Z (clippedHoldingTimes T p)) ≤
      781250 * finiteEndpointMoment (finitePathJumps V 1 (Z ∘ Fin.rev) R)
        (finitePathDrifts (qfbBackwardCompensator U V) (Z ∘ Fin.rev)
          (clippedHoldingTimes T (reverseClockPrefix T p))) := by
  dsimp only
  let Z := qfbFiniteStatePath U a start C (k+1)
  let E : Fin (k+1) → Choice := fun j => C j.val
  let R : Fin (k+1) → Choice := fun j => qfbReverseChoices (k+1) C j.val
  have hJ : finitePathJumps V 1 (Z ∘ Fin.rev) R =
      finitePathJumps V (-1) Z E ∘ Fin.rev := by
    funext j
    have hstep : Z j.castSucc.rev =
        jointTranslate U (spatialJump (C j.rev.val)) (Z j.rev.castSucc) := by
      rw [Fin.rev_castSucc]
      simpa only [Z,qfbFiniteStatePath,Fin.val_succ,Fin.val_castSucc] using
        tiledSkeletonState_succ_eq_jointTranslate U a start C j.rev.val
    have hR : R j = qfbFlipChoice (C j.rev.val) := by
      simp only [R,qfbReverseChoices,j.isLt,↓reduceIte,Fin.val_rev]
      congr 2
      omega
    unfold finitePathJumps
    rw [Function.comp_apply,Function.comp_apply,hR,hstep,
      qfbSignedJump_flip_at_forwardSucc]
    simp [E]
  have hD : finitePathDrifts (qfbBackwardCompensator U V) (Z ∘ Fin.rev)
      (clippedHoldingTimes T (reverseClockPrefix T p)) =
      finitePathDrifts (qfbBackwardCompensator U V) Z (clippedHoldingTimes T p) ∘ Fin.rev := by
    rw [clippedHoldingTimes_reverse]
    rfl
  change finiteEndpointMoment (finitePathJumps V (-1) Z E) _ ≤
    781250*finiteEndpointMoment (finitePathJumps V 1 (Z ∘ Fin.rev) R) _
  rw [hJ,hD]
  exact finiteEndpointMoment_reverse_le _ _


/-- A holding interval is tested at its initial point and its midpoint.
The terminal value before the next jump is twice the midpoint value minus
the initial value, including when the final clipped duration is zero. -/
theorem departure_eight_le_of_midpoint_bound (A B : ℝ) (M : ℝ≥0∞)
    (hA : ENNReal.ofReal (A^8) ≤ M)
    (_hB : ENNReal.ofReal (B^8) ≤ M) :
    ENNReal.ofReal ((2*B-A)^8) ≤ 400000*M := by
  have h := pow_le_pow_left₀ (norm_nonneg (2*B-A)) (norm_sub_le (2*B) A) 8
  have h' := h.trans (add_pow_eight_le ‖2*B‖ ‖A‖ (norm_nonneg _) (norm_nonneg _))
  simp only [Real.norm_eq_abs,abs_pow_eight,mul_pow] at h'
  apply (ENNReal.ofReal_le_ofReal h').trans
  have he : 6*((2:ℝ)^8*B^8)+390625*A^8 =
      1536*B^8+390625*A^8 := by ring
  rw [he,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1536),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 390625)]
  norm_num only [ENNReal.ofReal_ofNat]
  calc
    _ ≤ 1536*M+390625*M := add_le_add (mul_le_mul_right _hB _) (mul_le_mul_right hA _)
    _ = (1536+390625)*M := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_left (by norm_num) _

theorem count_holdingStart_eq (c : JumpClock) (n : ℕ) :
    c.count (c.holdingStart n) = n := by
  cases n with
  | zero => exact (c.count_eq_zero_iff 0).2 c.first_pos
  | succ n => exact c.count_jumpTime n

theorem holdingStart_le_of_le_count (c : JumpClock) {T : ℝ} (hT : 0 ≤ T)
    {j : ℕ} (hj : j ≤ c.count T) : c.holdingStart j ≤ T := by
  cases j with
  | zero => exact hT
  | succ n =>
    exact c.jumpTime_le_of_lt_count (by omega)

theorem holdingTime_pos (c : JumpClock) (j : ℕ) : 0 < c.holdingTime j := by
  cases j with
  | zero => simpa [JumpClock.holdingTime,JumpClock.holdingStart] using c.first_pos
  | succ n => exact sub_pos.mpr (c.strictMono (Nat.lt_succ_self n))

theorem count_eq_of_holdingStart_le_lt_jumpTime (c : JumpClock)
    (j : ℕ) (t : ℝ) (h₁ : c.holdingStart j ≤ t) (h₂ : t < c.jumpTime j) :
    c.count t = j := by
  cases j with
  | zero => exact (c.count_eq_zero_iff t).2 h₂
  | succ j => exact (c.count_eq_succ_iff t j).2 ⟨h₁,h₂⟩

/-- The finite maximum on an actual positive-count stratum is controlled
by the whole-path maximum. We avoid a separate proof of left-limit
measurability by evaluating at the midpoint of every occupied interval. -/
theorem finiteEndpointMoment_le_signedPathSup {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) {T : ℝ}
    (hT : 0 ≤ T) (hN : (realizedJumpClock z.1).count T = k+1) :
    finiteEndpointMoment
      (finitePathJumps V s (qfbFiniteStatePath U a start z.2 (k+1))
        (fun j => z.2 j.val))
      (finitePathDrifts Φ (qfbFiniteStatePath U a start z.2 (k+1))
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1))) ≤
      400000 * (⨆ t : Set.Icc (0:ℝ) T,
        ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8)) := by
  let c := realizedJumpClock z.1
  let Z := qfbFiniteStatePath U a start z.2 (k+1)
  let d := clippedHoldingTimes T (rateTwoClockPrefix k z.1)
  let J := finitePathJumps V s Z (fun j => z.2 j.val)
  let D := finitePathDrifts Φ Z d
  let M := ⨆ t : Set.Icc (0:ℝ) T,
    ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8)
  change finiteEndpointMoment J D ≤ 400000*M
  unfold finiteEndpointMoment
  apply iSup_le
  intro i
  have hi : i.val ≤ k+1 := by omega
  have hiN : i.val ≤ c.count T := by rw [hN]; exact hi
  let t₀ := c.holdingStart i.val
  let t₁ := t₀ + d i/2
  have ht₀ : 0 ≤ t₀ :=
    SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation.holdingStart_nonneg c _
  have ht₀T : t₀ ≤ T := holdingStart_le_of_le_count c hT hiN
  have hd₁ : 0 ≤ d i := by
    dsimp [d]
    rw [clippedHoldingTimes_eq_actual_duration z hg]
    split_ifs with h
    · exact (holdingTime_pos c _).le
    · have he : i = Fin.last (k+1) := Fin.ext (by simp only [Fin.val_last]; omega)
      subst i
      exact sub_nonneg.mpr ht₀T
  have hd₂ : d i ≤ c.holdingTime i.val := by
    dsimp [d]
    rw [clippedHoldingTimes_eq_actual_duration z hg]
    split_ifs with h
    · exact le_rfl
    · have he : i = Fin.last (k+1) := Fin.ext (by simp only [Fin.val_last]; omega)
      subst i
      rw [JumpClock.holdingTime]
      have hc := c.lt_jumpTime_count T
      rw [hN] at hc
      exact sub_le_sub_right hc.le _
  have ht₁T : t₁ ≤ T := by
    have hfull : t₀+d i ≤ T := by
      dsimp [d]
      rw [clippedHoldingTimes_eq_actual_duration z hg]
      split_ifs with h
      · have hlt : i.val < c.count T := by rw [hN]; exact h
        have hh := c.jumpTime_le_of_lt_count hlt
        unfold JumpClock.holdingTime
        dsimp [t₀]
        linarith
      · have he : i = Fin.last (k+1) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst i
        dsimp [t₀,c]
        ring_nf
        exact le_rfl
    dsimp [t₁]
    linarith
  have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; linarith
  have hc₀ : c.count t₀ = i.val := count_holdingStart_eq c _
  have hc₁ : c.count t₁ = i.val := by
    apply count_eq_of_holdingStart_le_lt_jumpTime c i.val t₁
    · dsimp [t₁,t₀]; linarith
    · have hp := holdingTime_pos c i.val
      change 0 < c.jumpTime i.val-c.holdingStart i.val at hp
      change d i ≤ c.jumpTime i.val-c.holdingStart i.val at hd₂
      dsimp [t₁,t₀]
      linarith
  have hA : finiteArrival J D i =
      s*qfbSignedJumpSum U V a start i.val z.2 -
        ∑ j ∈ Finset.range i.val, c.holdingTime j *
          Φ (tiledSkeletonState U a start z.2 j) :=
    finiteArrival_actual_prefix V s Φ a start z hg T i
  have he (t : ℝ) (ht : 0 ≤ t) (hc : c.count t = i.val) :
      signedResidual V s Φ a start t z =
      finiteArrival J D i-(t-t₀)*Φ (Z i) := by
    unfold signedResidual
    rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z ht]
    change s*qfbSignedJumpSum U V a start (c.count t) z.2 -
      ((∑ j ∈ Finset.range (c.count t), c.holdingTime j •
        Φ (tiledSkeletonState U a start z.2 j)) +
        (t-c.holdingStart (c.count t)) •
          Φ (tiledSkeletonState U a start z.2 (c.count t))) = _
    rw [hc,hA]
    simp only [smul_eq_mul,Z,qfbFiniteStatePath,t₀]
    ring
  have he₀ : signedResidual V s Φ a start t₀ z = finiteArrival J D i := by
    rw [he t₀ ht₀ hc₀,sub_self,zero_mul,sub_zero]
  have he₁ : signedResidual V s Φ a start t₁ z =
      finiteArrival J D i - d i/2*Φ (Z i) := by
    rw [he t₁ ht₁ hc₁]
    dsimp [t₁]
    ring
  have ha : ENNReal.ofReal ((finiteArrival J D i)^8) ≤ M := by
    rw [← he₀]
    exact le_iSup (fun t : Set.Icc (0:ℝ) T =>
      ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8))
      (⟨t₀,ht₀,ht₀T⟩ : Set.Icc (0:ℝ) T)
  have hb : ENNReal.ofReal ((signedResidual V s Φ a start t₁ z)^8) ≤ M :=
    le_iSup (fun t : Set.Icc (0:ℝ) T =>
      ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8))
      (⟨t₁,ht₁,ht₁T⟩ : Set.Icc (0:ℝ) T)
  have hdep : finiteDeparture J D i =
      2*signedResidual V s Φ a start t₁ z-finiteArrival J D i := by
    rw [finiteDeparture_eq_arrival_sub,he₁]
    unfold D finitePathDrifts
    ring
  apply max_le
  · exact ha.trans (by
      have h : 1 ≤ (400000:ℝ≥0∞) := by norm_num
      simpa only [one_mul] using mul_le_mul_left h M)
  · rw [hdep]
    exact departure_eight_le_of_midpoint_bound _ _ M ha hb


/-- Measurable endpoint observable on each count stratum. The case of no
jump is the initial-state drift over the whole time horizon. -/
def endpointAtCount {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (start : Lattice) (T : ℝ)
    (n : ℕ) (q : (Environment × GridOffset U) × QuenchedSpace) : ℝ≥0∞ :=
  match n with
  | 0 => ENNReal.ofReal ((T*Φ (jointTranslate U start q.1))^8)
  | k+1 =>
    let w := qfbFiniteClockPathChoiceData U q.1 start k q.2
    finiteEndpointMoment (finitePathJumps V s w.2.1 w.2.2)
      (finitePathDrifts Φ w.2.1 (clippedHoldingTimes T w.1))

def pathEndpointMoment {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (start : Lattice) (T : ℝ)
    (q : (Environment × GridOffset U) × QuenchedSpace) : ℝ≥0∞ :=
  ⨆ n : ℕ, if (realizedJumpClock q.2.1).count T = n then
    endpointAtCount V s Φ start T n q else 0

theorem pathEndpointMoment_eq_of_count {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (start : Lattice) (T : ℝ)
    (q : (Environment × GridOffset U) × QuenchedSpace) (n : ℕ)
    (hn : (realizedJumpClock q.2.1).count T = n) :
    pathEndpointMoment V s Φ start T q = endpointAtCount V s Φ start T n q := by
  unfold pathEndpointMoment
  rw [hn]
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases h : n=j
    · subst j
      simp
    · simp [h]
  · exact le_trans (by simp : endpointAtCount V s Φ start T n q ≤
      (if n=n then endpointAtCount V s Φ start T n q else 0))
      (le_iSup (fun j : ℕ => if n=j then endpointAtCount V s Φ start T j q else 0) n)

theorem measurable_endpointAtCount {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ)
    (start : Lattice) (T : ℝ) (n : ℕ) :
    Measurable (endpointAtCount V s Φ start T n) := by
  cases n with
  | zero =>
    exact ((hΦ.comp ((measurable_jointTranslate_uncurry U).comp
      (measurable_fst.prodMk measurable_const))).const_mul T |>.pow_const 8).ennreal_ofReal
  | succ k =>
    apply (measurable_finitePathEndpointMoment V _hV s Φ hΦ T).comp
    unfold qfbFiniteClockPathChoiceData qfbFinitePathChoiceMark
    exact ((measurable_rateTwoClockPrefix k).comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_qfbFiniteStatePath_joint U start (k+1)).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        (measurable_pi_lambda _ fun i =>
          (measurable_pi_apply i.val).comp (measurable_snd.comp measurable_snd)))

theorem measurable_pathEndpointMoment {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ)
    (start : Lattice) (T : ℝ) :
    Measurable (pathEndpointMoment V s Φ start T) := by
  unfold pathEndpointMoment
  apply Measurable.iSup
  intro n
  exact (measurable_endpointAtCount V _hV s Φ hΦ start T n).ite
    ((measurable_augmented_realizedCount U T) (measurableSet_singleton n))
    measurable_const

/-- The measurable endpoint observable dominates the actual path maximum. -/
theorem signedPathSup_le_pathEndpointMoment {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) {T : ℝ} (_hT : 0 ≤ T) :
    (⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8)) ≤
      pathEndpointMoment V s Φ start T (a,z) := by
  let c := realizedJumpClock z.1
  cases hn : c.count T with
  | zero =>
    rw [pathEndpointMoment_eq_of_count V s Φ start T (a,z) 0 hn]
    apply iSup_le
    intro t
    have ht : c.count t.val = 0 :=
      Nat.eq_zero_of_le_zero (by rw [← hn]; exact c.monotone_count t.2.2)
    have he : signedResidual V s Φ a start t.val z =
        -(t.val*Φ (jointTranslate U start a)) := by
      unfold signedResidual
      rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z t.2.1]
      change s*qfbSignedJumpSum U V a start (c.count t.val) z.2 - _ = _
      rw [ht]
      simp [qfbSignedJumpSum,JumpClock.holdingStart,tiledSkeletonState,smul_eq_mul]
    rw [he]
    simp only [Even.neg_pow (by decide : Even (8:ℕ))]
    unfold endpointAtCount
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.2.1 t.2.2 8) (by positivity)
  | succ k =>
    rw [pathEndpointMoment_eq_of_count V s Φ start T (a,z) (k+1) hn]
    apply iSup_le
    intro t
    exact signedResidual_eight_le_finiteEndpointMoment V s Φ a start z hg t.2.1 t.2.2 hn

theorem pathEndpointMoment_le_signedPathSup {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) {T : ℝ} (_hT : 0 ≤ T) :
    pathEndpointMoment V s Φ start T (a,z) ≤
      400000*(⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal
        ((signedResidual V s Φ a start t.val z)^8)) := by
  let c := realizedJumpClock z.1
  cases hn : c.count T with
  | zero =>
    rw [pathEndpointMoment_eq_of_count V s Φ start T (a,z) 0 hn]
    have he : signedResidual V s Φ a start T z =
        -(T*Φ (jointTranslate U start a)) := by
      unfold signedResidual
      rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z _hT]
      change s*qfbSignedJumpSum U V a start (c.count T) z.2 - _ = _
      rw [hn]
      simp [qfbSignedJumpSum,JumpClock.holdingStart,tiledSkeletonState,smul_eq_mul]
    have h := le_iSup (fun t : Set.Icc (0:ℝ) T =>
      ENNReal.ofReal ((signedResidual V s Φ a start t.val z)^8))
      ⟨T,_hT,le_rfl⟩
    rw [he] at h
    simp only [Even.neg_pow (by decide : Even (8:ℕ))] at h
    exact h.trans (by
      have h' : 1 ≤ (400000:ℝ≥0∞) := by norm_num
      simpa only [one_mul] using mul_le_mul_left h' _)
  | succ k =>
    rw [pathEndpointMoment_eq_of_count V s Φ start T (a,z) (k+1) hn]
    exact finiteEndpointMoment_le_signedPathSup V s Φ a start z hg _hT hn

/-- Positive-count transport of the whole endpoint maximum, not just the
terminal residual. The change of variables is the audited reversal law. -/
theorem lintegral_restrict_backwardEndpoint_le_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (k : ℕ) (T : ℝ) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k+1},
      pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T q
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    781250*(∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k+1},
      pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) := by
  let H : ClockPrefix k × ((Fin (k+2) → Environment × GridOffset U) ×
      (Fin (k+1) → Choice)) → ℝ≥0∞ := fun w =>
    finiteEndpointMoment (finitePathJumps V 1 w.2.1 w.2.2)
      (finitePathDrifts (qfbBackwardCompensator U V) w.2.1
        (clippedHoldingTimes T w.1))
  have hH : Measurable H := measurable_finitePathEndpointMoment V hV 1 _
    (measurable_qfbBackwardCompensator V hV) T
  let G : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    H (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
      ((qfbFiniteStatePath U q.1 start q.2.2 (k+1)) ∘ Fin.rev,
        fun j => qfbReverseChoices (k+1) q.2.2 j.val))
  have hG : Measurable G := by
    apply hH.comp
    exact ((continuous_reverseClockPrefix T).measurable.comp
      ((measurable_rateTwoClockPrefix k).comp (measurable_fst.comp measurable_snd))).prodMk
      (((measurable_qfbReverseFiniteStatePath U (k+1)).comp
        ((measurable_qfbFiniteStatePath_joint U start (k+1)).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_pi_lambda _ fun j => (measurable_pi_apply j.val).comp
          ((measurable_qfbReverseChoices (k+1)).comp (measurable_snd.comp measurable_snd))))
  let A : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count T = k+1}
  have hA : MeasurableSet A :=
    (measurable_augmented_realizedCount U T) (measurableSet_singleton (k+1))
  calc
    _ ≤ ∫⁻ q in A, 781250*G q ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with q hq
      rw [pathEndpointMoment_eq_of_count V (-1) (qfbBackwardCompensator U V)
        start T q (k+1) hq]
      exact finiteEndpointMoment_backward_le_reversed V q.1 start q.2.2 T
        (rateTwoClockPrefix k q.2.1)
    _ = 781250*(∫⁻ q in A, G q ∂tiledAugmentedQuenchedLaw D U start) :=
      lintegral_const_mul _ hG
    _ = _ := by
      rw [lintegral_restrict_original_eq_adjoint_of_pointwise D U start k T G H hH
        (fun q _ _ => rfl)]
      congr 1
      apply lintegral_congr
      intro a
      apply lintegral_restrict_adjoint_onPrefix_eq_of_pointwise U a 0 k T
        (fun z => pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)) H
      intro z hg hz
      rw [pathEndpointMoment_eq_of_count V 1 (qfbBackwardCompensator U V)
        0 T (a,z) (k+1) hz]
      rfl

/-- The zero-count transport is a state-only identity, with no artificial
jump inserted at the terminal horizon. -/
theorem lintegral_restrict_zero_backwardEndpoint_eq_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
      pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T q
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0},
      pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let F : (Environment × GridOffset U) → ℝ≥0∞ := fun a =>
    ENNReal.ofReal ((T*qfbBackwardCompensator U V a)^8)
  have hF : Measurable F :=
    ((measurable_qfbBackwardCompensator V hV).const_mul T |>.pow_const 8).ennreal_ofReal
  calc
    _ = ∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
        F (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem ((measurable_augmented_realizedCount U T)
        (measurableSet_singleton 0))] with q hq
      rw [pathEndpointMoment_eq_of_count V (-1) (qfbBackwardCompensator U V)
        start T q 0 hq]
      rfl
    _ = ∫⁻ a, ∫⁻ _z in {z | (realizedJumpClock z.1).count T = 0}, F a
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      lintegral_zeroCount_state_eq_adjoint D U start T F hF
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_quenched_realizedCount_eq T 0)] with z hz
      rw [pathEndpointMoment_eq_of_count V 1 (qfbBackwardCompensator U V) 0 T (a,z) 0 hz]
      simp [F,endpointAtCount]

/-- Countwise reversal reassembled on the original and adjoint laws. -/
theorem lintegral_backwardEndpoint_le_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ) :
    (∫⁻ q, pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T q
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    781250*(∫⁻ a, ∫⁻ z, pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) := by
  let F := pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T
  let G := fun a z => pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
  have hG : Measurable (Function.uncurry G) :=
    measurable_pathEndpointMoment V hV 1 _ (measurable_qfbBackwardCompensator V hV) 0 T
  change (∫⁻ q, F q ∂tiledAugmentedQuenchedLaw D U start) ≤
    781250*(∫⁻ a, ∫⁻ z, G a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U)
  rw [lintegral_eq_zeroCount_add_tsum_succCount _ _
    (measurable_augmented_realizedCount U T) F,
    lintegral_adjoint_fibres_eq_zeroCount_add_tsum_succCount (jointLaw D U) T G hG,
    mul_add,← ENNReal.tsum_mul_left]
  apply add_le_add
  · rw [show (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0}, F q
        ∂tiledAugmentedQuenchedLaw D U start) =
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, G a z
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U from
      lintegral_restrict_zero_backwardEndpoint_eq_adjoint D U V hV start T]
    have h : 1 ≤ (781250:ℝ≥0∞) := by norm_num
    simpa only [one_mul] using mul_le_mul_left h _
  · exact ENNReal.tsum_le_tsum (fun k =>
      lintegral_restrict_backwardEndpoint_le_adjoint D U V hV start k T)


/-- Arrow reversal preserves the augmented stationary law whenever the
environment law is reversal invariant. The actual square-ice law has
this symmetry; the grid offset remains unchanged. -/
theorem measurePreserving_qfbJointReverse (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    MeasurePreserving (qfbJointReverse (U := U)) (jointLaw D U) (jointLaw D U) :=
  hrev.prod (MeasurePreserving.id (offsetLaw U))

theorem currentBudget_reverseCurrent {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    currentBudget (qfbReverseCurrent V) a = currentBudget V (qfbJointReverse a) := by
  unfold currentBudget
  apply Finset.sum_congr rfl
  intro i hi
  unfold qfbReverseCurrent qfbCurrentTranslate
  dsimp only
  rw [qfbJointReverse_jointTranslate]

/-- Integrate the endpoint maximum of the actual adjoint trajectory via
the ordinary forward maximal majorant under arrow reversal. -/
theorem exists_adjoint_endpoint_eighth_moment_le (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i)) (B : ℝ)
      (_hB : ∀ i a, ‖V i a‖ ≤ B) (T : ℝ), 1 ≤ T →
      (∫⁻ a, ∫⁻ z, pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C,hC,hbound⟩ := exists_integral_forwardMaxMajorant_le D U
  refine ⟨400000*C,by positivity,?_⟩
  intro V _hV B _hB T hT
  let W := qfbReverseCurrent V
  have hm := measurePreserving_qfbJointReverse D U hrev
  have hW : ∀ i, Measurable (W i) := fun i => (_hV i).comp hm.measurable
  have hWB : ∀ i a, ‖W i a‖ ≤ B := fun i a => _hB i (qfbJointReverse a)
  obtain ⟨n,hn,hi⟩ := hbound W hW B hWB 0 T hT
  let H := forwardMaxMajorant W 0 T n
  have hH : Measurable H := measurable_forwardMaxMajorant W hW 0 T n
  let G := fun a : Environment × GridOffset U =>
    ∫⁻ z, H (a,z) ∂independentQuenchedLaw a.1 0
  have hG : Measurable G := by
    have h := hH.lintegral_kernel_prod_right'
      (κ := tiledAugmentedQuenchedKernel U 0)
    simpa only [G,tiledAugmentedQuenchedKernel_apply] using h
  have hbudget :
      (∫ a, currentBudget W a^8 ∂jointLaw D U) =
      ∫ a, currentBudget V a^8 ∂jointLaw D U := by
    simp_rw [W,currentBudget_reverseCurrent]
    let e : (Environment × GridOffset U) ≃ᵐ (Environment × GridOffset U) :=
      { toFun := qfbJointReverse
        invFun := qfbJointReverse
        left_inv := qfbJointReverse_reverse
        right_inv := qfbJointReverse_reverse
        measurable_toFun := hm.measurable
        measurable_invFun := hm.measurable }
    exact MeasurePreserving.integral_comp' (f := e) hm (fun a => currentBudget V a^8)
  have hpoint (a : Environment × GridOffset U) (z : QuenchedSpace)
      (hg : GoodRateTwoGaps z.1) :
      pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z) ≤
        400000*H (qfbJointReverse a,z) := by
    apply (pathEndpointMoment_le_signedPathSup V 1 (qfbBackwardCompensator U V)
      a 0 z hg (by linarith)).trans
    apply mul_le_mul_right
    apply iSup_le
    intro t
    have he : signedResidual V 1 (qfbBackwardCompensator U V) a 0 t.val z =
        qfbForwardResidual U W (qfbJointReverse a) 0 t.val z := by
      rw [qfbForwardResidual_reverseCurrent_reverse]
      simp [signedResidual,qfbAdjointResidual]
    rw [he]
    exact forwardResidual_eight_le_forwardMaxMajorant W 0 (qfbJointReverse a,z)
      hg n t.2.1 t.2.2 hn
  calc
    _ ≤ ∫⁻ a, 400000*G (qfbJointReverse a) ∂jointLaw D U := by
      apply lintegral_mono
      intro a
      dsimp only
      rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
      change _ ≤ 400000*∫⁻ z, H (qfbJointReverse a,z)
        ∂independentQuenchedLaw (qfbJointReverse a).1 0
      calc
        _ ≤ ∫⁻ z, 400000*H (qfbJointReverse a,z)
            ∂independentQuenchedLaw (qfbJointReverse a).1 0 := by
          apply lintegral_mono_ae
          filter_upwards [PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
            (SquareIce.reverse a.1) 0] with z hz
          exact hpoint a z hz
        _ = _ := lintegral_const_mul _ (hH.comp (measurable_const.prodMk measurable_id))
    _ = 400000*(∫⁻ a, G a ∂jointLaw D U) := by
      calc
        _ = 400000*(∫⁻ a, G (qfbJointReverse a) ∂jointLaw D U) :=
          lintegral_const_mul _ (hG.comp hm.measurable)
        _ = _ := congrArg (fun x : ℝ≥0∞ => 400000*x) (hm.lintegral_comp hG)
    _ = 400000*(∫⁻ q, H q ∂tiledAugmentedQuenchedLaw D U 0) := by
      rw [tiledAugmentedQuenchedLaw,Measure.lintegral_compProd hH]
      simp only [G,tiledAugmentedQuenchedKernel_apply]
    _ ≤ 400000*ENNReal.ofReal (C*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U)) :=
      mul_le_mul_right hi _
    _ = _ := by
      rw [hbudget,← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 400000)]
      congr 1
      ring

/-- Both signs of the compensated current have a uniform eighth-moment
bound for the entire path. Only the actual stationary eighth power of the
incident currents occurs in the bound. -/
theorem exists_backward_path_eighth_moment_le
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i)) (B : ℝ)
      (_hB : ∀ i a, ‖V i a‖ ≤ B) (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal
          ((qfbBackwardResidual U V q.1 start t.val q.2)^8)
        ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C,hC,hbound⟩ := exists_adjoint_endpoint_eighth_moment_le D U hrev
  refine ⟨781250*C,by positivity,?_⟩
  intro V _hV B _hB start T hT
  calc
    _ ≤ ∫⁻ q, pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T q
        ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_mono_ae
      filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
      simpa only [signedResidual,qfbBackwardResidual,neg_one_mul] using
        signedPathSup_le_pathEndpointMoment V (-1) (qfbBackwardCompensator U V)
          q.1 start q.2 hg (by linarith : 0 ≤ T)
    _ ≤ 781250*(∫⁻ a, ∫⁻ z, pathEndpointMoment V 1 (qfbBackwardCompensator U V) 0 T (a,z)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) :=
      lintegral_backwardEndpoint_le_adjoint D U V _hV start T
    _ ≤ 781250*ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) :=
      mul_le_mul_right (hbound V _hV B _hB T hT) _
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 781250)]
      congr 1
      ring


/-- Truncation preserves measurability and decreases every incident
absolute current. -/
def clipCurrent {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ) :
    Axis → (Environment × GridOffset U) → ℝ :=
  fun i a => max (-(m:ℝ)) (min (m:ℝ) (V i a))

theorem measurable_clipCurrent {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) (i : Axis) :
    Measurable (clipCurrent m V i) :=
  measurable_const.max (measurable_const.min (_hV i))

theorem norm_clipCurrent_le {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ) (i : Axis)
    (a : Environment × GridOffset U) :
    ‖clipCurrent m V i a‖ ≤ (m:ℝ) := by
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  unfold clipCurrent
  exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg m)) (min_le_left _ _)⟩

theorem norm_clipCurrent_le_original {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ) (i : Axis)
    (a : Environment × GridOffset U) :
    ‖clipCurrent m V i a‖ ≤ ‖V i a‖ := by
  simp only [Real.norm_eq_abs]
  apply abs_le.mpr
  unfold clipCurrent
  constructor
  · apply le_max_of_le_right
    exact le_min (by linarith [abs_nonneg (V i a),(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))])
      (neg_abs_le _)
  · exact max_le (by linarith [abs_nonneg (V i a),(Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ))])
      ((min_le_right _ _).trans (le_abs_self _))

theorem currentBudget_clip_le {U : Rect} (m : ℕ)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    currentBudget (clipCurrent m V) a ≤ currentBudget V a := by
  unfold currentBudget qfbCurrentTranslate
  apply Finset.sum_le_sum
  intro i hi
  exact add_le_add (norm_clipCurrent_le_original m V i a)
    (norm_clipCurrent_le_original m V i (jointTranslate U (-step i) a))

theorem eventually_clipCurrent_eq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (i : Axis)
    (a : Environment × GridOffset U) :
    ∀ᶠ m : ℕ in atTop, clipCurrent m V i a = V i a := by
  obtain ⟨n,hn⟩ := exists_nat_gt |V i a|
  filter_upwards [eventually_ge_atTop n] with m hm
  have h : |V i a| ≤ (m:ℝ) := hn.le.trans (by exact_mod_cast hm)
  unfold clipCurrent
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

/-- A compensated current depends only on the current at a state and
its two negative translates. -/
theorem current_compensators_congr {U : Rect}
    (V W : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U)
    (h₁ : ∀ i, W i a = V i a)
    (h₂ : ∀ i, W i (jointTranslate U (-step i) a) =
      V i (jointTranslate U (-step i) a)) :
    qfbForwardCompensator U W a = qfbForwardCompensator U V a ∧
    qfbBackwardCompensator U W a = qfbBackwardCompensator U V a ∧
    ∀ c, qfbSignedJump W a c = qfbSignedJump V a c := by
  refine ⟨?_,?_,?_⟩
  · unfold qfbForwardCompensator qfbCurrentTranslate
    simp_rw [h₁,h₂]
  · unfold qfbBackwardCompensator qfbCurrentTranslate
    simp_rw [h₁,h₂]
  · rintro ⟨i,b⟩
    cases b <;> simp [qfbSignedJump,qfbCurrentTranslate,h₁,h₂]

/-- The finite measurable endpoint observable is eventually unchanged
under clipping, on each individual path. No uniform bound on the number
of arrivals or on the current is needed. -/
theorem eventually_clip_pathEndpointMoment_eq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (s : ℝ) (b : Bool)
    (start : Lattice) (T : ℝ) (q : (Environment × GridOffset U) × QuenchedSpace) :
    let Φ := fun W => if b then qfbForwardCompensator U W else qfbBackwardCompensator U W
    ∀ᶠ m : ℕ in atTop,
      pathEndpointMoment (clipCurrent m V) s (Φ (clipCurrent m V)) start T q =
      pathEndpointMoment V s (Φ V) start T q := by
  dsimp only
  let Φ := fun W : Axis → (Environment × GridOffset U) → ℝ =>
    if b then qfbForwardCompensator U W else qfbBackwardCompensator U W
  let N := (realizedJumpClock q.2.1).count T
  let Z := fun j : Fin (N+1) => tiledSkeletonState U q.1 start q.2.2 j.val
  have hlocal : ∀ᶠ m : ℕ in atTop, ∀ j : Fin (N+1), ∀ i : Axis,
      clipCurrent m V i (Z j) = V i (Z j) ∧
      clipCurrent m V i (jointTranslate U (-step i) (Z j)) =
        V i (jointTranslate U (-step i) (Z j)) := by
    apply eventually_all.2
    intro j
    apply eventually_all.2
    intro i
    exact (eventually_clipCurrent_eq V i (Z j)).and
      (eventually_clipCurrent_eq V i (jointTranslate U (-step i) (Z j)))
  filter_upwards [hlocal] with m hm
  have hcomp (j : Fin (N+1)) :=
    current_compensators_congr V (clipCurrent m V) (Z j)
      (fun i => (hm j i).1) (fun i => (hm j i).2)
  have hΦ (j : Fin (N+1)) : Φ (clipCurrent m V) (Z j) = Φ V (Z j) := by
    cases b
    · exact (hcomp j).2.1
    · exact (hcomp j).1
  change pathEndpointMoment (clipCurrent m V) s (Φ (clipCurrent m V)) start T q =
    pathEndpointMoment V s (Φ V) start T q
  rw [pathEndpointMoment_eq_of_count _ _ _ _ _ _ N rfl,
    pathEndpointMoment_eq_of_count _ _ _ _ _ _ N rfl]
  cases hN : N with
  | zero =>
    have h := hΦ ⟨0,by omega⟩
    change Φ (clipCurrent m V) (jointTranslate U start q.1) =
      Φ V (jointTranslate U start q.1) at h
    simp only [endpointAtCount,h]
  | succ k =>
    unfold endpointAtCount qfbFiniteClockPathChoiceData qfbFinitePathChoiceMark
    simp only
    congr 1
    · funext j
      unfold finitePathJumps
      congr 1
      have h := (hcomp ⟨j.val,by omega⟩).2.2 (q.2.2 j.val)
      exact h
    · funext j
      unfold finitePathDrifts
      congr 1
      exact hΦ ⟨j.val,by omega⟩

/-- Fatou's lemma for a measurable sequence which is eventually equal to
the target on every individual sample path. -/
theorem lintegral_le_of_eventually_pathwise_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ≥0∞) (G : α → ℝ≥0∞)
    (hF : ∀ n, Measurable (F n))
    (he : ∀ x, ∀ᶠ n in atTop, F n x = G x)
    (C : ℝ≥0∞) (hC : ∀ n, (∫⁻ x, F n x ∂μ) ≤ C) :
    (∫⁻ x, G x ∂μ) ≤ C := by
  have h (x : α) : Filter.liminf (fun n => F n x) atTop = G x := by
    rw [Filter.liminf_congr (he x),Filter.liminf_const]
  calc
    _ = ∫⁻ x, Filter.liminf (fun n => F n x) atTop ∂μ :=
      lintegral_congr (fun x => (h x).symm)
    _ ≤ Filter.liminf (fun n => ∫⁻ x, F n x ∂μ) atTop :=
      lintegral_liminf_le hF
    _ ≤ C := by
      have h' := Filter.liminf_le_liminf (f := atTop)
        (Filter.Eventually.of_forall hC)
      simpa only [Filter.liminf_const] using h'

/-- Both compensated endpoint estimates extend to arbitrary measurable
currents with integrable stationary incident eighth power. The bound
does not retain a deterministic cap on the current. -/
theorem exists_pathEndpoint_eighth_moment_le_integrable
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i))
      (_hI : Integrable (fun a => currentBudget V a^8) (jointLaw D U))
      (start : Lattice) (T : ℝ), 1 ≤ T → ∀ b : Bool,
      let s := if b then (1:ℝ) else -1
      let Φ := if b then qfbForwardCompensator U V else qfbBackwardCompensator U V
      (∫⁻ q, pathEndpointMoment V s Φ start T q
        ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C₁,hC₁,hf⟩ := exists_integral_forwardMaxMajorant_le D U
  obtain ⟨C₂,hC₂,hb⟩ := exists_adjoint_endpoint_eighth_moment_le D U hrev
  let C := 400000*C₁+781250*C₂
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro V _hV _hI start T hT b
  dsimp only
  let s := if b then (1:ℝ) else -1
  let Φ := fun W : Axis → (Environment × GridOffset U) → ℝ =>
    if b then qfbForwardCompensator U W else qfbBackwardCompensator U W
  let μ := tiledAugmentedQuenchedLaw D U start
  let F := fun m => pathEndpointMoment (clipCurrent m V) s (Φ (clipCurrent m V)) start T
  have hmeas (m : ℕ) : Measurable (F m) := by
    apply measurable_pathEndpointMoment _ (measurable_clipCurrent m V _hV)
    cases b
    · exact measurable_qfbBackwardCompensator _ (measurable_clipCurrent m V _hV)
    · exact measurable_qfbForwardCompensator _ (measurable_clipCurrent m V _hV)
  have hlocal (m : ℕ) : (∫ a, currentBudget (clipCurrent m V) a^8 ∂jointLaw D U) ≤
      ∫ a, currentBudget V a^8 ∂jointLaw D U := by
    have hp (a : Environment × GridOffset U) :
        currentBudget (clipCurrent m V) a^8 ≤ currentBudget V a^8 :=
      pow_le_pow_left₀ (currentBudget_nonneg _ _) (currentBudget_clip_le m V a) 8
    have hm : AEStronglyMeasurable (fun a => currentBudget (clipCurrent m V) a^8)
        (jointLaw D U) :=
      ((measurable_currentBudget _ (measurable_clipCurrent m V _hV)).pow_const 8).aestronglyMeasurable
    have hi : Integrable (fun a => currentBudget (clipCurrent m V) a^8) (jointLaw D U) :=
      _hI.mono' hm (ae_of_all _ fun a => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact hp a)
    exact integral_mono hi _hI hp
  have hnon (m : ℕ) : 0 ≤ ∫ a, currentBudget (clipCurrent m V) a^8 ∂jointLaw D U :=
    integral_nonneg fun _ => by positivity
  apply lintegral_le_of_eventually_pathwise_eq μ F
    (pathEndpointMoment V s (Φ V) start T) hmeas
    (eventually_clip_pathEndpointMoment_eq V s b start T)
  intro m
  let W := clipCurrent m V
  have hW := measurable_clipCurrent m V _hV
  have hWB := norm_clipCurrent_le m V
  cases b
  · change (∫⁻ q, pathEndpointMoment W (-1) (qfbBackwardCompensator U W) start T q ∂μ) ≤ _
    calc
      _ ≤ 781250*(∫⁻ a, ∫⁻ z, pathEndpointMoment W 1 (qfbBackwardCompensator U W) 0 T (a,z)
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) :=
        lintegral_backwardEndpoint_le_adjoint D U W hW start T
      _ ≤ 781250*ENNReal.ofReal (C₂*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U)) :=
        mul_le_mul_right (hb W hW m hWB T hT) _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 781250)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (781250*C₂)*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U) := by ring
          _ ≤ C*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U) := by
            apply mul_le_mul_of_nonneg_right _ (hnon m)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [C]
            linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left (hlocal m) (by dsimp [C]; positivity)
  · change (∫⁻ q, pathEndpointMoment W 1 (qfbForwardCompensator U W) start T q ∂μ) ≤ _
    obtain ⟨n,hn,hi⟩ := hf W hW m hWB start T hT
    let H := forwardMaxMajorant W start T n
    have hH := measurable_forwardMaxMajorant W hW start T n
    calc
      _ ≤ ∫⁻ q, 400000*H q ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
        apply (pathEndpointMoment_le_signedPathSup W 1 (qfbForwardCompensator U W)
          q.1 start q.2 hg (by linarith)).trans
        apply mul_le_mul_right
        apply iSup_le
        intro t
        simpa only [signedResidual,qfbForwardResidual,one_mul] using
          forwardResidual_eight_le_forwardMaxMajorant W start q hg n t.2.1 t.2.2 hn
      _ = 400000*(∫⁻ q, H q ∂μ) := lintegral_const_mul _ hH
      _ ≤ 400000*ENNReal.ofReal (C₁*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U)) :=
        mul_le_mul_right hi _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 400000)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (400000*C₁)*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U) := by ring
          _ ≤ C*T^4*(∫ a, currentBudget W a^8 ∂jointLaw D U) := by
            apply mul_le_mul_of_nonneg_right _ (hnon m)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [C]
            linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left (hlocal m) (by dsimp [C]; positivity)


/-- The compensated forward and backward path estimates give the maximal
eighth moment of the actual time integral of the divergence. -/
theorem exists_divergence_occupation_eighth_moment_le
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (V : Axis → (Environment × GridOffset U) → ℝ)
      (_hV : ∀ i, Measurable (V i))
      (_hI : Integrable (fun a => currentBudget V a^8) (jointLaw D U))
      (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q, ⨆ t : Set.Icc (0:ℝ) T,
        ENNReal.ofReal ((qfbCurrentOccupation U (qfbCurrentDivergence U V)
          q.1 start t.val q.2)^8) ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) := by
  obtain ⟨C,hC,h⟩ := exists_pathEndpoint_eighth_moment_le_integrable D U hrev
  refine ⟨(6+390625)*C,by positivity,?_⟩
  intro V _hV _hI start T hT
  let μ := tiledAugmentedQuenchedLaw D U start
  let F := pathEndpointMoment V 1 (qfbForwardCompensator U V) start T
  let G := pathEndpointMoment V (-1) (qfbBackwardCompensator U V) start T
  have hF := measurable_pathEndpointMoment V _hV 1 _ (measurable_qfbForwardCompensator V _hV) start T
  have hG := measurable_pathEndpointMoment V _hV (-1) _ (measurable_qfbBackwardCompensator V _hV) start T
  have hf : (∫⁻ q, F q ∂μ) ≤ ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) :=
    h V _hV _hI start T hT true
  have hb : (∫⁻ q, G q ∂μ) ≤ ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) :=
    h V _hV _hI start T hT false
  have ht : 0 ≤ T := by linarith
  calc
    _ ≤ ∫⁻ q, 6 * F q + 390625 * G q ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
      apply iSup_le
      intro t
      have h₁ := signedPathSup_le_pathEndpointMoment V 1 (qfbForwardCompensator U V)
        q.1 start q.2 hg ht
      have h₂ := signedPathSup_le_pathEndpointMoment V (-1) (qfbBackwardCompensator U V)
        q.1 start q.2 hg ht
      let x := qfbForwardResidual U V q.1 start t.val q.2
      let y := qfbBackwardResidual U V q.1 start t.val q.2
      have hx : ENNReal.ofReal (x^8) ≤ F q := by
        simpa only [x,F,signedResidual,qfbForwardResidual,one_mul] using
          (le_iSup (fun t : Set.Icc (0:ℝ) T =>
            ENNReal.ofReal ((signedResidual V 1 (qfbForwardCompensator U V)
              q.1 start t.val q.2)^8)) t).trans h₁
      have hy : ENNReal.ofReal (y^8) ≤ G q := by
        simpa only [y,G,signedResidual,qfbBackwardResidual,neg_one_mul] using
          (le_iSup (fun t : Set.Icc (0:ℝ) T =>
            ENNReal.ofReal ((signedResidual V (-1) (qfbBackwardCompensator U V)
              q.1 start t.val q.2)^8)) t).trans h₂
      rw [← qfb_residuals_add U V q.1 start t.val q.2]
      change ENNReal.ofReal ((x+y)^8) ≤ _
      have hp := (pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 8).trans
        (add_pow_eight_le ‖x‖ ‖y‖ (norm_nonneg _) (norm_nonneg _))
      simp only [Real.norm_eq_abs,abs_pow_eight] at hp
      apply (ENNReal.ofReal_le_ofReal hp).trans
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 390625)]
      norm_num only [ENNReal.ofReal_ofNat]
      exact add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _)
    _ = 6 * (∫⁻ q, F q ∂μ) + 390625 * (∫⁻ q, G q ∂μ) := by
      rw [lintegral_add_left (hF.const_mul 6), lintegral_const_mul _ hF,
        lintegral_const_mul _ hG]
    _ ≤ 6 * ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) +
        390625 * ENNReal.ofReal (C*T^4*(∫ a, currentBudget V a^8 ∂jointLaw D U)) :=
      add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hb _)
    _ = _ := by
      rw [← add_mul]
      norm_num only [show (6 + 390625 : ℝ≥0∞) = 390631 by norm_num]
      rw [← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 390631)]
      congr 1
      ring

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
