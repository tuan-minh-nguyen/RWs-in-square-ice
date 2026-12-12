import SquareIce.Probability.TiledCorrectorForwardJumpCompensation

/-! # Passage from the compensated current to the jump times -/

set_option autoImplicit false
set_option maxHeartbeats 400000

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- Logarithm of the exponential process at the $n$th arrival. -/
def currentScore (U : Rect) (V : Axis → Environment × GridOffset U → ℝ) (θ : ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (θ * qfbSignedJump V (tiledSkeletonState U a start z.2 k) (z.2 k) -
      z.1 k * (θ * qfbForwardCompensator U V (tiledSkeletonState U a start z.2 k) +
        θ ^ 2 * qfbForwardBracketDensity U V (tiledSkeletonState U a start z.2 k)))

variable (U : Rect) (V : Axis → Environment × GridOffset U → ℝ) (θ : ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)

/-- During the last holding interval we subtract the compensation only
for the time elapsed since the last arrival. -/
theorem currentScore_at_time (hg : GoodRateTwoGaps z.1) {t : ℝ} (ht : 0 ≤ t) :
    let c := realizedJumpClock z.1
    let n := c.count t
    let b := tiledSkeletonState U a start z.2 n
    θ * qfbForwardResidual U V a start t z -
      θ ^ 2 * qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start t z =
      currentScore U V θ a start z n - (t - c.holdingStart n) *
        (θ * qfbForwardCompensator U V b + θ ^ 2 * qfbForwardBracketDensity U V b) := by
  intro c n b
  have hh (k : ℕ) : (realizedJumpClock z.1).holdingTime k = z.1 k := by
    rw [realizedJumpClock_of_good z.1 hg]
    exact DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg k
  rw [qfbForwardResidual_eq_rawCompletedProcess_sub_unfinished V a start ht z hg,
    qfbCurrentOccupation_eq_holdingSum U _ a start z ht]
  simp only [qfbRawCompletedProcess, qfbRawCompletedInnovation, hh, smul_eq_mul]
  rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
  have he :
      (∑ k ∈ Finset.range n, θ *
        (qfbSignedJump V (tiledSkeletonState U a start z.2 k) (z.2 k) -
          z.1 k * qfbForwardCompensator U V (tiledSkeletonState U a start z.2 k))) -
      (∑ k ∈ Finset.range n, θ ^ 2 *
        (z.1 k * qfbForwardBracketDensity U V (tiledSkeletonState U a start z.2 k))) =
      currentScore U V θ a start z n := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [← he]
  unfold b n c
  ring

/-- A crossing during a holding interval is witnessed either at its
start or just after the following jump. In the second case we allow one
unit for the jump, including when this arrival is later than $T$. -/
theorem exists_currentScore_of_forward_excess (hg : GoodRateTwoGaps z.1)
    (hV : ∀ i b, |θ * V i b| ≤ 1) {t T h : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hh : h < θ * qfbForwardResidual U V a start t z -
      θ ^ 2 * qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start T z) :
    ∃ n : ℕ, h - 1 < currentScore U V θ a start z n := by
  let c := realizedJumpClock z.1
  let n := c.count t
  let b := tiledSkeletonState U a start z.2 n
  let d := θ * qfbForwardCompensator U V b + θ ^ 2 * qfbForwardBracketDensity U V b
  let B := qfbForwardBracketDensity U V
  have hB : qfbCurrentOccupation U B a start t z ≤ qfbCurrentOccupation U B a start T z :=
    setIntegral_mono_set (integrableOn_qfbCurrentOccupand U B a start z)
      (ae_of_all _ fun _ => qfbForwardBracketDensity_nonneg U V _)
      (Filter.Eventually.of_forall fun _ h => ⟨h.1, h.2.trans htT⟩)
  have hp : h < currentScore U V θ a start z n - (t - c.holdingStart n) * d :=
    (hh.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hB (sq_nonneg θ)) _)).trans_eq
      (currentScore_at_time U V θ a start z hg ht)
  rcases le_total 0 d with hd | hd
  · have h₀ : c.holdingStart n ≤ t := by
      unfold n
      cases hc : c.count t with
      | zero => exact ht
      | succ k => exact ((c.count_eq_succ_iff t k).mp hc).1
    exact ⟨n, (sub_lt_self h one_pos).trans (hp.trans_le
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr h₀) hd)))⟩
  · have hs : t - c.holdingStart n ≤ z.1 n := by
      have hg' : c.holdingTime n = z.1 n := by
        unfold c
        rw [realizedJumpClock_of_good z.1 hg]
        exact DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg n
      rw [← hg']
      exact sub_le_sub_right (c.lt_jumpTime_count t).le _
    have hj (e : Choice) : -1 ≤ θ * qfbSignedJump V b e := by
      rcases e with ⟨i, e⟩
      cases e
      · rw [qfbSignedJump, mul_neg, neg_le_neg_iff]
        exact (abs_le.mp (hV i _)).2
      · exact (abs_le.mp (hV i _)).1
    refine ⟨n+1, ?_⟩
    rw [currentScore, Finset.sum_range_succ]
    change h - 1 < currentScore U V θ a start z n +
      (θ * qfbSignedJump V b (z.2 n) - z.1 n * d)
    linarith only [hp, hj (z.2 n), mul_le_mul_of_nonpos_right hs hd]

end
end SquareIce.FiniteCell.ShortInterval
