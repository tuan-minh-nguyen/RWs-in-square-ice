/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardTwelveChannel

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Exact holding-cell endpoint channels for the original backward residual

Within an original holding cell, the residual is affine in its age.  Convexity
of the square therefore reduces the real-interval maximum to two finite
families of endpoints.  The age-zero family is retained separately: this is
not a stopped-bracket estimate and does not discard unfinished-age drift.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardEndpointChannel

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Probability.OriginalBackwardRealInterval
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal

/-- The square of an affine function on a real interval is controlled by its
two endpoint values.  The endpoint convention is `a-d*b` at `d` and `a` at
zero, exactly matching the original holding-cell residual. -/
theorem sq_affine_le_endpoints {a b x d : ℝ} (hx : 0 ≤ x) (hxd : x ≤ d) :
    (a - x * b) ^ 2 ≤ max ((a - d * b) ^ 2) (a ^ 2) := by
  have hd : 0 ≤ d := hx.trans hxd
  rcases hd.eq_or_lt with hd0 | hdpos
  · have hx0 : x = 0 := le_antisymm (hd0 ▸ hxd) hx
    subst x
    simp
  · let θ := x / d
    have hθ0 : 0 ≤ θ := div_nonneg hx hdpos.le
    have hθ1 : θ ≤ 1 := (div_le_one hdpos).mpr hxd
    have haffine : a - x * b = θ * (a - d * b) + (1 - θ) * a := by
      dsimp only [θ]
      field_simp
      ring
    rw [haffine]
    by_cases hleft : a ^ 2 ≤ (a - d * b) ^ 2
    · apply le_max_of_le_left
      have hconv : (θ * (a - d * b) + (1 - θ) * a) ^ 2 ≤
          θ * (a - d * b) ^ 2 + (1 - θ) * a ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))
          (sq_nonneg (a - (a - d * b)))]
      calc
        _ ≤ θ * (a - d * b) ^ 2 + (1 - θ) * a ^ 2 := hconv
        _ ≤ θ * (a - d * b) ^ 2 + (1 - θ) * (a - d * b) ^ 2 := by
          gcongr
        _ = (a - d * b) ^ 2 := by ring
    · apply le_max_of_le_right
      have hright : (a - d * b) ^ 2 ≤ a ^ 2 := le_of_not_ge hleft
      have hconv : (θ * (a - d * b) + (1 - θ) * a) ^ 2 ≤
          θ * (a - d * b) ^ 2 + (1 - θ) * a ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))
          (sq_nonneg (a - (a - d * b)))]
      calc
        _ ≤ θ * (a - d * b) ^ 2 + (1 - θ) * a ^ 2 := hconv
        _ ≤ θ * a ^ 2 + (1 - θ) * a ^ 2 := by gcongr
        _ = a ^ 2 := by ring

end

end SquareIce.Probability.OriginalBackwardEndpointChannel

namespace SquareIce.Probability.OriginalBackwardEndpointChannel

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Probability.OriginalBackwardRealInterval

/-- The finite family of squared original arrival-left endpoints on a horizon
with `k+1` completed arrivals.  The terminal cell is included. -/
def qfbOriginalArrivalLeftMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) : ℝ≥0∞ :=
  partialSups (fun n => ENNReal.ofReal ‖qfbFiniteBackwardCellResidual V a start z.2
    (qfbOriginalHorizonDuration (T : ℝ) z.1 k) n
      (qfbOriginalHorizonDuration (T : ℝ) z.1 k n)‖ ^ 2) (k + 1)

/-- The separate finite family of squared original arrival-right endpoints.
Its age-zero values retain every completed jump and holding occupation; no
unfinished-age term is identified with zero outside the zero-count stratum. -/
def qfbOriginalArrivalRightMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) : ℝ≥0∞ :=
  partialSups (fun n => ENNReal.ofReal ‖qfbFiniteBackwardCellResidual V a start z.2
    (qfbOriginalHorizonDuration (T : ℝ) z.1 k) n 0‖ ^ 2) (k + 1)

/-- Exact pathwise real-time reduction to the two finite endpoint channels.
Within the cell containing `t`, the remaining age lies between zero and the
full cell duration.  Thus the affine-square lemma applies without a uniform
`4BT` triangle inequality or any probabilistic assumption beyond the already
used good-clock and positive-count conditions. -/
theorem qfbOriginalBackwardResidualIntervalMaxSqENN_le_arrivalEndpoints
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ≤
      qfbOriginalArrivalLeftMaxSqENN V a start T k z +
        qfbOriginalArrivalRightMaxSqENN V a start T k z := by
  unfold qfbOriginalBackwardResidualIntervalMaxSqENN
  refine iSup_le fun t => iSup_le fun ht => ?_
  let N := k + 1
  let n := (realizedJumpClock z.1).count (t : ℝ)
  let d := qfbOriginalHorizonDuration (T : ℝ) z.1 k
  let age := (t : ℝ) - (realizedJumpClock z.1).holdingStart n
  have hn : n ≤ N := by
    dsimp only [n, N]
    rw [← hcountT]
    exact (realizedJumpClock z.1).monotone_count (by exact_mod_cast ht)
  have hage0 : 0 ≤ age :=
    sub_nonneg.mpr (RealizedClockRandomCountOccupation.holdingStart_count_le
      (realizedJumpClock z.1) t.coe_nonneg)
  have hrev := qfbOriginalReversedAge_nonneg_and_le T k t ht z hg hcountT
  have haged : age ≤ d n := by
    dsimp only [d, age] at *
    linarith [hrev.1]
  have hcell : qfbBackwardResidual U V a start (t : ℝ) z =
      qfbFiniteBackwardCellResidual V a start z.2 d n age := by
    exact qfbBackwardResidual_eq_finiteBackwardCellResidual V a start z hg
      t.coe_nonneg (by exact_mod_cast ht) hcountT rfl
  let base := -qfbSignedJumpSum U V a start n z.2 -
    (∑ j ∈ Finset.range n, d j * qfbBackwardCompensator U V
      (tiledSkeletonState U a start z.2 j))
  let b := qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 n)
  have hs : ‖qfbFiniteBackwardCellResidual V a start z.2 d n age‖ ^ 2 ≤
      max (‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖ ^ 2)
        (‖qfbFiniteBackwardCellResidual V a start z.2 d n 0‖ ^ 2) := by
    simpa only [qfbFiniteBackwardCellResidual, Real.norm_eq_abs, sq_abs,
      show (-qfbSignedJumpSum U V a start n z.2 -
        (∑ j ∈ Finset.range n, d j * qfbBackwardCompensator U V
          (tiledSkeletonState U a start z.2 j))) = base from rfl,
      show qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 n) = b from rfl,
      zero_mul, sub_zero]
      using (sq_affine_le_endpoints (a := base) (b := b) hage0 haged)
  have hsadd : ‖qfbFiniteBackwardCellResidual V a start z.2 d n age‖ ^ 2 ≤
      ‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖ ^ 2 +
        ‖qfbFiniteBackwardCellResidual V a start z.2 d n 0‖ ^ 2 := by
    refine hs.trans (max_le ?_ ?_)
    · nlinarith [sq_nonneg ‖qfbFiniteBackwardCellResidual V a start z.2 d n 0‖]
    · nlinarith [sq_nonneg ‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖]
  rw [hcell]
  calc
    ENNReal.ofReal ‖qfbFiniteBackwardCellResidual V a start z.2 d n age‖ ^ 2 =
        ENNReal.ofReal (‖qfbFiniteBackwardCellResidual V a start z.2 d n age‖ ^ 2) :=
      (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    _ ≤
        ENNReal.ofReal (‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖ ^ 2 +
          ‖qfbFiniteBackwardCellResidual V a start z.2 d n 0‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal hsadd
    _ = ENNReal.ofReal ‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖ ^ 2 +
        ENNReal.ofReal ‖qfbFiniteBackwardCellResidual V a start z.2 d n 0‖ ^ 2 := by
      rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ qfbOriginalArrivalLeftMaxSqENN V a start T k z +
        qfbOriginalArrivalRightMaxSqENN V a start T k z := by
      apply add_le_add
      · exact le_partialSups_of_le (fun n => ENNReal.ofReal
          ‖qfbFiniteBackwardCellResidual V a start z.2
            (qfbOriginalHorizonDuration (T : ℝ) z.1 k) n
              (qfbOriginalHorizonDuration (T : ℝ) z.1 k n)‖ ^ 2) hn
      · exact le_partialSups_of_le (fun n => ENNReal.ofReal
          ‖qfbFiniteBackwardCellResidual V a start z.2
            (qfbOriginalHorizonDuration (T : ℝ) z.1 k) n 0‖ ^ 2) hn

end

end SquareIce.Probability.OriginalBackwardEndpointChannel

namespace SquareIce.Probability.OriginalBackwardEndpointChannel

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval

private theorem measurable_originalHorizonDuration {U : Rect}
    (_start : Lattice) (T : ℝ≥0) (k n : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbOriginalHorizonDuration (T : ℝ) q.2.1 k n) := by
  classical
  by_cases hn : n < k + 2
  · simp only [qfbOriginalHorizonDuration, hn, ↓reduceDIte]
    exact (measurable_clippedHoldingTimes_apply (T : ℝ) ⟨n, hn⟩).comp
      ((measurable_rateTwoClockPrefix k).comp (measurable_fst.comp measurable_snd))
  · simp [qfbOriginalHorizonDuration, hn]

private theorem measurable_originalCellResidual {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (k n : ℕ)
    (age : ((Environment × GridOffset U) × QuenchedSpace) → ℝ)
    (hage : Measurable age) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbFiniteBackwardCellResidual V q.1 start q.2.2
        (qfbOriginalHorizonDuration (T : ℝ) q.2.1 k) n (age q)) := by
  have hpair : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.1, q.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hstate (j : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      tiledSkeletonState U q.1 start q.2.2 j) :=
    (measurable_tiledSkeletonState_uncurry U start j).comp hpair
  have hchoice (j : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      q.2.2 j) := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hjump (j : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbSignedJump V (tiledSkeletonState U q.1 start q.2.2 j) (q.2.2 j)) :=
    (measurable_qfbSignedJump_uncurried V hV).comp ((hstate j).prodMk (hchoice j))
  have hcomp (j : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbBackwardCompensator U V (tiledSkeletonState U q.1 start q.2.2 j)) :=
    (measurable_qfbBackwardCompensator V hV).comp (hstate j)
  have hJ : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbSignedJumpSum U V q.1 start n q.2.2) := by
    unfold qfbSignedJumpSum
    exact Finset.measurable_sum _ (fun j _hj => hjump j)
  have hD : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      ∑ j ∈ Finset.range n, qfbOriginalHorizonDuration (T : ℝ) q.2.1 k j *
        qfbBackwardCompensator U V (tiledSkeletonState U q.1 start q.2.2 j)) := by
    apply Finset.measurable_sum
    intro j _hj
    exact (measurable_originalHorizonDuration start T k j).mul (hcomp j)
  exact (hJ.neg.sub hD).sub (hage.mul (hcomp n))

/-- Joint measurability of the original arrival-left endpoint channel on the
unchanged augmented original path. -/
theorem measurable_qfbOriginalArrivalLeftMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2) := by
  unfold qfbOriginalArrivalLeftMaxSqENN
  simp_rw [partialSups_eq_sup'_range]
  exact Finset.measurable_range_sup'' (fun n _hn =>
    (measurable_originalCellResidual V hV start T k n
      (fun q => qfbOriginalHorizonDuration (T : ℝ) q.2.1 k n)
      (measurable_originalHorizonDuration start T k n)).norm.ennreal_ofReal.pow_const 2)

/-- Joint measurability of the separate age-zero endpoint channel. -/
theorem measurable_qfbOriginalArrivalRightMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbOriginalArrivalRightMaxSqENN V q.1 start T k q.2) := by
  unfold qfbOriginalArrivalRightMaxSqENN
  simp_rw [partialSups_eq_sup'_range]
  exact Finset.measurable_range_sup'' (fun n _hn =>
    (measurable_originalCellResidual V hV start T k n (fun _q => 0)
      measurable_const).norm.ennreal_ofReal.pow_const 2)

end

end SquareIce.Probability.OriginalBackwardEndpointChannel

namespace SquareIce.Probability.OriginalBackwardEndpointChannel

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval

/-- The exact endpoint decomposition integrates on every fixed-count original
horizon.  The two restricted lintegrals remain separate throughout. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_count_succ_le_arrivalEndpoints
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) +
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalRightMaxSqENN V q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let S : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1}
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
  let L : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2
  let R : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalArrivalRightMaxSqENN V q.1 start T k q.2
  have hS : MeasurableSet S :=
    measurable_augmented_realizedCount U (T : ℝ) (measurableSet_singleton (k + 1))
  have hL : Measurable L := measurable_qfbOriginalArrivalLeftMaxSqENN V hV start T k
  have hR : Measurable R := measurable_qfbOriginalArrivalRightMaxSqENN V hV start T k
  change (∫⁻ q in S, H q ∂P) ≤ (∫⁻ q in S, L q ∂P) + ∫⁻ q in S, R q ∂P
  calc
    (∫⁻ q in S, H q ∂P) ≤ ∫⁻ q in S, (L q + R q) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start),
        ae_restrict_mem hS] with q hg hq
      exact qfbOriginalBackwardResidualIntervalMaxSqENN_le_arrivalEndpoints
        V q.1 start T k q.2 hg hq
    _ = (∫⁻ q in S, L q ∂P) + ∫⁻ q in S, R q ∂P := lintegral_add_left hL R

/-- Positive-count form of the exact real-time endpoint reduction.  Every
successor-count stratum is summed before either endpoint statistic is
estimated.  In particular, the right-channel term is still present and is the
remaining obstruction to the literal coefficient-eight `hpositive` bound. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_arrivalEndpoints
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) +
    (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalRightMaxSqENN V q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let N : ((Environment × GridOffset U) × QuenchedSpace) → ℕ := fun q =>
    (realizedJumpClock q.2.1).count (T : ℝ)
  let S : ℕ → Set ((Environment × GridOffset U) × QuenchedSpace) := fun k =>
    {q | N q = k + 1}
  let S0 : Set ((Environment × GridOffset U) × QuenchedSpace) := {q | N q = 0}ᶜ
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
  let L : ℕ → ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun k q =>
    qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2
  let R : ℕ → ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun k q =>
    qfbOriginalArrivalRightMaxSqENN V q.1 start T k q.2
  have hN : Measurable N := measurable_augmented_realizedCount U (T : ℝ)
  have hk (k : ℕ) : (∫⁻ q in S k, H q ∂P) ≤
      (∫⁻ q in S k, L k q ∂P) + ∫⁻ q in S k, R k q ∂P := by
    exact lintegral_originalBackwardResidualIntervalMaxSqENN_count_succ_le_arrivalEndpoints
      D U V hV start T k
  change (∫⁻ q in S0, H q ∂P) ≤
    (∑' k : ℕ, ∫⁻ q in S k, L k q ∂P) + ∑' k : ℕ, ∫⁻ q in S k, R k q ∂P
  calc
    (∫⁻ q in S0, H q ∂P) = ∑' k : ℕ, ∫⁻ q in S k, H q ∂P :=
      OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
        P N hN H
    _ ≤ ∑' k : ℕ, ((∫⁻ q in S k, L k q ∂P) + ∫⁻ q in S k, R k q ∂P) :=
      ENNReal.tsum_le_tsum hk
    _ = (∑' k : ℕ, ∫⁻ q in S k, L k q ∂P) + ∑' k : ℕ, ∫⁻ q in S k, R k q ∂P := by
      rw [ENNReal.summable.tsum_add ENNReal.summable]

end

end SquareIce.Probability.OriginalBackwardEndpointChannel
