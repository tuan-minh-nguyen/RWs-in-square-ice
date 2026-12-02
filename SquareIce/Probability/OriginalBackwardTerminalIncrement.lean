/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalLeftLimitReflectedPath
import SquareIce.Probability.TiledCorrectorBackwardFixedTimePath
import SquareIce.Analysis.O2OriginalQcurFixedInterval

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Terminal-minus-prefix algebra for the original backward residual

This module isolates the finite cell identity required by the manuscript's
backward martingale decomposition.  On a path with `N = n + r` completed
jumps, the original residual in cell `n`, with an explicitly retained
unfinished age, is the terminal residual minus the adjoint residual in the
reversed cell `r`.  The reversed cell age is `d n - age`; no clipping or
positivity is needed for the algebraic identity.

The statement is deterministic.  It does not assert a maximal inequality,
a continuous-time path law, an all-time reversal, or a completed-bracket
maximal inequality.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Original backward residual inside cell `n`, retaining its completed
negative jumps, completed occupations, and the current unfinished age.
The duration function `d` also determines the terminal-cell duration `d N`
when this is used at a horizon with `N` completed jumps. -/
def qfbFiniteBackwardCellResidual {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) (d : ℕ → ℝ) (n : ℕ) (age : ℝ) : ℝ :=
  -qfbSignedJumpSum U V a start n C -
    (∑ k ∈ Finset.range n, d k * qfbBackwardCompensator U V
      (tiledSkeletonState U a start C k)) -
    age * qfbBackwardCompensator U V (tiledSkeletonState U a start C n)

/-- Reversed finite holding durations.  Coordinate zero is the original
terminal age; coordinate `k > 0` is the original duration at `N-k`. -/
def qfbReversedFiniteHoldingTime (N : ℕ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then d N else d (N - k)

/-- Adjoint residual inside reversed cell `r` of the terminal-anchored path.
The jump sum is positive on the reversed choices and the unfinished drift is
literal, including when `r = N` (the original initial cell). -/
def qfbFiniteAdjointCellResidualOnReverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) (d : ℕ → ℝ) (N r : ℕ) (age : ℝ) : ℝ :=
  qfbSignedJumpSum U V (tiledSkeletonState U a start C N) 0 r
      (qfbReverseChoices N C) -
    (∑ k ∈ Finset.range r, qfbReversedFiniteHoldingTime N d k *
      qfbBackwardCompensator U V
        (tiledSkeletonState U (tiledSkeletonState U a start C N) 0
          (qfbReverseChoices N C) k)) -
    age * qfbBackwardCompensator U V
      (tiledSkeletonState U (tiledSkeletonState U a start C N) 0
        (qfbReverseChoices N C) r)

/-- One reversed jump is the negative original jump at the reflected index. -/
private theorem qfbSignedJump_reverseChoices_at {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) {N k : ℕ} (hk : k < N) :
    qfbSignedJump V
        (tiledSkeletonState U (tiledSkeletonState U a start C N) 0
          (qfbReverseChoices N C) k) ((qfbReverseChoices N C) k) =
      -qfbSignedJump V (tiledSkeletonState U a start C (N - 1 - k))
        (C (N - 1 - k)) := by
  have hstate : tiledSkeletonState U a start C (N - k) =
      jointTranslate U (spatialJump (C (N - 1 - k)))
        (tiledSkeletonState U a start C (N - 1 - k)) := by
    have hindex : N - k = (N - 1 - k) + 1 := by omega
    unfold tiledSkeletonState
    rw [hindex, walkState_succ, ← jointTranslate_add]
    congr 1
    abel
  rw [tiledSkeletonState_qfbReverseChoices_zero U a start C (Nat.le_of_lt hk)]
  simp only [qfbReverseChoices, hk, ↓reduceIte]
  rw [hstate, qfbSignedJump_flip_at_forwardSucc]

/-- A reversed jump prefix is the negative of the corresponding original
jump tail.  Here `N = n + r`, so the tail has length `r` and starts at `n`. -/
private theorem qfbSignedJumpSum_reverseChoices_prefix {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) {N n r : ℕ} (hr : N = n + r) :
    qfbSignedJumpSum U V (tiledSkeletonState U a start C N) 0 r
        (qfbReverseChoices N C) =
      -(∑ k ∈ Finset.range r, qfbSignedJump V
        (tiledSkeletonState U a start C (n + k)) (C (n + k))) := by
  let J : ℕ → ℝ := fun k =>
    qfbSignedJump V (tiledSkeletonState U a start C k) (C k)
  have hterm (k : ℕ) (hk : k < r) :
      qfbSignedJump V
        (tiledSkeletonState U (tiledSkeletonState U a start C N) 0
          (qfbReverseChoices N C) k) ((qfbReverseChoices N C) k) =
        -J (N - 1 - k) := by
    exact qfbSignedJump_reverseChoices_at V a start C (by omega)
  rw [qfbSignedJumpSum]
  calc
    (∑ k ∈ Finset.range r, qfbSignedJump V
        (tiledSkeletonState U (tiledSkeletonState U a start C N) 0
          (qfbReverseChoices N C) k) ((qfbReverseChoices N C) k)) =
        ∑ k ∈ Finset.range r, -J (N - 1 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hterm k (Finset.mem_range.mp hk)
    _ = -(∑ k ∈ Finset.range r, J (n + k)) := by
      have hreflect := Finset.sum_range_reflect (fun x => J (n + x)) r
      have hs : (∑ k ∈ Finset.range r, J (N - 1 - k)) =
          ∑ k ∈ Finset.range r, J (n + k) := by
        calc
          (∑ k ∈ Finset.range r, J (N - 1 - k)) =
              ∑ k ∈ Finset.range r, J (n + (r - 1 - k)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hklt := Finset.mem_range.mp hk
            congr 2
            omega
          _ = _ := hreflect
      rw [Finset.sum_neg_distrib, hs]

/-- Reversed completed occupations are the original occupation tail after
cell `n`, including the original terminal-cell occupation. -/
private theorem qfbReversedFiniteOccupation_prefix {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) (d : ℕ → ℝ) {N n r : ℕ} (hr : N = n + r) :
    (∑ k ∈ Finset.range r, qfbReversedFiniteHoldingTime N d k *
      qfbBackwardCompensator U V
        (tiledSkeletonState U (tiledSkeletonState U a start C N) 0
          (qfbReverseChoices N C) k)) =
      ∑ k ∈ Finset.range r, d (n + 1 + k) * qfbBackwardCompensator U V
        (tiledSkeletonState U a start C (n + 1 + k)) := by
  let W : ℕ → ℝ := fun k => d k * qfbBackwardCompensator U V
    (tiledSkeletonState U a start C k)
  calc
    _ = ∑ k ∈ Finset.range r, W (N - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkr : k < r := Finset.mem_range.mp hk
      rw [tiledSkeletonState_qfbReverseChoices_zero U a start C (k := k) (by omega)]
      by_cases hk0 : k = 0
      · subst k
        simp [qfbReversedFiniteHoldingTime, W]
      · simp [qfbReversedFiniteHoldingTime, hk0, W]
    _ = ∑ k ∈ Finset.range r, W (n + 1 + k) := by
      have hreflect := Finset.sum_range_reflect (fun x => W (n + 1 + x)) r
      calc
        (∑ k ∈ Finset.range r, W (N - k)) =
            ∑ k ∈ Finset.range r, W (n + 1 + (r - 1 - k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hklt := Finset.mem_range.mp hk
          congr 1
          omega
        _ = _ := hreflect

/-- **Terminal-minus-prefix cell identity.**  The original backward residual
in cell `n` at age `age` is the original terminal residual in cell `N` at age
`d N`, minus the adjoint residual in reversed cell `r` at age `d n - age`,
where `N = n + r`.  All jump signs and both endpoint drifts are exact. -/
theorem qfbFiniteBackwardCellResidual_eq_terminal_sub_adjoint {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) (d : ℕ → ℝ) {N n r : ℕ} (hr : N = n + r) (age : ℝ) :
    qfbFiniteBackwardCellResidual V a start C d n age =
      qfbFiniteBackwardCellResidual V a start C d N (d N) -
        qfbFiniteAdjointCellResidualOnReverse V a start C d N r (d n - age) := by
  let J : ℕ → ℝ := fun k =>
    qfbSignedJump V (tiledSkeletonState U a start C k) (C k)
  let W : ℕ → ℝ := fun k => d k * qfbBackwardCompensator U V
    (tiledSkeletonState U a start C k)
  have hJ : qfbSignedJumpSum U V (tiledSkeletonState U a start C N) 0 r
      (qfbReverseChoices N C) = -(∑ k ∈ Finset.range r, J (n + k)) :=
    qfbSignedJumpSum_reverseChoices_prefix V a start C hr
  have hO := qfbReversedFiniteOccupation_prefix V a start C d hr
  have hstate : tiledSkeletonState U (tiledSkeletonState U a start C N) 0
      (qfbReverseChoices N C) r = tiledSkeletonState U a start C n := by
    rw [tiledSkeletonState_qfbReverseChoices_zero U a start C (k := r) (by omega)]
    congr 2
    omega
  have hJN : (∑ k ∈ Finset.range N, J k) =
      (∑ k ∈ Finset.range n, J k) + ∑ k ∈ Finset.range r, J (n + k) := by
    rw [hr, Finset.sum_range_add]
  have hW : (∑ k ∈ Finset.range N, W k) + d N *
      qfbBackwardCompensator U V (tiledSkeletonState U a start C N) =
      ((∑ k ∈ Finset.range n, W k) + d n * qfbBackwardCompensator U V
        (tiledSkeletonState U a start C n)) +
        ∑ k ∈ Finset.range r, W (n + 1 + k) := by
    calc
      _ = ∑ k ∈ Finset.range (N + 1), W k := by
        rw [Finset.sum_range_succ]
      _ = (∑ k ∈ Finset.range (n + 1), W k) +
          ∑ k ∈ Finset.range r, W (n + 1 + k) := by
        rw [show N + 1 = (n + 1) + r by omega, Finset.sum_range_add]
      _ = _ := by rw [Finset.sum_range_succ]
  unfold qfbFiniteBackwardCellResidual qfbFiniteAdjointCellResidualOnReverse
  rw [hJ, hO, hstate]
  change
    (-(∑ k ∈ Finset.range n, J k) - (∑ k ∈ Finset.range n, W k) -
        age * qfbBackwardCompensator U V (tiledSkeletonState U a start C n)) =
      (-(∑ k ∈ Finset.range N, J k) - (∑ k ∈ Finset.range N, W k) -
        d N * qfbBackwardCompensator U V (tiledSkeletonState U a start C N)) -
        (-(∑ k ∈ Finset.range r, J (n + k)) -
          (∑ k ∈ Finset.range r, W (n + 1 + k)) -
          (d n - age) * qfbBackwardCompensator U V
            (tiledSkeletonState U a start C n))
  rw [hJN]
  linear_combination hW

end
end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.PoissonRestart

open SquareIce.FullPlaneWalk.DeterministicTime

/-- Natural-number access to the clipped durations on a horizon with `k+1`
completed jumps.  Coordinates beyond the terminal cell are zero and are never
used in the residual identities. -/
def qfbOriginalHorizonDuration (T : ℝ) (g : RateTwoClockSpace) (k n : ℕ) : ℝ :=
  if hn : n < k + 2 then
    clippedHoldingTimes T (rateTwoClockPrefix k g) ⟨n, hn⟩
  else 0

/-- Every completed original duration is the corresponding rate-two gap. -/
theorem qfbOriginalHorizonDuration_of_lt (T : ℝ) (g : RateTwoClockSpace)
    {k n : ℕ} (hn : n < k + 1) :
    qfbOriginalHorizonDuration T g k n = g n := by
  unfold qfbOriginalHorizonDuration
  rw [dif_pos (by omega : n < k + 2)]
  let i : Fin (k + 1) := ⟨n, hn⟩
  change clippedHoldingTimes T (rateTwoClockPrefix k g) i.castSucc = g n
  rw [show i.castSucc = (⟨n, by omega⟩ : Fin (k + 2)) from rfl]
  simp only [clippedHoldingTimes, rateTwoClockPrefix]
  rw [show (⟨n, by omega⟩ : Fin (k + 2)) = i.castSucc from rfl,
    Fin.snoc_castSucc]

/-- The last clipped duration is exactly the original terminal age. -/
theorem qfbOriginalHorizonDuration_last (T : ℝ) (g : RateTwoClockSpace) (k : ℕ) :
    qfbOriginalHorizonDuration T g k (k + 1) =
      T - ∑ i, (rateTwoClockPrefix k g).1 i := by
  unfold qfbOriginalHorizonDuration
  rw [dif_pos (by omega : k + 1 < k + 2)]
  change clippedHoldingTimes T (rateTwoClockPrefix k g) (Fin.last (k + 1)) = _
  simp [clippedHoldingTimes]

/-- The literal real-time residual is a finite cell residual with the actual
unfinished holding age. -/
theorem qfbBackwardResidual_eq_finiteBackwardCellResidual {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {k n : ℕ}
    (hcountT : (realizedJumpClock z.1).count T = k + 1)
    (hcountt : (realizedJumpClock z.1).count t = n) :
    qfbBackwardResidual U V a start t z =
      qfbFiniteBackwardCellResidual V a start z.2
        (qfbOriginalHorizonDuration T z.1 k) n
        (t - (realizedJumpClock z.1).holdingStart n) := by
  have hnk : n ≤ k + 1 := by
    rw [← hcountt, ← hcountT]
    exact (realizedJumpClock z.1).monotone_count htT
  have hsum :
      (∑ j ∈ Finset.range n, (realizedJumpClock z.1).holdingTime j *
        qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 j)) =
      ∑ j ∈ Finset.range n, qfbOriginalHorizonDuration T z.1 k j *
        qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    rw [realizedJumpClock_of_good z.1 hg,
      goodJumpClock_holdingTime_eq_quenchedGap z hg j,
      qfbOriginalHorizonDuration_of_lt T z.1 (by omega)]
    rfl
  rw [qfbBackwardResidual_eq_holdingSum U V a start z ht, hcountt]
  unfold qfbFiniteBackwardCellResidual
  rw [hsum]

/-- **Realized-clock terminal-minus-prefix identity.**  On a good path, with
`N = k+1` jumps at the horizon and `n` jumps at `t`, the original backward
residual at `t` is its terminal value minus the adjoint residual in reversed
cell `N-n`.  The reversed unfinished age is the original duration `d n` less
the original age at `t`; neither age is clipped or discarded. -/
theorem qfbBackwardResidual_eq_terminal_sub_adjointCell_of_counts {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (htT : t ≤ T) {k n : ℕ}
    (hcountT : (realizedJumpClock z.1).count T = k + 1)
    (hcountt : (realizedJumpClock z.1).count t = n) :
    qfbBackwardResidual U V a start t z =
      qfbBackwardResidual U V a start T z -
        qfbFiniteAdjointCellResidualOnReverse V a start z.2
          (qfbOriginalHorizonDuration T z.1 k) (k + 1) (k + 1 - n)
          (qfbOriginalHorizonDuration T z.1 k n -
            (t - (realizedJumpClock z.1).holdingStart n)) := by
  have hnk : n ≤ k + 1 := by
    rw [← hcountt, ← hcountT]
    exact (realizedJumpClock z.1).monotone_count htT
  rw [qfbBackwardResidual_eq_finiteBackwardCellResidual V a start z hg ht htT
      hcountT hcountt,
    qfbBackwardResidual_eq_finiteBackwardCellResidual V a start z hg hT le_rfl
      hcountT hcountT]
  have hAge : qfbOriginalHorizonDuration T z.1 k (k + 1) =
      T - (realizedJumpClock z.1).holdingStart (k + 1) := by
    rw [qfbOriginalHorizonDuration_last,
      ← reverseRateTwoClockPrefix_first_holdingAge (k := k) T hg]
    rfl
  rw [← hAge]
  exact qfbFiniteBackwardCellResidual_eq_terminal_sub_adjoint V a start z.2
    (qfbOriginalHorizonDuration T z.1 k) (N := k + 1) (n := n) (r := k + 1 - n)
    (by omega) _

end
end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.PoissonRestart
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal

/-- The adjoint cell residual evaluated at the original time `t` on a fixed
positive-count horizon.  Its finite state path is terminal-anchored at `T`;
this is not an all-time or separately sampled adjoint path. -/
def qfbOriginalAdjointClockCellResidual {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  qfbFiniteAdjointCellResidualOnReverse V a start z.2
    (qfbOriginalHorizonDuration (T : ℝ) z.1 k) (k + 1)
    (k + 1 - (realizedJumpClock z.1).count (t : ℝ))
    (qfbOriginalHorizonDuration (T : ℝ) z.1 k
        ((realizedJumpClock z.1).count (t : ℝ)) -
      ((t : ℝ) - (realizedJumpClock z.1).holdingStart
        ((realizedJumpClock z.1).count (t : ℝ))))

/-- Squared running supremum of the finite reversed-cell residual at every
original clock time in `[0,T]`.  This remains an object on the original good
stratum; no new process law is asserted by the definition. -/
def qfbOriginalAdjointClockCellIntervalMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ t ≤ T, ENNReal.ofReal ‖qfbOriginalAdjointClockCellResidual
    V a start T k t z‖ ^ 2

/-- A pathwise interval comparison on each good positive-count stratum.
The original backward interval maximum is bounded by twice its terminal
square plus twice the running reversed-cell maximum.  This exposes precisely
the terminal-increment term that remains for the sharp completed-bracket
maximal estimate; it is not presented as that final `8`/`2*(4BT)^2` bound. -/
theorem qfbOriginalBackwardResidualIntervalMaxSqENN_le_terminal_add_clockCell
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ≤
      2 * ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
        2 * qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z := by
  unfold qfbOriginalBackwardResidualIntervalMaxSqENN
  refine iSup_le fun t => iSup_le fun ht => ?_
  let A : ℝ := qfbOriginalAdjointClockCellResidual V a start T k t z
  have hid : qfbBackwardResidual U V a start (t : ℝ) z =
      qfbBackwardResidual U V a start (T : ℝ) z - A := by
    exact qfbBackwardResidual_eq_terminal_sub_adjointCell_of_counts V a start z hg
      (by positivity : (0 : ℝ) ≤ (T : ℝ)) (by positivity : (0 : ℝ) ≤ (t : ℝ))
      (by exact_mod_cast ht : (t : ℝ) ≤ (T : ℝ)) hcountT rfl
  have hsq : ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2 ≤
      2 * ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 + 2 * ‖A‖ ^ 2 := by
    rw [hid]
    have htriangle := norm_sub_le
      (qfbBackwardResidual U V a start (T : ℝ) z) A
    have hsquare := (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 htriangle
    nlinarith [sq_nonneg (‖qfbBackwardResidual U V a start (T : ℝ) z‖ - ‖A‖)]
  have hy : ENNReal.ofReal ‖A‖ ^ 2 ≤
      qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z := by
    exact le_iSup₂_of_le t ht le_rfl
  calc
    ENNReal.ofReal ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2 =
        ENNReal.ofReal (‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2) :=
      (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    _ ≤ ENNReal.ofReal (2 * ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
        2 * ‖A‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq
    _ = (2 : ℝ≥0∞) * ENNReal.ofReal
          ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
        (2 : ℝ≥0∞) * ENNReal.ofReal ‖A‖ ^ 2 := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
      norm_num
    _ ≤ 2 * ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
        2 * qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z :=
      add_le_add le_rfl (mul_le_mul_right hy 2)

end
end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.PoissonRestart

/-- At original time zero the reversed-cell residual is the terminal residual,
not zero: this is the terminal-anchored endpoint convention used above. -/
theorem qfbOriginalAdjointClockCellResidual_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalAdjointClockCellResidual V a start T k 0 z =
      qfbBackwardResidual U V a start (T : ℝ) z := by
  have hcount0 : (realizedJumpClock z.1).count 0 = 0 :=
    ((realizedJumpClock z.1).count_eq_zero_iff 0).2
      (realizedJumpClock z.1).first_pos
  have hid := qfbBackwardResidual_eq_terminal_sub_adjointCell_of_counts
    V a start z hg (by positivity : (0 : ℝ) ≤ (T : ℝ))
    (by norm_num : (0 : ℝ) ≤ 0) (by positivity : (0 : ℝ) ≤ (T : ℝ)) hcountT hcount0
  rw [qfbBackwardResidual_zero] at hid
  unfold qfbOriginalAdjointClockCellResidual
  simp only [NNReal.coe_zero, hcount0, Nat.sub_zero]
  simp only [Nat.sub_zero] at hid
  linear_combination hid

/-- At the original horizon the reversed-cell residual vanishes. -/
theorem qfbOriginalAdjointClockCellResidual_terminal {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalAdjointClockCellResidual V a start T k T z = 0 := by
  have hid := qfbBackwardResidual_eq_terminal_sub_adjointCell_of_counts
    V a start z hg (by positivity : (0 : ℝ) ≤ (T : ℝ))
    (by positivity : (0 : ℝ) ≤ (T : ℝ)) le_rfl hcountT hcountT
  unfold qfbOriginalAdjointClockCellResidual
  rw [hcountT]
  linear_combination hid

end
end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
