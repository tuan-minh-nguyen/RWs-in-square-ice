/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardFiniteReversal
import SquareIce.Probability.RealizedClockFixedTimeReversal
import SquareIce.Probability.DeterministicTimeUnfinishedJump

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# Pathwise fixed-time reversal of the literal backward residual

On a positive realized-count stratum, the literal backward residual is written
using the completed gaps and the unfinished terminal age. Reversing the finite
state path and flipping its steps turns its negative original jump sum into
the adjoint jump sum. The fixed-time clock reversal transports all clipped
holding durations, including both endpoints. These are algebraic identities
on paths; no measure-preservation or bracket statement is made.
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

/-- The literal backward residual on a finite state path, before fixing its
law. Negative original jumps and all clipped compensator occupations are
kept separate. -/
def qfbFiniteBackwardResidualOnPath {U : Rect} {N : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (Z : Fin (N + 1) → Environment × GridOffset U)
    (E : Fin N → Choice) (d : Fin (N + 1) → ℝ) : ℝ :=
  -(∑ j : Fin N, qfbSignedJump V (Z j.castSucc) (E j)) -
    ∑ i : Fin (N + 1), d i * qfbBackwardCompensator U V (Z i)

/-- The compensated adjoint residual on a finite state path. Its jump sum has
the forward (adjoint-trajectory) sign, while its compensator is the literal
backward adjoint rate density. -/
def qfbFiniteAdjointResidualOnPath {U : Rect} {N : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (Z : Fin (N + 1) → Environment × GridOffset U)
    (E : Fin N → Choice) (d : Fin (N + 1) → ℝ) : ℝ :=
  (∑ j : Fin N, qfbSignedJump V (Z j.castSucc) (E j)) -
    ∑ i : Fin (N + 1), d i * qfbBackwardCompensator U V (Z i)

/-- A holding-time expansion of the literal residual, including its
unfinished terminal drift. -/
theorem qfbBackwardResidual_eq_holdingSum (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) {T : ℝ} (hT : 0 ≤ T) :
    qfbBackwardResidual U V a start T z =
      -(qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count T) z.2) -
        (∑ k ∈ Finset.range ((realizedJumpClock z.1).count T),
          (realizedJumpClock z.1).holdingTime k *
            qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 k)) -
        (T - (realizedJumpClock z.1).holdingStart
          ((realizedJumpClock z.1).count T)) *
          qfbBackwardCompensator U V (tiledSkeletonState U a start z.2
            ((realizedJumpClock z.1).count T)) := by
  unfold qfbBackwardResidual
  rw [qfbCurrentOccupation_eq_holdingSum U (qfbBackwardCompensator U V)
    a start z hT]
  simp only [smul_eq_mul]
  ring

/-- At zero completed count the residual has no jump term or completed-gap
occupation; only the unfinished initial-state drift remains. -/
theorem qfbBackwardResidual_count_zero (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) {T : ℝ} (hT : 0 ≤ T)
    (hcount : (realizedJumpClock z.1).count T = 0) :
    qfbBackwardResidual U V a start T z =
      -(T * qfbBackwardCompensator U V (jointTranslate U start a)) := by
  rw [qfbBackwardResidual_eq_holdingSum U V a start z hT, hcount]
  simp [qfbSignedJumpSum, JumpClock.holdingStart, tiledSkeletonState]

/-- On a positive count stratum, the literal residual is exactly the finite
path expression with completed gaps and the clipped terminal age. -/
theorem qfbBackwardResidual_eq_finiteOnPath_of_count_eq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbBackwardResidual U V a start T z =
      qfbFiniteBackwardResidualOnPath V
        (qfbFiniteStatePath U a start z.2 (k + 1))
        (fun j => z.2 j.1)
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1)) := by
  rw [qfbBackwardResidual_eq_holdingSum U V a start z hT, hcount]
  have hhold (j : ℕ) : (realizedJumpClock z.1).holdingTime j = z.1 j := by
    rw [realizedJumpClock_of_good z.1 hg]
    exact DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg j
  have hAge : T - (realizedJumpClock z.1).holdingStart (k + 1) =
      T - ∑ i, (rateTwoClockPrefix k z.1).1 i := by
    rw [← reverseRateTwoClockPrefix_first_holdingAge (k := k) T hg]
    rfl
  have hJ : qfbSignedJumpSum U V a start (k + 1) z.2 =
      ∑ j : Fin (k + 1), qfbSignedJump V
        (qfbFiniteStatePath U a start z.2 (k + 1) j.castSucc) (z.2 j.1) := by
    simpa only [qfbSignedJumpSum, qfbFiniteStatePath, Fin.val_castSucc] using
      (Fin.sum_univ_eq_sum_range
        (fun n => qfbSignedJump V (tiledSkeletonState U a start z.2 n) (z.2 n))
        (k + 1)).symm
  have hOcc :
      (∑ j ∈ Finset.range (k + 1), (realizedJumpClock z.1).holdingTime j *
          qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 j)) +
        (T - (realizedJumpClock z.1).holdingStart (k + 1)) *
          qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 (k + 1)) =
      ∑ i : Fin (k + 1 + 1),
        clippedHoldingTimes T (rateTwoClockPrefix k z.1) i *
          qfbBackwardCompensator U V
            (qfbFiniteStatePath U a start z.2 (k + 1) i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [clippedHoldingTimes, Fin.snoc_castSucc, Fin.snoc_last,
      rateTwoClockPrefix, qfbFiniteStatePath, Fin.val_castSucc, Fin.val_last]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => z.1 j * qfbBackwardCompensator U V
        (tiledSkeletonState U a start z.2 j)) (k + 1)]
    simp_rw [hhold]
    rw [hAge]
    rfl
  unfold qfbFiniteBackwardResidualOnPath
  rw [← hJ, ← hOcc]
  ring

/-- Simultaneous reversal of the finite path, step choices, and clipped
holding times identifies the literal backward residual with the compensated
adjoint residual.  This is a pointwise algebraic statement on the exact
terminal-anchored reversed path. -/
theorem qfbFiniteResidual_reverse (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) {k : ℕ} (T : ℝ) (p : ClockPrefix k) :
    qfbFiniteBackwardResidualOnPath V
        (qfbFiniteStatePath U a start C (k + 1))
        (fun j => C j.1) (clippedHoldingTimes T p) =
      qfbFiniteAdjointResidualOnPath V
        (qfbFiniteStatePath U (tiledSkeletonState U a start C (k + 1)) 0
          (qfbReverseChoices (k + 1) C) (k + 1))
        (fun j => qfbReverseChoices (k + 1) C j.1)
        (clippedHoldingTimes T (reverseClockPrefix T p)) := by
  rw [qfbFiniteStatePath_reverse U a start C (k + 1)]
  let Z := qfbFiniteStatePath U a start C (k + 1)
  let R := qfbReverseChoices (k + 1) C
  have hstep (j : Fin (k + 1)) : Z j.castSucc.rev =
      jointTranslate U (spatialJump (C j.rev.1)) (Z j.rev.castSucc) := by
    rw [Fin.rev_castSucc]
    simpa only [Z, qfbFiniteStatePath, Fin.val_succ, Fin.val_castSucc] using
      tiledSkeletonState_succ_eq_jointTranslate U a start C j.rev.1
  have hR (j : Fin (k + 1)) : R j.1 = qfbFlipChoice (C j.rev.1) := by
    simp only [R, qfbReverseChoices, j.isLt, ↓reduceIte, Fin.val_rev]
    have hindex : k + 1 - 1 - j.1 = k + 1 - (j.1 + 1) := by omega
    rw [hindex]
  have hJump (j : Fin (k + 1)) :
      qfbSignedJump V ((Z ∘ Fin.rev) j.castSucc) (R j.1) =
        -qfbSignedJump V (Z j.rev.castSucc) (C j.rev.1) := by
    rw [Function.comp_apply, hR, hstep]
    exact qfbSignedJump_flip_at_forwardSucc U V (Z j.rev.castSucc) (C j.rev.1)
  have hJumpSum :
      (∑ j : Fin (k + 1),
        qfbSignedJump V ((Z ∘ Fin.rev) j.castSucc) (R j.1)) =
      -(∑ j : Fin (k + 1), qfbSignedJump V (Z j.castSucc) (C j.1)) := by
    calc
      _ = ∑ j : Fin (k + 1),
          -qfbSignedJump V (Z j.rev.castSucc) (C j.rev.1) := by
        apply Finset.sum_congr rfl
        intro j _hj
        exact hJump j
      _ = -(∑ j : Fin (k + 1),
          qfbSignedJump V (Z j.rev.castSucc) (C j.rev.1)) := by
        rw [Finset.sum_neg_distrib]
      _ = _ := by
        congr 1
        exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k + 1)))
          (fun j : Fin (k + 1) => qfbSignedJump V (Z j.castSucc) (C j.1))
  have hOcc :
      (∑ i : Fin (k + 1 + 1), clippedHoldingTimes T (reverseClockPrefix T p) i *
        qfbBackwardCompensator U V ((Z ∘ Fin.rev) i)) =
      ∑ i : Fin (k + 1 + 1), clippedHoldingTimes T p i *
        qfbBackwardCompensator U V (Z i) := by
    simpa only [Function.comp_apply] using
      sum_clippedHoldingTimes_reverse_mul T p
        (fun i => qfbBackwardCompensator U V (Z i))
  unfold qfbFiniteBackwardResidualOnPath qfbFiniteAdjointResidualOnPath
  change -(∑ j : Fin (k + 1), qfbSignedJump V (Z j.castSucc) (C j.1)) -
      (∑ i : Fin (k + 1 + 1), clippedHoldingTimes T p i *
        qfbBackwardCompensator U V (Z i)) =
    (∑ j : Fin (k + 1), qfbSignedJump V ((Z ∘ Fin.rev) j.castSucc) (R j.1)) -
      ∑ i : Fin (k + 1 + 1), clippedHoldingTimes T (reverseClockPrefix T p) i *
        qfbBackwardCompensator U V ((Z ∘ Fin.rev) i)
  rw [hJumpSum, hOcc]

/-- On the actual positive-count stratum, the literal backward residual on
`z` is the compensated adjoint residual on the terminal-anchored reversed
path with the reversed realized clock prefix. -/
theorem qfbBackwardResidual_eq_reversedAdjoint_of_count_eq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbBackwardResidual U V a start T z =
      qfbFiniteAdjointResidualOnPath V
        (qfbFiniteStatePath U (tiledSkeletonState U a start z.2 (k + 1)) 0
          (qfbReverseChoices (k + 1) z.2) (k + 1))
        (fun j => qfbReverseChoices (k + 1) z.2 j.1)
        (clippedHoldingTimes T
          (reverseClockPrefix T (rateTwoClockPrefix k z.1))) := by
  rw [qfbBackwardResidual_eq_finiteOnPath_of_count_eq_succ U V a start z hg hT hcount]
  exact qfbFiniteResidual_reverse U V a start z.2 T (rateTwoClockPrefix k z.1)

/-- At horizon zero the literal residual vanishes on every realized path,
including the fallback clock off the good fibre. -/
theorem qfbBackwardResidual_zero (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) : qfbBackwardResidual U V a start 0 z = 0 := by
  have hcount : (realizedJumpClock z.1).count 0 = 0 :=
    ((realizedJumpClock z.1).count_eq_zero_iff 0).2
      (realizedJumpClock z.1).first_pos
  simp [qfbBackwardResidual, qfbCurrentOccupation, qfbSignedJumpSum, hcount]

/-- The exact backward residual/bracket comparison at horizon zero.  Both
sides vanish directly, with no measurability or boundedness assumption on the
current. -/
theorem integral_qfbBackwardResidual_sq_eq_bracketOccupation_zero
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ) (start : Lattice) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U V q.1 start 0 q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) =
    (tiledAnnealedOccupation D U
      (fun a => (qfbBackwardBracketDensity U V a : ℂ)) start 0).re := by
  simp [qfbBackwardResidual_zero, tiledAnnealedOccupation]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
