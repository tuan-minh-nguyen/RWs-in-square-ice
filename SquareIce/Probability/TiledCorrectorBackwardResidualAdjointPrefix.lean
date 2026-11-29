/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardResidualAdjoint
import SquareIce.Probability.TiledCorrectorBackwardFixedTimePath

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Finite-prefix interface for the adjoint fixed-time moment

On a positive realized-count stratum, both the adjoint residual and its
backward bracket occupation depend only on the completed finite state path,
its choices, and the clipped clock prefix. These formulas let the joint
finite-prefix law reversal transport the exact full-path second-moment theorem
in `TiledCorrectorBackwardResidualAdjoint`; no infinite-clock tail is needed.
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

/-- Actual occupation expressed using only the positive-count finite path and
clipped clock prefix. -/
theorem qfbCurrentOccupation_eq_finiteOnPath_of_count_eq_succ (U : Rect)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbCurrentOccupation U Φ a start T z =
      ∑ i : Fin (k + 1 + 1),
        clippedHoldingTimes T (rateTwoClockPrefix k z.1) i *
          Φ (qfbFiniteStatePath U a start z.2 (k + 1) i) := by
  rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z hT, hcount]
  have hhold (j : ℕ) : (realizedJumpClock z.1).holdingTime j = z.1 j := by
    rw [realizedJumpClock_of_good z.1 hg]
    exact DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg j
  have hAge : T - (realizedJumpClock z.1).holdingStart (k + 1) =
      T - ∑ i, (rateTwoClockPrefix k z.1).1 i := by
    rw [← reverseRateTwoClockPrefix_first_holdingAge (k := k) T hg]
    rfl
  simp only [smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  simp only [clippedHoldingTimes, Fin.snoc_castSucc, Fin.snoc_last,
    rateTwoClockPrefix, qfbFiniteStatePath, Fin.val_castSucc, Fin.val_last]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => z.1 j * Φ (tiledSkeletonState U a start z.2 j)) (k + 1)]
  simp_rw [hhold]
  rw [hAge]
  simp only [rateTwoClockPrefix]

/-- The adjoint residual on a positive-count stratum is exactly m2's finite
compensated residual on the unchanged finite path. -/
theorem qfbAdjointResidual_eq_finiteOnPath_of_count_eq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbAdjointResidual U V a start T z =
      qfbFiniteAdjointResidualOnPath V
        (qfbFiniteStatePath U a start z.2 (k + 1))
        (fun j => z.2 j.1)
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1)) := by
  have hJ : qfbSignedJumpSum U V a start (k + 1) z.2 =
      ∑ j : Fin (k + 1), qfbSignedJump V
        (qfbFiniteStatePath U a start z.2 (k + 1) j.castSucc) (z.2 j.1) := by
    simpa only [qfbSignedJumpSum, qfbFiniteStatePath, Fin.val_castSucc] using
      (Fin.sum_univ_eq_sum_range
        (fun n => qfbSignedJump V (tiledSkeletonState U a start z.2 n) (z.2 n))
        (k + 1)).symm
  unfold qfbAdjointResidual qfbFiniteAdjointResidualOnPath
  rw [hcount, hJ, qfbCurrentOccupation_eq_finiteOnPath_of_count_eq_succ
    U (qfbBackwardCompensator U V) a start z hg hT hcount]

/-- Finite-path backward bracket occupation, with the same clipped durations
as the compensated adjoint residual. -/
def qfbFiniteBackwardBracketOccupationOnPath {U : Rect} {N : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (Z : Fin (N + 1) → Environment × GridOffset U) (d : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), d i * qfbBackwardBracketDensity U V (Z i)

/-- On a positive-count stratum the actual bracket occupation is precisely the
finite-path expression; no extension of the clock prefix occurs. -/
theorem qfbBackwardBracketOccupation_eq_finiteOnPath_of_count_eq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z =
      qfbFiniteBackwardBracketOccupationOnPath V
        (qfbFiniteStatePath U a start z.2 (k + 1))
        (clippedHoldingTimes T (rateTwoClockPrefix k z.1)) := by
  exact qfbCurrentOccupation_eq_finiteOnPath_of_count_eq_succ
    U (qfbBackwardBracketDensity U V) a start z hg hT hcount

/-- Real-horizon form of the exact adjoint second-moment identity. -/
theorem integral_qfbAdjointResidual_sq_eq_occupation_of_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z, (qfbAdjointResidual U V a start T z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫ z, qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z
      ∂qfbAdjointClockSkeletonLaw U a start := by
  let s : ℝ≥0 := ⟨T, hT⟩
  exact integral_qfbAdjointResidual_sq_eq_occupation V hB a start s

/-- The literal tiled current satisfies the fixed-time adjoint identity with
its already-proved deterministic common bound. -/
theorem integral_qfbAdjointResidual_sq_tiled_eq_occupation
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ z, (qfbAdjointResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
      a start T z) ^ 2 ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫ z, qfbCurrentOccupation U (qfbBackwardBracketDensity U
      (tiledArrowWeightedOriginCurrent G U ν hν P)) a start T z
      ∂qfbAdjointClockSkeletonLaw U a start := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  exact integral_qfbAdjointResidual_sq_eq_occupation_of_nonneg
    (tiledArrowWeightedOriginCurrent G U ν hν P) hB a start hT

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- On the zero-count stratum any observable's occupation is `T` times its
value at the initial augmented state. -/
theorem qfbCurrentOccupation_of_count_zero_adjointInterface (U : Rect)
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)
    {T : ℝ} (hT : 0 ≤ T) (hcount : (realizedJumpClock z.1).count T = 0) :
    qfbCurrentOccupation U Φ a start T z = T * Φ (jointTranslate U start a) := by
  rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z hT, hcount]
  simp [JumpClock.holdingStart, tiledSkeletonState]

/-- Zero-count adjoint residual: no jump term, only unfinished initial drift.
This does not assert a zero-count second-moment/bracket identity. -/
theorem qfbAdjointResidual_of_count_zero (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)
    {T : ℝ} (hT : 0 ≤ T) (hcount : (realizedJumpClock z.1).count T = 0) :
    qfbAdjointResidual U V a start T z =
      -(T * qfbBackwardCompensator U V (jointTranslate U start a)) := by
  unfold qfbAdjointResidual
  rw [hcount, qfbCurrentOccupation_of_count_zero_adjointInterface
    U (qfbBackwardCompensator U V) a start z hT hcount]
  simp [qfbSignedJumpSum]

/-- Zero-count backward bracket occupation, kept separate from the residual
square because their zero-count expectations are generally different. -/
theorem qfbBackwardBracketOccupation_of_count_zero (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)
    {T : ℝ} (hT : 0 ≤ T) (hcount : (realizedJumpClock z.1).count T = 0) :
    qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z =
      T * qfbBackwardBracketDensity U V (jointTranslate U start a) := by
  exact qfbCurrentOccupation_of_count_zero_adjointInterface
    U (qfbBackwardBracketDensity U V) a start z hT hcount

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
