/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardResidualAnnealed
import SquareIce.Probability.TiledCorrectorBackwardTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Fixed-time adjoint residual moment through deterministic arrow reversal

For a frozen augmented state, reversing its arrows turns the ordinary outgoing
kernel into the adjoint kernel. This uses no invariance of the environment law.
The forward fixed-time optional-stopping theorem consequently gives the exact
fixed-time second-moment identity for the adjoint compensated residual. The
literal backward residual on the original path still requires the separate
joint clock/trajectory reversal.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Reverse all arrows of an augmented state and leave its grid offset fixed. -/
def qfbJointReverse {U : Rect} (a : Environment × GridOffset U) :
    Environment × GridOffset U := (SquareIce.reverse a.1, a.2)

/-- Transport a current along deterministic arrow reversal. -/
def qfbReverseCurrent {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) :
    Axis → (Environment × GridOffset U) → ℝ :=
  fun i a => V i (qfbJointReverse a)

@[simp] theorem qfbJointReverse_reverse {U : Rect}
    (a : Environment × GridOffset U) :
    qfbJointReverse (qfbJointReverse a) = a := by
  exact Prod.ext (SquareIce.reverse_reverse a.1) rfl

@[simp] theorem qfbJointReverse_jointTranslate (U : Rect) (z : Lattice)
    (a : Environment × GridOffset U) :
    qfbJointReverse (jointTranslate U z a) = jointTranslate U z (qfbJointReverse a) := by
  rfl

@[simp] theorem qfbJointReverse_tiledSkeletonState (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    qfbJointReverse (tiledSkeletonState U a start C k) =
      tiledSkeletonState U (qfbJointReverse a) start C k := by
  rfl

/-- The ordinary forward rate after arrow reversal is the adjoint forward rate. -/
theorem currentForwardRate_reverse_eq_qfbAdjointForwardRate (U : Rect) (i : Axis)
    (a : Environment × GridOffset U) :
    currentForwardRate (qfbJointReverse a).1 0 i = qfbAdjointForwardRate U i a := by
  simp [qfbJointReverse, qfbAdjointForwardRate, currentForwardRate,
    currentBackwardRate, jointTranslate]
  ring

/-- The ordinary backward rate after arrow reversal is the adjoint backward rate. -/
theorem currentBackwardRate_reverse_eq_qfbAdjointBackwardRate (U : Rect) (i : Axis)
    (a : Environment × GridOffset U) :
    currentBackwardRate (qfbJointReverse a).1 0 i = qfbAdjointBackwardRate U i a := by
  simp [qfbJointReverse, qfbAdjointBackwardRate, currentForwardRate,
    currentBackwardRate, jointTranslate]

/-- Every ordinary outgoing rate at a reversed state is the adjoint rate. -/
theorem currentRate_reverse_eq_qfbAdjointRate (U : Rect)
    (a : Environment × GridOffset U) (c : Choice) :
    currentRate (qfbJointReverse a).1 0 c = qfbAdjointRate U a c := by
  rcases c with ⟨i, b⟩
  cases b
  · exact currentBackwardRate_reverse_eq_qfbAdjointBackwardRate U i a
  · exact currentForwardRate_reverse_eq_qfbAdjointForwardRate U i a

/-- Frozen-state adjoint choices are ordinary choices in the reversed environment. -/
theorem qfbAdjointChoicePMF_jointTranslate_eq_choicePMF_reverse (U : Rect)
    (a : Environment × GridOffset U) (z : Lattice) :
    qfbAdjointChoicePMF U (jointTranslate U z a) = choicePMF (SquareIce.reverse a.1) z := by
  ext c
  rw [qfbAdjointChoicePMF_apply, choicePMF_apply]
  apply congrArg (fun r : ℝ => ENNReal.ofReal (r / 2))
  have h := currentRate_reverse_eq_qfbAdjointRate U (jointTranslate U z a) c
  change currentRate (translate z (SquareIce.reverse a.1)) 0 c = _ at h
  exact h.symm.trans (currentRate_translate (SquareIce.reverse a.1) z c).symm

/-- The adjoint outgoing PMF at the initial translated state is the ordinary
outgoing PMF of the reversed environment. -/
theorem qfbAdjointChoicePMF_initial_eq_choicePMF_reverse (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    qfbAdjointChoicePMF U (jointTranslate U start a) =
      choicePMF (SquareIce.reverse a.1) start :=
  qfbAdjointChoicePMF_jointTranslate_eq_choicePMF_reverse U a start

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Every history-dependent adjoint next-choice kernel is the ordinary kernel
in the reversed environment. -/
theorem qfbAdjointNextChoiceKernel_eq_reverse (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    qfbAdjointNextChoiceKernel U a start k =
      nextChoiceKernel (SquareIce.reverse a.1) start k := by
  ext h A
  change (qfbAdjointChoicePMF U
      (jointTranslate U (prefixState start h) a)).toMeasure A =
    (choicePMF (SquareIce.reverse a.1) (prefixState start h)).toMeasure A
  rw [qfbAdjointChoicePMF_jointTranslate_eq_choicePMF_reverse]

/-- The full adjoint skeleton law is the ordinary skeleton law in the reversed
frozen environment. No stationarity or reversal invariance is used. -/
theorem qfbAdjointSkeletonLaw_eq_reverse (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    qfbAdjointSkeletonLaw U a start = skeletonLaw (SquareIce.reverse a.1) start := by
  unfold qfbAdjointSkeletonLaw skeletonLaw
  rw [qfbAdjointChoicePMF_initial_eq_choicePMF_reverse]
  congr 1
  funext k
  exact qfbAdjointNextChoiceKernel_eq_reverse U a start k

/-- Product with the same independent rate-two clock preserves the exact law equality. -/
theorem qfbAdjointClockSkeletonLaw_eq_dynkin_reverse (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    qfbAdjointClockSkeletonLaw U a start =
      dynkinQuenchedClockSkeletonLaw (SquareIce.reverse a.1) start := by
  unfold qfbAdjointClockSkeletonLaw dynkinQuenchedClockSkeletonLaw
  rw [qfbAdjointSkeletonLaw_eq_reverse]

/-- The adjoint law is also the forward theorem's canonical independent quenched
law in the reversed frozen environment. -/
theorem qfbAdjointClockSkeletonLaw_eq_independent_reverse (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    qfbAdjointClockSkeletonLaw U a start =
      independentQuenchedLaw (SquareIce.reverse a.1) start := by
  rw [qfbAdjointClockSkeletonLaw_eq_dynkin_reverse,
    independentQuenchedLaw_eq_dynkin]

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

@[simp] theorem qfbReverseCurrent_apply_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (i : Axis)
    (a : Environment × GridOffset U) :
    qfbReverseCurrent V i (qfbJointReverse a) = V i a := by
  simp [qfbReverseCurrent]

@[simp] theorem qfbCurrentTranslate_reverseCurrent_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (z : Lattice) (i : Axis)
    (a : Environment × GridOffset U) :
    qfbCurrentTranslate (qfbReverseCurrent V) z i (qfbJointReverse a) =
      qfbCurrentTranslate V z i a := by
  simp [qfbCurrentTranslate, qfbReverseCurrent]

@[simp] theorem qfbSignedJump_reverseCurrent_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (c : Choice) :
    qfbSignedJump (qfbReverseCurrent V) (qfbJointReverse a) c =
      qfbSignedJump V a c := by
  rcases c with ⟨i, b⟩
  cases b <;> simp [qfbSignedJump]

/-- The forward compensator transported by arrow reversal is the literal
backward compensator. -/
theorem qfbForwardCompensator_reverseCurrent_reverse (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    qfbForwardCompensator U (qfbReverseCurrent V) (qfbJointReverse a) =
      qfbBackwardCompensator U V a := by
  unfold qfbForwardCompensator qfbBackwardCompensator
  apply Finset.sum_congr rfl
  intro i _hi
  rw [currentForwardRate_reverse_eq_qfbAdjointForwardRate,
    currentBackwardRate_reverse_eq_qfbAdjointBackwardRate,
    qfbReverseCurrent_apply_reverse, qfbCurrentTranslate_reverseCurrent_reverse]

/-- The forward bracket transported by arrow reversal is the literal backward
bracket density. -/
theorem qfbForwardBracketDensity_reverseCurrent_reverse (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    qfbForwardBracketDensity U (qfbReverseCurrent V) (qfbJointReverse a) =
      qfbBackwardBracketDensity U V a := by
  unfold qfbForwardBracketDensity qfbBackwardBracketDensity
  apply Finset.sum_congr rfl
  intro i _hi
  rw [currentForwardRate_reverse_eq_qfbAdjointForwardRate,
    currentBackwardRate_reverse_eq_qfbAdjointBackwardRate,
    qfbReverseCurrent_apply_reverse, qfbCurrentTranslate_reverseCurrent_reverse]

/-- Signed jump sums agree along the same choices after deterministic arrow
reversal; this is not a time-reversal assertion. -/
theorem qfbSignedJumpSum_reverseCurrent_reverse (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) (C : ℕ → Choice) :
    qfbSignedJumpSum U (qfbReverseCurrent V) (qfbJointReverse a) start N C =
      qfbSignedJumpSum U V a start N C := by
  unfold qfbSignedJumpSum
  apply Finset.sum_congr rfl
  intro k _hk
  rw [← qfbJointReverse_tiledSkeletonState U a start C k,
    qfbSignedJump_reverseCurrent_reverse]

/-- The ordinary occupation after arrow reversal is the occupation of the
literal backward compensator on the unchanged state. -/
theorem qfbCurrentOccupation_reverseCurrent_backwardCompensator (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ) (z : QuenchedSpace) :
    qfbCurrentOccupation U (qfbForwardCompensator U (qfbReverseCurrent V))
        (qfbJointReverse a) start T z =
      qfbCurrentOccupation U (qfbBackwardCompensator U V) a start T z := by
  unfold qfbCurrentOccupation
  apply integral_congr_ae
  filter_upwards [] with u
  change qfbForwardCompensator U (qfbReverseCurrent V)
      (tiledSkeletonState U (qfbJointReverse a) start z.2
        ((realizedJumpClock z.1).count u)) =
    qfbBackwardCompensator U V (tiledSkeletonState U a start z.2
      ((realizedJumpClock z.1).count u))
  rw [← qfbJointReverse_tiledSkeletonState U a start z.2
    ((realizedJumpClock z.1).count u), qfbForwardCompensator_reverseCurrent_reverse]

/-- The ordinary bracket occupation after arrow reversal is the literal
backward bracket occupation on the unchanged state. -/
theorem qfbCurrentOccupation_reverseCurrent_backwardBracket (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ) (z : QuenchedSpace) :
    qfbCurrentOccupation U (qfbForwardBracketDensity U (qfbReverseCurrent V))
        (qfbJointReverse a) start T z =
      qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z := by
  unfold qfbCurrentOccupation
  apply integral_congr_ae
  filter_upwards [] with u
  change qfbForwardBracketDensity U (qfbReverseCurrent V)
      (tiledSkeletonState U (qfbJointReverse a) start z.2
        ((realizedJumpClock z.1).count u)) =
    qfbBackwardBracketDensity U V (tiledSkeletonState U a start z.2
      ((realizedJumpClock z.1).count u))
  rw [← qfbJointReverse_tiledSkeletonState U a start z.2
    ((realizedJumpClock z.1).count u), qfbForwardBracketDensity_reverseCurrent_reverse]

/-- Compensated residual on the adjoint trajectory, with its positive signed
jump sum and literal backward compensator. It is not defined to be the literal
backward residual on the original path. -/
def qfbAdjointResidual (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) : ℝ :=
  qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count T) z.2 -
    qfbCurrentOccupation U (qfbBackwardCompensator U V) a start T z

/-- Arrow reversal identifies the ordinary forward residual with the adjoint
residual on the same clock and choice coordinates. -/
theorem qfbForwardResidual_reverseCurrent_reverse (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ) (z : QuenchedSpace) :
    qfbForwardResidual U (qfbReverseCurrent V) (qfbJointReverse a) start T z =
      qfbAdjointResidual U V a start T z := by
  unfold qfbForwardResidual qfbAdjointResidual
  rw [qfbSignedJumpSum_reverseCurrent_reverse,
    qfbCurrentOccupation_reverseCurrent_backwardCompensator]

/-- The adjoint residual vanishes at zero time, including the unfinished drift. -/
theorem qfbAdjointResidual_apply_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) :
    qfbAdjointResidual U V a start 0 z = 0 := by
  rw [← qfbForwardResidual_reverseCurrent_reverse, qfbForwardResidual_apply_zero]

/-- Exact fixed-time adjoint residual/bracket identity for positive horizon.
Only a bound on the current is required; the environment law is absent. -/
theorem integral_qfbAdjointResidual_sq_eq_occupation_pos {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, (qfbAdjointResidual U V a start (s : ℝ) z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫ z, qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start (s : ℝ) z
      ∂qfbAdjointClockSkeletonLaw U a start := by
  have hW : ∀ i b, ‖qfbReverseCurrent V i b‖ ≤ B := by
    intro i b
    exact hB i (qfbJointReverse b)
  have h : (∫ z, (qfbAdjointResidual U V a start (s : ℝ) z) ^ 2
      ∂independentQuenchedLaw (qfbJointReverse a).1 start) =
    ∫ z, qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start (s : ℝ) z
      ∂independentQuenchedLaw (qfbJointReverse a).1 start := by
    have h0 := integral_qfbForwardResidual_sq_eq_occupation (U := U)
      (qfbReverseCurrent V) hW (qfbJointReverse a) start hs
    simpa only [qfbForwardResidual_reverseCurrent_reverse,
      qfbCurrentOccupation_reverseCurrent_backwardBracket] using h0
  rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
  exact h

/-- Exact fixed-time adjoint residual/bracket identity at every nonnegative
horizon. The zero case is proved directly and imposes no positive-time premise. -/
theorem integral_qfbAdjointResidual_sq_eq_occupation {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    (∫ z, (qfbAdjointResidual U V a start (s : ℝ) z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫ z, qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start (s : ℝ) z
      ∂qfbAdjointClockSkeletonLaw U a start := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with hs | hs
  · have hs0 : s = 0 := hs.symm
    subst s
    simp [qfbAdjointResidual_apply_zero, qfbCurrentOccupation]
  · exact integral_qfbAdjointResidual_sq_eq_occupation_pos V hB a start hs

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
