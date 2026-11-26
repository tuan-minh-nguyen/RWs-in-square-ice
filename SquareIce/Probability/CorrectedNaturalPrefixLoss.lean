/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The collision criterion and concrete counterexample are new native work.
-/
import SquareIce.Probability.CorrectedNaturalNormalizedGridOccupation
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Lost strict-prefix information in a corrected-natural path

A prefix reconstruction implies pointwise injectivity of the corrected path on
every good count stratum, fibred over the strict real-time past.  This module
records that elementary but exact obstruction.  Its native client uses the
nonconstant local-arrow observable on the deterministic diagonal environment,
not the zero observable.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient

/-- A collision of corrected paths on one good positive-count stratum rules
out the literal strict-prefix reconstruction whenever the two real-time pasts
differ.  Measurability and the count-stratum field play no role in this
necessary injectivity condition. -/
theorem not_correctedNaturalPrefixReconstruction_of_collision
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} {a : ℕ} {z w : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s (a + 1))
    (hw : w ∈ goodRealTimeStratum s (a + 1))
    (hpath : correctedPastPath i F ω start s z =
      correctedPastPath i F ω start s w)
    (hpast : realTimePast a z ≠ realTimePast a w) :
    CorrectedNaturalPrefixReconstruction i F ω start s → False := by
  intro R
  apply hpast
  have hz' := R.reconstruct_eq_realTimePast hz
  have hw' := R.reconstruct_eq_realTimePast hw
  exact hz'.symm.trans ((congrArg (R.reconstruct a) hpath).trans hw')

/-- The local east arrow, bundled with its native measurability and unit
bound.  It is deliberately not the zero observable. -/
def diagonalArrowObservable : BoundedObservable where
  toFun η := (arrow 0 η 0 : ℂ)
  measurable := measurable_arrowComplex 0 0
  bound := 1
  norm_le η := by rw [norm_arrowComplex]

private lemma translate_diagonal (z : Lattice) :
    translate z exitVisibilityDiagonalEnvironment =
      exitVisibilityDiagonalEnvironment := by
  ext x <;>
    simp [SquareIce.translate, exitVisibilityDiagonalEnvironment,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight]

private lemma environmentSeen_diagonal (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    environmentSeen exitVisibilityDiagonalEnvironment start C n =
      exitVisibilityDiagonalEnvironment := by
  exact translate_diagonal _

/-- The local-arrow observable is one on the diagonal environment. -/
theorem diagonalArrowObservable_diagonal :
    diagonalArrowObservable.toFun exitVisibilityDiagonalEnvironment = 1 := by
  norm_num [diagonalArrowObservable, exitVisibilityDiagonalEnvironment,
    InfiniteVolume.arrow, SquareIce.arrowOfHeight, SquareIce.diagonalHeight]

/-- The same native observable is minus one on the reversed diagonal
environment. -/
theorem diagonalArrowObservable_reverse_diagonal :
    diagonalArrowObservable.toFun (SquareIce.reverse exitVisibilityDiagonalEnvironment) = -1 := by
  norm_num [diagonalArrowObservable, exitVisibilityDiagonalEnvironment,
    InfiniteVolume.arrow, SquareIce.reverse, SquareIce.arrowOfHeight,
    SquareIce.diagonalHeight]

/-- Concrete nonconstancy of the bounded observable used in the collision
client. -/
theorem diagonalArrowObservable_nonconstant :
    diagonalArrowObservable.toFun exitVisibilityDiagonalEnvironment ≠
      diagonalArrowObservable.toFun (SquareIce.reverse exitVisibilityDiagonalEnvironment) := by
  rw [diagonalArrowObservable_diagonal, diagonalArrowObservable_reverse_diagonal]
  norm_num

private lemma generator_diagonalArrowObservable :
    complexEnvironmentGenerator diagonalArrowObservable.toFun
      exitVisibilityDiagonalEnvironment = 0 := by
  rw [complexEnvironmentGenerator_eq_choices]
  apply Finset.sum_eq_zero
  intro c _hc
  rw [translate_diagonal, diagonalArrowObservable_diagonal]
  simp

private lemma continuousCorrectedDrift_diagonalArrowObservable
    (start : Lattice) (C : ℕ → Choice) (n : ℕ) (i: Axis) :
    continuousCorrectedDrift i diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start C n =
      exitVisibilityDiagonalDrift i := by
  rw [continuousCorrectedDrift, environmentSeen_diagonal,
    generator_diagonalArrowObservable, add_zero]
  fin_cases i <;>
    norm_num [exitVisibilityDiagonalDrift, drift,
      exitVisibilityDiagonalEnvironment, InfiniteVolume.arrow,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight, InfiniteVolume.step]

/-- On the diagonal client, the nonconstant local-arrow observable gives the
same drifted raw-walk formula as a constant unit corrector.  Its endpoint
corrector terms cancel; the raw displacement remains present. -/
theorem continuousCorrectedProcess_diagonalArrowObservable
    (start : Lattice) (clock : JumpClock) (i : Axis) (C : ℕ → Choice) (t : ℝ) :
    continuousCorrectedProcess clock i diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start C t =
      latticeCoordinate i (displacement start C (clock.count t)) -
        (t : ℂ) * exitVisibilityDiagonalDrift i := by
  unfold continuousCorrectedProcess continuousCorrectedState
  simp only [environmentSeen_diagonal, diagonalArrowObservable_diagonal,
    add_sub_cancel_right]
  have hint : (fun u => continuousCorrectedDrift i diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start C (clock.count u)) =
      fun _ => exitVisibilityDiagonalDrift i := by
    funext u
    exact continuousCorrectedDrift_diagonalArrowObservable start C (clock.count u) i
  rw [hint]
  simp

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
