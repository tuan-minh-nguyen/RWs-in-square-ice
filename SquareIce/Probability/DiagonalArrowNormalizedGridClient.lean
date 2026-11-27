/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.DiagonalArrowNormalizedGrid

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# A concrete four-block normalized-bracket client

At acceleration two, four raw grid blocks of length one quarter cover unit
accelerated time.  On the nonconstant diagonal-arrow observable, the actual
normalized Doob bracket is one on each diagonal and zero across axes on one
common full-measure event.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.DiagonalArrowNormalizedGridClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.DiagonalArrowNormalizedGrid

/-- A genuine unit-time, four-block client of the exact terminal grid law. -/
theorem ae_diagonalArrow_fourBlock_terminal (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
      normalizedContinuousWindowGridCovariation
          (Real.sqrt (2 : ℝ)) 0 0 diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 0 (1 / 2 : ℝ≥0) 4 z = 1 ∧
      normalizedContinuousWindowGridCovariation
          (Real.sqrt (2 : ℝ)) 0 1 diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 0 (1 / 2 : ℝ≥0) 4 z = 0 := by
  have hd := normalizedContinuousWindowGridCovariation_diagonal_terminal
    (T := (2 : ℝ≥0)) (by norm_num) 0 start 1 (1 / 4 : ℝ≥0) 4 (by norm_num)
  have ho := normalizedContinuousWindowGridCovariation_offDiagonal_terminal
    (2 : ℝ≥0) start (1 / 4 : ℝ≥0) 4
  norm_num at hd ho
  filter_upwards [hd, ho] with z hz hoz
  exact ⟨hz, hoz⟩

end

end SquareIce.FullPlaneWalk.DiagonalArrowNormalizedGridClient
