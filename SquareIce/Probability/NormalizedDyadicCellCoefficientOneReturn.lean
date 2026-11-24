/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.NormalizedDyadicCellRectangleFubini
import SquareIce.Analysis.NormalizedGridRateOneCellBound

/-!
# Fubini-free coefficient-one return for actual sampled-cell laws

The rectangle Fubini and compact-local envelope theorems for the literal
bounded-covariant sampled-cell law discharge every analytic premise of the
native coefficient-one return.  Only the pointwise native finite-cell estimate
on the focal slit remains.  The normalized dyadic specialization retains its
almost-sure component-finiteness premise.

This is a fixed-cell/fixed-normalization estimate.  It supplies no native slit
estimate, changing-cell or scale-uniform bound, physical response, or QIP.
-/

set_option maxHeartbeats 800000

open Set Function Matrix Complex Filter
open scoped Topology BigOperators ComplexOrder InnerProductSpace
open MeasureTheory ProbabilityTheory
open SquareIce Components CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.JoukowskiTwoConstants
open SquareIce.Analysis.NormalizedExpectedCellContinuation
open SquareIce.Analysis.NormalizedGridRateOneCellBound
open SquareIce.Analysis.NormalizedDyadicCellEnvelopes

namespace SquareIce.ComponentBandBridge.ComponentNormalized

noncomputable section

private abbrev gridDatumIndex :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

/-- The outer-layer constant for the literal bounded-covariant sampled-cell
law.  Its compact `L¹` envelope is supplied by the actual law, not by a new
analytic hypothesis. -/
noncomputable def boundedCovariantRateOneOuterErrorBound
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (x : Lattice) (w : gridDatumIndex → ℝ) (i j : gridDatumIndex) : ℝ :=
  let _ : IsProbabilityMeasure (boundedCovariantCellLaw D G U x) :=
    isProbabilityMeasure_boundedCovariantCellLaw D G U x
  rateOneOuterErrorBound U (boundedCovariantCellLaw D G U x) w
    (fun i j => compactL1Dominated_gridCoarseContinuation_boundedCovariantCellLaw
      D G U x i j) i j

/-- **Actual sampled-cell coefficient-one return, with no Fubini premise.**
For the literal bounded-covariant cell law, the sole remaining error input is
the displayed pointwise native finite-cell minimizer bound on the focal slit.
The outer layer is bounded by the compact-local envelope of that same law. -/
theorem normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le_boundedCovariantCellLaw
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (x : Lattice) (w : gridDatumIndex → ℝ) (i j : gridDatumIndex) {ε : ℝ}
    (hpoint : ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y, ∀ h,
      |w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
        (Rect.streamOperator U h) (FiniteCell.Grid.datumConstant U)
        (Rect.potZero U) (Rect.solZero U) i j * w j -
        (1 : Matrix gridDatumIndex gridDatumIndex ℝ) i j| ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix U (boundedCovariantCellLaw D G U x) w (1 : ℂ) -
      (1 : Matrix gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤
      ε ^ (1 - Real.log 3 / Real.log (7 / 2 : ℝ)) *
        (boundedCovariantRateOneOuterErrorBound D G U x w i j) ^
          (Real.log 3 / Real.log (7 / 2 : ℝ)) := by
  let _ : IsProbabilityMeasure (boundedCovariantCellLaw D G U x) :=
    isProbabilityMeasure_boundedCovariantCellLaw D G U x
  unfold boundedCovariantRateOneOuterErrorBound
  exact normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le_of_pointwise_nativeCoarse
    U (boundedCovariantCellLaw D G U x) w
    (fun i j z hz =>
      aestronglyMeasurable_gridCoarseContinuation_boundedCovariantCellLaw
        D G U x i j hz)
    (fun i j => compactL1Dominated_gridCoarseContinuation_boundedCovariantCellLaw
      D G U x i j)
    (fun i j z₁ z₂ hzw =>
      rectangleFubiniIntegrable_gridCoarseContinuation_boundedCovariantCellLaw
        D G U x i j z₁ z₂ hzw)
    i j hpoint

/-- The same Fubini-free return for the literal normalized dyadic sampled-cell
law.  The exact `hfinite` premise is retained; no additional rectangle-side or
outer-envelope hypothesis is needed. -/
theorem normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le_dyadicNormalizedCellLaw
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (U : Rect)
    (w : gridDatumIndex → ℝ) (i j : gridDatumIndex) {ε : ℝ}
    (hpoint : ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y, ∀ h,
      |w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
        (Rect.streamOperator U h) (FiniteCell.Grid.datumConstant U)
        (Rect.potZero U) (Rect.solZero U) i j * w j -
        (1 : Matrix gridDatumIndex gridDatumIndex ℝ) i j| ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix U (dyadicNormalizedCellLaw D hfinite n U) w (1 : ℂ) -
      (1 : Matrix gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤
      ε ^ (1 - Real.log 3 / Real.log (7 / 2 : ℝ)) *
        (boundedCovariantRateOneOuterErrorBound
          D (dyadicNormalizedFaceField D hfinite n) U 0 w i j) ^
          (Real.log 3 / Real.log (7 / 2 : ℝ)) := by
  exact normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le_boundedCovariantCellLaw
    D (dyadicNormalizedFaceField D hfinite n) U 0 w i j hpoint

end
end SquareIce.ComponentBandBridge.ComponentNormalized
