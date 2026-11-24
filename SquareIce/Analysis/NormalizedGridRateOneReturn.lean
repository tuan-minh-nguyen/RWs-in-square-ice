/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.GridRealCellIdentification
import SquareIce.Analysis.NormalizedExpectedCellContinuation

/-!
# A concrete coefficient-one return for normalized expected grid entries

This module applies the proved normalized Morera continuation and the
Joukowski--Hadamard two-constants theorem at one explicit nondegenerate slit
geometry.  At `c = 8/3`, `L = 1/2`, `Q = 7/2`, the coefficient-one target has
Joukowski radius exactly `3`.  The closure of the whole layer is contained in
the right half-plane because its margin is `5/12`.

The outer-layer and focal-slit error estimates remain explicit statistical
inputs.  The slit version stated in terms of native real finite-cell coarse
matrices uses the exact positive-rate minimizer identification; no real-slit
statistical estimate or final physical response rate is asserted here.
-/

open Set Function Matrix Complex Filter
open scoped Topology BigOperators ComplexOrder InnerProductSpace

namespace SquareIce.Analysis.NormalizedGridRateOneReturn

noncomputable section

open MeasureTheory
open SquareIce.FiniteCell SquareIce.CellGrid
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification
open SquareIce.Analysis.JoukowskiTwoConstants
open SquareIce.Analysis.NormalizedExpectedCellContinuation

private abbrev gridDatumIndex :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

/-- The explicit coefficient-one target has rational Joukowski radius `3`. -/
theorem joukowskiRadius_ten_div_three :
    joukowskiRadius (10 / 3 : ℝ) = 3 := by
  have hsqrt : Real.sqrt ((10 / 3 : ℝ) ^ 2 - 4) = 8 / 3 := by
    rw [show (10 / 3 : ℝ) ^ 2 - 4 = (8 / 3 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [joukowskiRadius, hsqrt]
  norm_num

/-- The slit weight at the explicit coefficient-one geometry is positive. -/
theorem rateOne_slitWeight_pos :
    0 < 1 - Real.log 3 / Real.log (7 / 2 : ℝ) := by
  apply slitWeight_pos (q := 3) (Q := 7 / 2) <;> norm_num

/-- At real positive rate, a normalized expected continued entry is exactly
`ofReal` of the integral of the corresponding normalized native coarse entry. -/
theorem normalizedExpectedGridCoarseMatrix_ofReal_eq_ofReal_integral_nativeCoarse
    (R : Rect) (μ : Measure (R.Face → ℝ)) (w : gridDatumIndex → ℝ)
    (ν : ℝ) (hν : 0 < ν) (i j : gridDatumIndex) :
    normalizedExpectedGridCoarseMatrix R μ w (ν : ℂ) i j =
      (((∫ h, w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) ν hν
        (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j * w j ∂μ : ℝ) : ℝ) : ℂ) := by
  rw [normalizedExpectedGridCoarseMatrix_apply]
  have hgrid : (fun h => gridCoarseContinuation R h (ν : ℂ) i j) =
      (fun h => ((FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) ν hν
        (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j : ℝ) : ℂ)) := by
    funext h
    exact congrFun (congrFun
      (gridCoarseContinuation_ofReal_eq_coarseMatrix ν hν R h) i) j
  rw [hgrid]
  calc
    (w i : ℂ) * (∫ h, ((FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) ν hν
        (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j : ℝ) : ℂ) ∂μ) * (w j : ℂ) =
        ∫ h, (w i : ℂ) * ((FiniteCell.coarseMatrix
          (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) ν hν
          (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
          (Rect.potZero R) (Rect.solZero R) i j : ℝ) : ℂ) * (w j : ℂ) ∂μ := by
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
    _ = ∫ h, ((w i * FiniteCell.coarseMatrix
          (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) ν hν
          (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
          (Rect.potZero R) (Rect.solZero R) i j * w j : ℝ) : ℂ) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with h
      norm_cast
    _ = (((∫ h, w i * FiniteCell.coarseMatrix
          (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) ν hν
          (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
          (Rect.potZero R) (Rect.solZero R) i j * w j ∂μ : ℝ) : ℝ) : ℂ) :=
      integral_ofReal

/-- **Concrete normalized coefficient-one estimate.**  Holomorphicity comes
from the actual normalized expected-cell Morera theorem and the closure
containment comes from the positive margin `5/12`.  The remaining `hM` and
`hε` are the literal statistical errors of this same matrix. -/
theorem normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le
    (R : Rect) (μ : Measure (R.Face → ℝ)) [SFinite μ]
    (w : gridDatumIndex → ℝ)
    (hmeas : ∀ i j, ∀ z ∈ rightHalfPlane,
      AEStronglyMeasurable (fun h => gridCoarseContinuation R h z i j) μ)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane)
    (hFubini : ∀ i j z₁ z₂, Rectangle z₁ z₂ ⊆ rightHalfPlane →
      RectangleFubiniIntegrable (fun z h => gridCoarseContinuation R h z i j) μ z₁ z₂)
    (i j : gridDatumIndex) {ε M : ℝ}
    (hM : ∀ z ∈ joukowskiLayer (8 / 3 : ℝ) (1 / 2 : ℝ) (7 / 2 : ℝ),
      ‖(normalizedExpectedGridCoarseMatrix R μ w z - (1 : Matrix
        gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤ M)
    (hε : ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ),
      ‖(normalizedExpectedGridCoarseMatrix R μ w (y : ℂ) - (1 : Matrix
        gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix R μ w (1 : ℂ) - (1 : Matrix
      gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤
      ε ^ (1 - Real.log 3 / Real.log (7 / 2 : ℝ)) *
        M ^ (Real.log 3 / Real.log (7 / 2 : ℝ)) := by
  have hradius : joukowskiRadius (((8 / 3 : ℝ) - 1) / (1 / 2 : ℝ)) = 3 := by
    have harg : ((8 / 3 : ℝ) - 1) / (1 / 2 : ℝ) = 10 / 3 := by norm_num
    rw [harg]
    exact joukowskiRadius_ten_div_three
  have hL : (0 : ℝ) < 1 / 2 := by norm_num
  have hmargin : 0 < (8 / 3 : ℝ) - (1 / 2 : ℝ) * (7 / 2 + 1) := by norm_num
  have hx : (1 : ℝ) < 8 / 3 - 2 * (1 / 2 : ℝ) := by norm_num
  have hQ : joukowskiRadius (((8 / 3 : ℝ) - 1) / (1 / 2 : ℝ)) < 7 / 2 := by
    rw [hradius]
    norm_num
  have hdiffMatrix : DifferentiableOn ℂ
      (normalizedExpectedGridCoarseMatrix R μ w) rightHalfPlane :=
    normalizedExpectedGridCoarseMatrix_differentiableOn R μ w hmeas hdom hFubini
  have hentry : DifferentiableOn ℂ
      (fun z => normalizedExpectedGridCoarseMatrix R μ w z i j) rightHalfPlane := by
    exact (differentiableOn_pi (𝕜 := ℂ)
      (Φ := fun z => normalizedExpectedGridCoarseMatrix R μ w z i)).mp
      ((differentiableOn_pi (𝕜 := ℂ)
        (Φ := normalizedExpectedGridCoarseMatrix R μ w)).mp hdiffMatrix i) j
  have hdiff : DifferentiableOn ℂ (fun z =>
      (normalizedExpectedGridCoarseMatrix R μ w z - (1 : Matrix
        gridDatumIndex gridDatumIndex ℂ)) i j) rightHalfPlane := by
    simp only [Matrix.sub_apply]
    fun_prop (disch := assumption)
  have hbound := norm_ofReal_left_le_of_differentiableOn
    (f := fun z => (normalizedExpectedGridCoarseMatrix R μ w z - (1 : Matrix
      gridDatumIndex gridDatumIndex ℂ)) i j)
    hL hx hQ
    (closure_joukowskiLayer_subset_rightHalfPlane hL.le hmargin) hdiff hM hε
  simpa only [hradius, Complex.ofReal_one] using hbound

/-- The same coefficient-one estimate with its slit input expressed entirely
as expectations of native real finite-cell coarse matrices.  Positivity of
every point in the slit is derived from the fixed geometry, not assumed as a
statistical fact. -/
theorem normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le_of_nativeCoarse
    (R : Rect) (μ : Measure (R.Face → ℝ)) [SFinite μ]
    (w : gridDatumIndex → ℝ)
    (hmeas : ∀ i j, ∀ z ∈ rightHalfPlane,
      AEStronglyMeasurable (fun h => gridCoarseContinuation R h z i j) μ)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane)
    (hFubini : ∀ i j z₁ z₂, Rectangle z₁ z₂ ⊆ rightHalfPlane →
      RectangleFubiniIntegrable (fun z h => gridCoarseContinuation R h z i j) μ z₁ z₂)
    (i j : gridDatumIndex) {ε M : ℝ}
    (hM : ∀ z ∈ joukowskiLayer (8 / 3 : ℝ) (1 / 2 : ℝ) (7 / 2 : ℝ),
      ‖(normalizedExpectedGridCoarseMatrix R μ w z - (1 : Matrix
        gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤ M)
    (hε : ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y,
      ‖(((∫ h, w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
        (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j * w j ∂μ : ℝ) : ℝ) : ℂ) -
        (1 : Matrix gridDatumIndex gridDatumIndex ℂ) i j‖ ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix R μ w (1 : ℂ) - (1 : Matrix
      gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤
      ε ^ (1 - Real.log 3 / Real.log (7 / 2 : ℝ)) *
        M ^ (Real.log 3 / Real.log (7 / 2 : ℝ)) := by
  apply normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le
    R μ w hmeas hdom hFubini i j hM
  intro y hy
  have hypos : 0 < y := by
    have hlo := hy.1
    change (8 / 3 : ℝ) - 2 * (1 / 2 : ℝ) ≤ y at hlo
    norm_num at hlo ⊢
    linarith
  rw [Matrix.sub_apply,
    normalizedExpectedGridCoarseMatrix_ofReal_eq_ofReal_integral_nativeCoarse
      R μ w y hypos i j]
  exact hε y hy hypos

end
end SquareIce.Analysis.NormalizedGridRateOneReturn
