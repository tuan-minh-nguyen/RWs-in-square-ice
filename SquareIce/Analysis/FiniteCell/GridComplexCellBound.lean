/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.ComplexCellUniformBound
import SquareIce.Analysis.FiniteCell.GridRealCellIdentification

/-! # Lemma 6.10 for the square-ice cell and every real datum -/

open Set Matrix Complex
open SquareIce.CellGrid SquareIce.FiniteCell SquareIce.FiniteCell.Grid
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace SquareIce.Analysis.GridComplexCellContinuation

noncomputable section

/-- We evaluate the continued quadratic form at the coordinates of the
physical datum in the orthonormal basis of the grid continuation. -/
def gridDatumForm (U : Rect) (g : U.Face → ℝ) (P : Datum2) (z : ℂ) : ℂ :=
  realDatumForm (gridCoarseContinuation U g z)
    ((stdOrthonormalBasis ℝ Datum2).repr P).ofLp

lemma gridDatumForm_differentiableOn (U : Rect) (g : U.Face → ℝ) (P : Datum2) :
    DifferentiableOn ℂ (gridDatumForm U g P) rightHalfPlane :=
  realDatumForm_differentiableOn (gridCoarseContinuation_differentiableOn U g) _

/-- Agreement with the real variational problem at every positive rate. -/
theorem gridDatumForm_ofReal (U : Rect) (g : U.Face → ℝ) (P : Datum2)
    (ν : ℝ) (hν : 0 < ν) :
    gridDatumForm U g P ν = (inner ℝ P
      (coarseOperator ν hν (U.streamOperator g) (datumConstant U) U.potZero U.solZero P) : ℂ) := by
  rw [gridDatumForm, gridCoarseContinuation_ofReal_eq_coarseMatrix ν hν,
    coarseMatrix_quadratic (stdOrthonormalBasis ℝ Datum2)]
  simp only [realDatumForm, Matrix.mulVec, dotProduct, ofRealMatrix, Matrix.map_apply,
    Finset.mul_sum, ofReal_sum, ofReal_mul, mul_assoc]

/-- Lemma 6.10. We choose the constant before the rectangle, the real
plaquette stream and the real datum. At the reference rate we evaluate the
original real coarse operator on that same datum. -/
theorem gridCoarseContinuation_uniform_bound {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ rightHalfPlane) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (U : Rect) (g : U.Face → ℝ),
      DifferentiableOn ℂ (gridCoarseContinuation U g) rightHalfPlane ∧
        ∀ (P : Datum2) (z : ℂ), z ∈ K →
          ‖gridDatumForm U g P z‖ ≤ M * inner ℝ P
            (coarseOperator ν₀ hν₀ (U.streamOperator g) (datumConstant U)
              U.potZero U.solZero P) := by
  obtain ⟨M, hM, hcoeff⟩ := exists_residual_bound hν₀ hK hsub
  refine ⟨M, hM, fun U g => ⟨gridCoarseContinuation_differentiableOn U g, ?_⟩⟩
  intro P z hz
  have h : ‖gridDatumForm U g P z‖ ≤ M * (gridDatumForm U g P ν₀).re :=
    realDatumForm_le _ _ _ _ (cellVariationMatrix_complex_injective U.potZero U.solZero)
      (cell_commonKernel (U.streamOperator g)) hν₀ (hsub hz) (hcoeff z hz).1 (hcoeff z hz).2 _
  rwa [gridDatumForm_ofReal U g P ν₀ hν₀, ofReal_re] at h

end
end SquareIce.Analysis.GridComplexCellContinuation
