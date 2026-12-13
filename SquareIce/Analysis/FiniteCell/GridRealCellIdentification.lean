/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.GridComplexCellContinuation

/-!
# Real finite-cell minimizer identification

At a real positive coefficient this module identifies the complex normal-equation
response with the matrix of the existing finite-cell primal minimizer.  The
proof uses only the common affine class and uniqueness of the nonsingular
variation normal equation.
-/

open Set Function Matrix Complex
open scoped Topology BigOperators ComplexOrder InnerProductSpace

namespace SquareIce.Analysis.GridRealCellIdentification

noncomputable section

open SquareIce.FiniteCell
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

private abbrev cellIndex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  Fin (Module.finrank ℝ (PairSpace E))

private abbrev variationIndex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ (PairSpace E)) := Fin (Module.finrank ℝ V)

private abbrev datumIndex (D : Type*) [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] :=
  Fin (Module.finrank ℝ (PairSpace D))

/-- The existing primal minimizer in the same standard orthonormal coordinates
used by the complex continuation. -/
def primalMinimizerMatrix (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    Matrix (cellIndex E) (datumIndex D) ℝ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℝ (PairSpace D)).toBasis
    (stdOrthonormalBasis ℝ (PairSpace E)).toBasis
    (primalMinimizerMap ν hν K c U S)

private def zeroBoundaryCorrectionMap (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    PairSpace D →ₗ[ℝ] pairSubspace U S :=
  LinearMap.codRestrict (pairSubspace U S)
    (constantMap c - primalMinimizerMap ν hν K c U S)
    (fun Q => constant_sub_primalMinimizer_mem ν hν K c U S Q)

private def zeroBoundaryCorrectionMatrix (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    Matrix (variationIndex (pairSubspace U S)) (datumIndex D) ℝ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℝ (PairSpace D)).toBasis
    (stdOrthonormalBasis ℝ (pairSubspace U S)).toBasis
    (zeroBoundaryCorrectionMap ν hν K c U S)

private lemma cellDatum_eq_minimizer_add_correction (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    cellDatumMatrix c = primalMinimizerMatrix ν hν K c U S +
      cellVariationMatrix U S * zeroBoundaryCorrectionMatrix ν hν K c U S := by
  let bD := stdOrthonormalBasis ℝ (PairSpace D)
  let bE := stdOrthonormalBasis ℝ (PairSpace E)
  let bV := stdOrthonormalBasis ℝ (pairSubspace U S)
  unfold cellDatumMatrix primalMinimizerMatrix cellVariationMatrix zeroBoundaryCorrectionMatrix
  change LinearMap.toMatrix bD.toBasis bE.toBasis (constantMap c) =
    LinearMap.toMatrix bD.toBasis bE.toBasis (primalMinimizerMap ν hν K c U S) +
      LinearMap.toMatrix bV.toBasis bE.toBasis (pairSubspace U S).subtype *
        LinearMap.toMatrix bD.toBasis bV.toBasis (zeroBoundaryCorrectionMap ν hν K c U S)
  rw [← LinearMap.toMatrix_comp bD.toBasis bV.toBasis bE.toBasis]
  change LinearMap.toMatrix bD.toBasis bE.toBasis (constantMap c) =
    LinearMap.toMatrix bD.toBasis bE.toBasis (primalMinimizerMap ν hν K c U S) +
      LinearMap.toMatrix bD.toBasis bE.toBasis
        ((pairSubspace U S).subtype.comp (zeroBoundaryCorrectionMap ν hν K c U S))
  rw [← map_add]
  congr 1
  apply LinearMap.ext
  intro Q
  change constantMap c Q = primalMinimizer ν hν K c U S Q +
    (constantMap c Q - primalMinimizer ν hν K c U S Q)
  abel

private lemma adjoint_cellOperator_primalMinimizerMap (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    (pairSubspace U S).subtype.adjoint.comp
      ((cellOperator ν K).comp (primalMinimizerMap ν hν K c U S)) = 0 := by
  apply LinearMap.ext
  intro Q
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  apply ext_inner_left ℝ
  intro v
  rw [LinearMap.adjoint_inner_right]
  simpa using primalMinimizer_euler_operator ν hν K c U S Q (v : PairSpace E) v.property

private lemma real_normal_matrix (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    (cellVariationMatrix U S)ᵀ *
      LinearMap.toMatrix (stdOrthonormalBasis ℝ (PairSpace E)).toBasis
        (stdOrthonormalBasis ℝ (PairSpace E)).toBasis (cellOperator ν K) *
      primalMinimizerMatrix ν hν K c U S = 0 := by
  let bD := stdOrthonormalBasis ℝ (PairSpace D)
  let bE := stdOrthonormalBasis ℝ (PairSpace E)
  let bV := stdOrthonormalBasis ℝ (pairSubspace U S)
  have hmap := adjoint_cellOperator_primalMinimizerMap ν hν K c U S
  have hmat : LinearMap.toMatrix bD.toBasis bV.toBasis
      ((pairSubspace U S).subtype.adjoint.comp
        ((cellOperator ν K).comp (primalMinimizerMap ν hν K c U S))) = 0 := by
    rw [hmap]
    exact map_zero _
  rw [LinearMap.toMatrix_comp bD.toBasis bE.toBasis bV.toBasis,
    LinearMap.toMatrix_comp bD.toBasis bE.toBasis bE.toBasis,
    LinearMap.toMatrix_adjoint bV bE (pairSubspace U S).subtype] at hmat
  simpa [Matrix.conjTranspose_apply, Matrix.mul_assoc, cellVariationMatrix,
    primalMinimizerMatrix, bD, bE, bV] using hmat

private lemma ofRealMatrix_conjTranspose_real {m n : Type*} (A : Matrix m n ℝ) :
    (ofRealMatrix A)ᴴ = ofRealMatrix Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, ofRealMatrix]

private lemma ofRealMatrix_mul_real {m n l : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n l ℝ) :
    ofRealMatrix (A * B) = ofRealMatrix A * ofRealMatrix B := by
  exact Matrix.map_mul (f := Complex.ofRealHom) (L := A) (M := B)

private lemma ofRealMatrix_transpose_real {m n : Type*} (A : Matrix m n ℝ) :
    ofRealMatrix Aᵀ = (ofRealMatrix A)ᵀ := by
  exact Matrix.transpose_map

private lemma ofRealMatrix_sub_real {m n : Type*}
    (A B : Matrix m n ℝ) :
    ofRealMatrix (A - B) = ofRealMatrix A - ofRealMatrix B := by
  exact Matrix.map_sub Complex.ofReal (fun _ _ => Complex.ofReal_sub _ _) A B

private lemma ofRealMatrix_zero_real {m n : Type*} :
    ofRealMatrix (0 : Matrix m n ℝ) = 0 := by
  exact Matrix.map_zero Complex.ofReal Complex.ofReal_zero

private lemma response_eq_of_affine_normal {r₁ r₂ n k d : Type*}
    [Fintype r₁] [Fintype r₂] [Fintype n] [Fintype k] [Fintype d]
    [DecidableEq k] [DecidableEq d]
    (B : Matrix n k ℝ) (Dmat : Matrix n d ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ) (z : ℂ)
    (hunit : IsUnit (variationMatrix B C₁ C₂ z))
    (R : Matrix n d ℂ) (A : Matrix k d ℂ)
    (hR : R = ofRealMatrix Dmat - ofRealMatrix B * A)
    (hN : (ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z * R = 0) :
    R = responseMatrix B Dmat C₁ C₂ z := by
  let V := variationMatrix B C₁ C₂ z
  let N := (ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z * ofRealMatrix Dmat
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hunit
  have hzero : N - V * A = 0 := by
    dsimp only [N, V, variationMatrix]
    rw [hR] at hN
    simpa only [Matrix.mul_sub, Matrix.mul_assoc] using hN
  have hVA : V * A = N := (sub_eq_zero.mp hzero).symm
  have hA : A = V⁻¹ * N := by
    calc
      A = 1 * A := (Matrix.one_mul A).symm
      _ = (V⁻¹ * V) * A := by rw [Matrix.nonsing_inv_mul V hdet]
      _ = V⁻¹ * (V * A) := Matrix.mul_assoc _ _ _
      _ = V⁻¹ * N := by rw [hVA]
  rw [hR, hA]
  dsimp only [V, N]
  simp only [responseMatrix, Matrix.mul_assoc]

/-- At real positive `ν`, the literal complex response is exactly `ofReal` of
the matrix of the existing `FiniteCell.primalMinimizerMap`. -/
theorem continuedCellResponseMatrix_ofReal_eq_primalMinimizerMatrix
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) :
    continuedCellResponseMatrix K c U S (ν : ℂ) =
      ofRealMatrix (primalMinimizerMatrix ν hν K c U S) := by
  symm
  apply response_eq_of_affine_normal
    (A := ofRealMatrix (zeroBoundaryCorrectionMatrix ν hν K c U S))
  · exact variationMatrix_isUnit _ _ _
      (cellVariationMatrix_complex_injective U S) (cell_commonKernel K)
      (by simpa only [rightHalfPlane, Set.mem_ofPred_eq, Complex.ofReal_re] using hν)
  · have hD := cellDatum_eq_minimizer_add_correction ν hν K c U S
    have hreal : primalMinimizerMatrix ν hν K c U S =
        cellDatumMatrix c - cellVariationMatrix U S *
          zeroBoundaryCorrectionMatrix ν hν K c U S := by
      rw [hD]
      abel
    have hcast := congrArg ofRealMatrix hreal
    simpa only [ofRealMatrix_sub_real, ofRealMatrix_mul_real] using hcast
  · rw [energyMatrix_ofReal_cellOperator ν hν K]
    have hreal := congrArg ofRealMatrix (real_normal_matrix ν hν K c U S)
    simp only [ofRealMatrix_mul_real, ofRealMatrix_zero_real] at hreal
    rw [← ofRealMatrix_conjTranspose_real] at hreal
    exact hreal

/-- At real positive `ν`, the complex bilinear coarse matrix is exactly the
existing `FiniteCell.coarseMatrix` in the same standard datum basis. -/
theorem continuedCellCoarseMatrix_ofReal_eq_coarseMatrix
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) :
    continuedCellCoarseMatrix K c U S (ν : ℂ) =
      ofRealMatrix (FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace D)) ν hν K c U S) := by
  let bD := stdOrthonormalBasis ℝ (PairSpace D)
  let bE := stdOrthonormalBasis ℝ (PairSpace E)
  have hmat : LinearMap.toMatrix bD.toBasis bD.toBasis
      (coarseOperator ν hν K c U S) =
      (primalMinimizerMatrix ν hν K c U S)ᵀ *
        LinearMap.toMatrix bE.toBasis bE.toBasis (cellOperator ν K) *
          primalMinimizerMatrix ν hν K c U S := by
    unfold coarseOperator
    rw [LinearMap.toMatrix_comp bD.toBasis bE.toBasis bD.toBasis,
      LinearMap.toMatrix_comp bD.toBasis bE.toBasis bE.toBasis,
      LinearMap.toMatrix_adjoint bD bE (primalMinimizerMap ν hν K c U S)]
    simp [Matrix.mul_assoc, primalMinimizerMatrix, bD, bE]
  rw [FiniteCell.coarseMatrix_eq_toMatrix]
  change (continuedCellResponseMatrix K c U S (ν : ℂ))ᵀ *
    energyMatrix (ofRealMatrix (cellPotentialMatrix (E := E)))
      (ofRealMatrix (cellResidualMatrix K)) (ν : ℂ) *
      continuedCellResponseMatrix K c U S (ν : ℂ) = _
  rw [continuedCellResponseMatrix_ofReal_eq_primalMinimizerMatrix,
    energyMatrix_ofReal_cellOperator ν hν K]
  have hcast := congrArg ofRealMatrix hmat
  simp only [ofRealMatrix_mul_real, ofRealMatrix_transpose_real] at hcast
  exact hcast.symm

open SquareIce.CellGrid

/-- The actual weighted rectangular square-ice continuation agrees at every
real positive coefficient with the native coarse matrix of the same stream,
datum and zero-boundary subspaces. -/
theorem gridCoarseContinuation_ofReal_eq_coarseMatrix
    (ν : ℝ) (hν : 0 < ν) (R : Rect) (h : R.Face → ℝ) :
    gridCoarseContinuation R h (ν : ℂ) =
      ofRealMatrix (FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) ν hν
        (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R)) := by
  exact continuedCellCoarseMatrix_ofReal_eq_coarseMatrix ν hν _ _ _ _

end
end SquareIce.Analysis.GridRealCellIdentification
