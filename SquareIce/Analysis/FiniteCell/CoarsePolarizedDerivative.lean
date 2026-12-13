/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.CoarsePositiveMassDerivative

/-!
# Polarized positive-mass derivatives of finite-cell coarse matrices

The arbitrary-positive-mass scalar envelope derivative polarizes to every
bilinear coordinate of the actual coarse operator.  The derivative is the
inner product of the two minimizing potentials minus the inverse-square-mass
weighted inner product of their raw residuals.  Only the scalar derivative is
used analytically; the minimizer maps themselves need not be differentiable.
-/

namespace SquareIce.FiniteCell.PolarizedMassDerivative

noncomputable section

open scoped BigOperators InnerProductSpace Topology
open Filter TopologicalSpace Set
open SquareIce SquareIce.FiniteCell
open SquareIce.FiniteCell.MassDerivative
open SquareIce.FiniteCell.PositiveMassDerivative

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The potential component of the actual linear minimizer map. -/
private def potentialMap (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) : PairSpace D →ₗ[ℝ] E where
  toFun Q := WithLp.fst (primalMinimizerMap ν hν K c U S Q)
  map_add' P Q := by rw [map_add]; rfl
  map_smul' a Q := by rw [map_smul]; rfl

/-- The raw residual `J-KF` of the actual linear minimizer map. -/
private def rawResidualMap (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) : PairSpace D →ₗ[ℝ] E where
  toFun Q := WithLp.snd (primalMinimizerMap ν hν K c U S Q) -
    K (WithLp.fst (primalMinimizerMap ν hν K c U S Q))
  map_add' P Q := by simp [map_add, sub_eq_add_neg]; abel
  map_smul' a Q := by simp [map_smul, smul_sub]

/-- The literal coarse bilinear form on positive masses, with zero fallback
on the nonpositive half-line, exactly as for the scalar quadratic extension. -/
private def coarseBilinearExtension (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (P Q : PairSpace D) (ν : ℝ) : ℝ :=
  if hν : 0 < ν then inner ℝ P (coarseOperator ν hν K c U S Q) else 0

private lemma coarseBilinearExtension_eq_polarization (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (P Q : PairSpace D) (ν : ℝ) :
    coarseBilinearExtension K c U S P Q ν =
      (coarseQuadraticAtUnitExtension K c U S (P + Q) ν -
        coarseQuadraticAtUnitExtension K c U S (P - Q) ν) / 4 := by
  by_cases hν : 0 < ν
  · simp only [coarseBilinearExtension, dif_pos hν,
      MassDerivative.coarseQuadraticAtUnitExtension]
    have hsymm : inner ℝ P (coarseOperator ν hν K c U S Q) =
        inner ℝ Q (coarseOperator ν hν K c U S P) := by
      calc
        inner ℝ P (coarseOperator ν hν K c U S Q) =
            inner ℝ (coarseOperator ν hν K c U S Q) P := real_inner_comm _ _
        _ = inner ℝ Q (coarseOperator ν hν K c U S P) :=
          Response.coarseOperator_isSymmetric ν hν K c U S Q P
    simp only [map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    rw [hsymm]
    ring
  · simp [coarseBilinearExtension,
      MassDerivative.coarseQuadraticAtUnitExtension, hν]

omit [FiniteDimensional ℝ D] in
private lemma polarized_derivative_value (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (P Q : PairSpace D) :
    ((‖potentialMap ν hν K c U S (P + Q)‖ ^ 2 -
        (ν ^ 2)⁻¹ * ‖rawResidualMap ν hν K c U S (P + Q)‖ ^ 2) -
      (‖potentialMap ν hν K c U S (P - Q)‖ ^ 2 -
        (ν ^ 2)⁻¹ * ‖rawResidualMap ν hν K c U S (P - Q)‖ ^ 2)) / 4 =
    inner ℝ (potentialMap ν hν K c U S P) (potentialMap ν hν K c U S Q) -
      (ν ^ 2)⁻¹ * inner ℝ (rawResidualMap ν hν K c U S P)
        (rawResidualMap ν hν K c U S Q) := by
  simp only [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Every bilinear coordinate of the actual coarse operator has a two-sided
derivative at arbitrary positive mass.  The formula uses the two minimizers at
that same mass and their raw residuals `J-KF`, with no omitted factor of two. -/
theorem hasDerivAt_coarseBilinearExtension_of_pos (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (P Q : PairSpace D)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    HasDerivAt (fun ν => if hν : 0 < ν then
      inner ℝ P (coarseOperator ν hν K c U S Q) else 0)
      (inner ℝ (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S P))
        (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S Q)) -
      (ν₀ ^ 2)⁻¹ * inner ℝ
        (WithLp.snd (primalMinimizer ν₀ hν₀ K c U S P) -
          K (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S P)))
        (WithLp.snd (primalMinimizer ν₀ hν₀ K c U S Q) -
          K (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S Q)))) ν₀ := by
  change HasDerivAt (coarseBilinearExtension K c U S P Q)
    (inner ℝ (potentialMap ν₀ hν₀ K c U S P) (potentialMap ν₀ hν₀ K c U S Q) -
      (ν₀ ^ 2)⁻¹ * inner ℝ (rawResidualMap ν₀ hν₀ K c U S P)
        (rawResidualMap ν₀ hν₀ K c U S Q)) ν₀
  have hp := hasDerivAt_coarseQuadraticAtUnitExtension_of_pos
    K c U S (P + Q) hν₀
  have hm := hasDerivAt_coarseQuadraticAtUnitExtension_of_pos
    K c U S (P - Q) hν₀
  have hd := (hp.sub hm).div_const 4
  have hf := hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ν =>
    coarseBilinearExtension_eq_polarization K c U S P Q ν)
  apply hf.congr_deriv
  change ((‖potentialMap ν₀ hν₀ K c U S (P + Q)‖ ^ 2 -
      (ν₀ ^ 2)⁻¹ * ‖rawResidualMap ν₀ hν₀ K c U S (P + Q)‖ ^ 2) -
    (‖potentialMap ν₀ hν₀ K c U S (P - Q)‖ ^ 2 -
      (ν₀ ^ 2)⁻¹ * ‖rawResidualMap ν₀ hν₀ K c U S (P - Q)‖ ^ 2)) / 4 = _
  exact polarized_derivative_value ν₀ hν₀ K c U S P Q

/-- Entrywise arbitrary-positive-mass derivative of the actual `coarseMatrix`.
No symmetry, isotropy, scalarity or minimizer-differentiability assumption is
added beyond the ordinary finite-dimensional cell data. -/
theorem hasDerivAt_coarseMatrixEntryExtension_of_pos {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (PairSpace D)) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (i j : ι)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    HasDerivAt (fun ν => if hν : 0 < ν then
      coarseMatrix b ν hν K c U S i j else 0)
      (inner ℝ (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S (b i)))
        (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S (b j))) -
      (ν₀ ^ 2)⁻¹ * inner ℝ
        (WithLp.snd (primalMinimizer ν₀ hν₀ K c U S (b i)) -
          K (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S (b i))))
        (WithLp.snd (primalMinimizer ν₀ hν₀ K c U S (b j)) -
          K (WithLp.fst (primalMinimizer ν₀ hν₀ K c U S (b j))))) ν₀ := by
  simpa only [coarseMatrix] using
    hasDerivAt_coarseBilinearExtension_of_pos K c U S (b i) (b j) hν₀

open SquareIce.CellGrid

/-- Literal rectangular-stream coarse bilinear derivative at arbitrary positive
mass, with arbitrary real face heights and arbitrary pair data. -/
theorem hasDerivAt_grid_coarseBilinearExtension_of_pos
    (R : Rect) (h : R.Face → ℝ)
    (P Q : PairSpace (EuclideanSpace ℝ (Fin 2))) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    HasDerivAt (fun ν => if hν : 0 < ν then
      inner ℝ P (coarseOperator ν hν (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) else 0)
      (inner ℝ (WithLp.fst (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) P))
        (WithLp.fst (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)) -
      (ν₀ ^ 2)⁻¹ * inner ℝ
        (WithLp.snd (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) P) -
          (Rect.streamOperator R h) (WithLp.fst (primalMinimizer ν₀ hν₀
            (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
            (Rect.potZero R) (Rect.solZero R) P)))
        (WithLp.snd (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) -
          (Rect.streamOperator R h) (WithLp.fst (primalMinimizer ν₀ hν₀
            (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
            (Rect.potZero R) (Rect.solZero R) Q)))) ν₀ := by
  exact hasDerivAt_coarseBilinearExtension_of_pos (Rect.streamOperator R h)
    (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) P Q hν₀

/-- Literal standard-basis rectangular coarse-matrix entry derivative. -/
theorem hasDerivAt_grid_coarseMatrixEntryExtension_of_pos
    (R : Rect) (h : R.Face → ℝ)
    (i j : Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))))
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    HasDerivAt (fun ν => if hν : 0 < ν then
      coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        ν hν (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j else 0)
      (inner ℝ (WithLp.fst (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
        (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R)
        ((stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) i)))
        (WithLp.fst (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R)
          ((stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) j))) -
      (ν₀ ^ 2)⁻¹ * inner ℝ
        (WithLp.snd (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R)
          ((stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) i)) -
          (Rect.streamOperator R h) (WithLp.fst (primalMinimizer ν₀ hν₀
            (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
            (Rect.potZero R) (Rect.solZero R)
            ((stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) i))))
        (WithLp.snd (primalMinimizer ν₀ hν₀ (Rect.streamOperator R h)
          (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R)
          ((stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) j)) -
          (Rect.streamOperator R h) (WithLp.fst (primalMinimizer ν₀ hν₀
            (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
            (Rect.potZero R) (Rect.solZero R)
            ((stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) j))))) ν₀ := by
  exact hasDerivAt_coarseMatrixEntryExtension_of_pos
    (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
    (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
    (Rect.potZero R) (Rect.solZero R) i j hν₀

end
end SquareIce.FiniteCell.PolarizedMassDerivative
