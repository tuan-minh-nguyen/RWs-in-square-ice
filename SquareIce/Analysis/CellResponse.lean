import SquareIce.Analysis.CellDualityGrid
import SquareIce.Analysis.CellShearOperatorBounds

/-!
# Coarse response of the actual discrete cell problem

This module supplies the `celflux` response step used in Section 5.  If `X(P)`
is the unique finite-cell minimizer, the weighted mean of `A X(P)` is the
coarse operator applied to `P`.  This is not a continuous PDE analogue: the
final results use `CellGrid.Rect`, its positive-edge weights, its stream
operator, and the literal `Fin 4` coarse matrix.

Method provenance: the affine-minimizer/first-variation organization follows
`Homogenization/CoarseGraining/HilbertMinimization.lean` in
https://github.com/scottnarmstrong/CoarseGraining.git, commit
`310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be` (Apache-2.0).  No upstream Lean
source is imported or copied; the proofs below use the current project's
`FiniteCellDuality` API and Lean 4.33.1/mathlib.  Source correspondence:
`main.tex`, equations `(celmin)` and `(celflux)`.
-/

namespace SquareIce
namespace FiniteCell
namespace Response

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The coarse operator is symmetric because it is the compressed cell
operator `Mᵀ A M`.  This supplies the symmetry hypothesis of the matrix shear
bounds; it does not assume any scalar or isotropic coarse limit. -/
lemma coarseOperator_isSymmetric (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    (coarseOperator ν hν K c U S).IsSymmetric := by
  exact (cellOperator_isSymmetric ν hν K).adjoint_conj
    (primalMinimizerMap ν hν K c U S)

/-- **Coarse response.**  Differentiating the affine minimum in a constant
direction kills the correction by the Euler equation.  Consequently the full
weighted mean of the cell operator at the minimizer is the coarse response,
not merely its diagonal quadratic value. -/
lemma meanMap_cellOperator_primalMinimizer
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (P : PairSpace D) :
    meanMap m (cellOperator ν K
      (primalMinimizer ν hν K c U S P)) =
      coarseOperator ν hν K c U S P := by
  apply ext_inner_left ℝ
  intro Q
  rw [coarseOperator_inner_constant]
  change
    inner ℝ (WithLp.fst Q)
        (m (WithLp.fst (cellOperator ν K
          (primalMinimizer ν hν K c U S P)))) +
      inner ℝ (WithLp.snd Q)
        (m (WithLp.snd (cellOperator ν K
          (primalMinimizer ν hν K c U S P)))) =
    inner ℝ (c (WithLp.fst Q))
        (WithLp.fst (cellOperator ν K
          (primalMinimizer ν hν K c U S P))) +
      inner ℝ (c (WithLp.snd Q))
        (WithLp.snd (cellOperator ν K
          (primalMinimizer ν hν K c U S P)))
  rw [hcm, hcm]

/-- The minimum energy has the expected directional derivative in every
constant datum direction.  This is the calculus form of the envelope
argument; the subsequent response identities identify that derivative with
weighted means on the actual minimizing field. -/
lemma hasDerivAt_coarseQuadratic_direction
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (P Q : PairSpace D) :
    HasDerivAt
      (fun t : ℝ => inner ℝ (P + t • Q)
        (coarseOperator ν hν K c U S (P + t • Q)))
      (2 * inner ℝ Q (coarseOperator ν hν K c U S P)) 0 := by
  let A := coarseOperator ν hν K c U S
  have hline : HasDerivAt (fun t : ℝ => P + t • Q) Q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add P
  have hlineA : HasDerivAt (fun t : ℝ => A (P + t • Q)) (A Q) 0 := by
    simpa only [map_add, map_smul, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (A Q)).const_add (A P)
  have hd := hline.inner ℝ hlineA
  have hsymm : inner ℝ P (A Q) = inner ℝ Q (A P) := by
    calc
      inner ℝ P (A Q) = inner ℝ (A Q) P := real_inner_comm _ _
      _ = inner ℝ Q (A P) := coarseOperator_isSymmetric ν hν K c U S Q P
  simp only [zero_smul, add_zero] at hd
  rw [hsymm] at hd
  simpa only [A, two_mul] using hd

/-- The flux of the adjoint corrector `R-F`, called `J_z` in `(celflux)`. -/
def correctorFlux (ν : ℝ) (K : E →ₗ[ℝ] E) (X : PairSpace E) : E :=
  adjointFlux ν K (residual ν K X - WithLp.fst X)

/-- The corrector flux differs from the minimizing physical flux exactly by
the potential component of the elliptic response. -/
lemma correctorFlux_eq (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (X : PairSpace E) :
    correctorFlux ν K X =
      WithLp.snd X - WithLp.fst (cellOperator ν K X) := by
  exact adjointFlux_residual_sub ν hν K hK X

/-- **Algebraic `celflux`.**  The mean corrector flux is the prescribed flux
minus the potential block of the coarse response.  No probability law,
stationarity, scalar normalization, or independence assumption is used. -/
lemma mean_correctorFlux
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (hK : SkewAdjoint K)
    (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D) (U S : Submodule ℝ E)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d)
    (hmU : ∀ u ∈ U, m u = 0) (hmS : ∀ j ∈ S, m j = 0)
    (P : PairSpace D) :
    m (correctorFlux ν K (primalMinimizer ν hν K c U S P)) =
      WithLp.snd P - WithLp.fst (coarseOperator ν hν K c U S P) := by
  rw [correctorFlux_eq ν hν K hK, map_sub]
  have hmean := meanMap_primalMinimizer ν hν K c m U S hmc hmU hmS P
  have hcell := meanMap_cellOperator_primalMinimizer
    ν hν K c m U S hcm P
  have hmean_snd : m (WithLp.snd (primalMinimizer ν hν K c U S P)) =
      WithLp.snd P := by
    exact congrArg (fun x : PairSpace D => WithLp.snd x) hmean
  have hcell_fst : m (WithLp.fst (cellOperator ν K
      (primalMinimizer ν hν K c U S P))) =
      WithLp.fst (coarseOperator ν hν K c U S P) := by
    exact congrArg (fun x : PairSpace D => WithLp.fst x) hcell
  rw [hmean_snd, hcell_fst]

/-- Every matrix of the coarse operator in an orthonormal datum basis is
symmetric. -/
lemma coarseMatrix_isSymm {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (PairSpace D))
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) :
    (coarseMatrix b ν hν K c U S).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change inner ℝ (b j) (coarseOperator ν hν K c U S (b i)) =
    inner ℝ (b i) (coarseOperator ν hν K c U S (b j))
  calc
    inner ℝ (b j) (coarseOperator ν hν K c U S (b i)) =
        inner ℝ (coarseOperator ν hν K c U S (b i)) (b j) :=
      real_inner_comm _ _
    _ = inner ℝ (b i) (coarseOperator ν hν K c U S (b j)) :=
      coarseOperator_isSymmetric ν hν K c U S (b i) (b j)

/-- Symmetry of the literal `4 × 4` matrix, with the first two coordinates
being potential data and the last two flux data. -/
lemma coarseMatrix4_isSymm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    (coarseMatrix4 ν hν K c U S).IsSymm := by
  exact (coarseMatrix_isSymm datum2Basis ν hν K c U S).reindex finSumFinEquiv

/-- The coarse quadratic form is nonnegative, with the same normalization as
`(celmin)`. -/
lemma coarseOperator_quadratic_nonneg (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (P : PairSpace D) :
    0 ≤ inner ℝ P (coarseOperator ν hν K c U S P) := by
  rw [coarseOperator_energy]
  exact add_nonneg (mul_nonneg hν.le (sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _))

/-- Positive semidefiniteness of the literal coarse `4 × 4` matrix.  The
proof evaluates the matrix on coordinates transported through the canonical
orthonormal datum basis, so there is no Euclidean-versus-weighted norm
substitution. -/
lemma coarseMatrix4_posSemidef {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    (coarseMatrix4 ν hν K c U S).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr (coarseMatrix4_isSymm ν hν K c U S)
  · intro x
    let y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      WithLp.toLp 2 (fun k => x (finSumFinEquiv k))
    let P : Datum2 := datum2Basis.repr.symm y
    have hrepr (i : Fin 4) :
        (datum2Basis.repr P) (finSumFinEquiv.symm i) = x i := by
      simp [P, y]
    have hnonneg := coarseOperator_quadratic_nonneg ν hν K c U S P
    rw [coarseMatrix4_quadratic] at hnonneg
    simp_rw [hrepr] at hnonneg
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hnonneg

end
end Response
end FiniteCell
end SquareIce


namespace SquareIce
namespace FiniteCell
namespace Response
namespace Grid

noncomputable section

open scoped BigOperators InnerProductSpace Matrix
open SquareIce.CellGrid
open SquareIce.FiniteCell.Grid

variable (U : CellGrid.Rect)

/-- The actual weighted rectangular grid satisfies the response equation. -/
theorem grid_mean_cellOperator (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    meanMap (datumMean U) (cellOperator ν (Rect.streamOperator U h)
      (primalMinimizer ν hν (Rect.streamOperator U h) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) P)) =
      coarseOperator ν hν (Rect.streamOperator U h) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) P := by
  exact meanMap_cellOperator_primalMinimizer ν hν
    (Rect.streamOperator U h) (datumConstant U) (datumMean U)
    (Rect.potZero U) (Rect.solZero U) (datum_constant_inner U) P

/-- The source's `(celflux)` identity for the literal discrete grid. -/
theorem grid_celflux (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    datumMean U (correctorFlux ν (Rect.streamOperator U h)
      (primalMinimizer ν hν (Rect.streamOperator U h) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) P)) =
      WithLp.snd P - WithLp.fst
        (coarseOperator ν hν (Rect.streamOperator U h) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) P) := by
  exact mean_correctorFlux ν hν (Rect.streamOperator U h)
    (stream_skewAdjoint U h) (datumConstant U) (datumMean U)
    (Rect.potZero U) (Rect.solZero U) (datum_constant_inner U)
    (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U) P

/-- Rescaled form of `grid_celflux`.  With `t = s⁻¹ᐟ²`, this is exactly the
source normalization: potential datum `t p`, flux datum `t⁻¹ q`, and the
corrector-flux mean multiplied by `t`. -/
theorem grid_celflux_scaled (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    {t : ℝ} (ht : t ≠ 0) (p q : EuclideanSpace ℝ (Fin 2)) :
    t • datumMean U (correctorFlux ν (Rect.streamOperator U h)
      (primalMinimizer ν hν (Rect.streamOperator U h) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair (t • p) (t⁻¹ • q)))) =
      q - t • WithLp.fst
        (coarseOperator ν hν (Rect.streamOperator U h) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) (pair (t • p) (t⁻¹ • q))) := by
  have hmean := grid_celflux U h ν hν (pair (t • p) (t⁻¹ • q))
  change datumMean U (correctorFlux ν (Rect.streamOperator U h)
      (primalMinimizer ν hν (Rect.streamOperator U h) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair (t • p) (t⁻¹ • q)))) =
    t⁻¹ • q - WithLp.fst
      (coarseOperator ν hν (Rect.streamOperator U h) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair (t • p) (t⁻¹ • q))) at hmean
  calc
    _ = t • (t⁻¹ • q - WithLp.fst
        (coarseOperator ν hν (Rect.streamOperator U h) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) (pair (t • p) (t⁻¹ • q)))) := by
      rw [← hmean]
    _ = _ := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- Entrywise, the literal `4 × 4` coarse matrix is the weighted mean of the
cell operator evaluated at the corresponding minimizing field. -/
theorem grid_coarseMatrix4_entry_eq_mean
    (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν) (i j : Fin 4) :
    coarseMatrix4 ν hν (Rect.streamOperator U h) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) i j =
    inner ℝ (datum2Basis (finSumFinEquiv.symm i))
      (meanMap (datumMean U) (cellOperator ν (Rect.streamOperator U h)
        (primalMinimizer ν hν (Rect.streamOperator U h) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U)
          (datum2Basis (finSumFinEquiv.symm j))))) := by
  rw [coarseMatrix4_apply, grid_mean_cellOperator]

/-- Symmetry of the actual grid matrix needed by
`CellShearOperatorBounds`. -/
theorem grid_coarseMatrix4_isSymm
    (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν) :
    (coarseMatrix4 ν hν (Rect.streamOperator U h) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U)).IsSymm := by
  exact coarseMatrix4_isSymm ν hν (Rect.streamOperator U h)
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- The deterministic shear majorant, instantiated to the actual weighted
square-ice cell matrix.  This discharges the previously separate `IsSymm`
interface; all smallness and probabilistic inputs remain separate. -/
theorem grid_shearedCoarseMatrix4_le_majorant
    (h : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν) (c : ℝ) :
    ((coarseMatrix4 ν hν (Rect.streamOperator U h) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) +
        ShortInterval.shearError
          (coarseMatrix4 ν hν (Rect.streamOperator U h) (datumConstant U)
            (Rect.potZero U) (Rect.solZero U)) c • (1 : ShortInterval.Mat)) -
      ShortInterval.shearedCellMatrix
        (coarseMatrix4 ν hν (Rect.streamOperator U h) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U)) c).PosSemidef := by
  exact ShortInterval.shearedCellMatrix_le_majorant _
    (grid_coarseMatrix4_isSymm U h ν hν) c

#print axioms meanMap_cellOperator_primalMinimizer
#print axioms hasDerivAt_coarseQuadratic_direction
#print axioms mean_correctorFlux
#print axioms coarseMatrix4_isSymm
#print axioms coarseMatrix4_posSemidef
#print axioms grid_celflux
#print axioms grid_celflux_scaled
#print axioms grid_coarseMatrix4_entry_eq_mean
#print axioms grid_shearedCoarseMatrix4_le_majorant

end
end Grid
end Response
end FiniteCell
end SquareIce
