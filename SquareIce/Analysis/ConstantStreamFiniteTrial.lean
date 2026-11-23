import SquareIce.Analysis.CellIsotropicFiniteTrial
import SquareIce.Analysis.CellGridPerturbation

/-!
# A genuinely nonzero symmetric constant-stream finite trial

For the two equally weighted heights `+c` and `-c`, the exact constant-height
gauge cancels the mixed term.  This file computes the coarse quadratic and the
literal normalized `celiso` value.  Constant heights are an explicit finite
comparison trial, not a square-ice component-band realization.
-/

namespace SquareIce.FiniteCell.CellIsotropy

open scoped BigOperators InnerProductSpace Matrix
open SquareIce SquareIce.CellGrid SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.FiniteCell.Perturbation

noncomputable section

/-- Ordinary coordinates used by `CellPerturbation`. -/
def planeOf (p : EuclideanSpace ℝ (Fin 2)) : Plane := (p 0, p 1)

/-- The `L²` two-vector with specified ordinary coordinates. -/
def vectorOf (p : Plane) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]

/-- A perturbation datum as the cell problem's `L²` pair. -/
def pairOf (X : Datum) : Datum2 := pair (vectorOf X.1) (vectorOf X.2)

@[simp] lemma vectorOf_planeOf (p : EuclideanSpace ℝ (Fin 2)) : vectorOf (planeOf p) = p := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> rfl

@[simp] lemma planeOf_vectorOf (p : Plane) : planeOf (vectorOf p) = p := by
  rcases p with ⟨x, y⟩
  rfl

@[simp] lemma datumConstant_vectorOf (U : Rect) (p : Plane) :
    datumConstant U (vectorOf p) = Rect.dataEmbedding U p := by
  funext e
  cases e <;> rfl

@[simp] lemma vectorOf_norm_sq (p : Plane) :
    ‖vectorOf p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- The perturbation affine energy class is definitionally the `L²` pair class
used by `FiniteCellDuality`, after packaging the two variations. -/
lemma cellEnergies_eq_primalEnergies (U : Rect) (ν : ℝ)
    (K : Rect.EdgeField U →ₗ[ℝ] Rect.EdgeField U) (X : Datum) :
    cellEnergies ν K (Rect.dataEmbedding U X.1) (Rect.dataEmbedding U X.2)
      (Rect.potZero U) (Rect.pot U) =
    primalEnergies ν K (datumConstant U) (Rect.potZero U) (Rect.solZero U)
      (pairOf X) := by
  ext e
  constructor
  · rintro ⟨u, hu, j, hj, rfl⟩
    refine ⟨pair u j, ⟨hu, hj⟩, ?_⟩
    rfl
  · rintro ⟨v, hv, rfl⟩
    refine ⟨WithLp.fst v, hv.1, WithLp.snd v, hv.2, ?_⟩
    rfl

/-- Exact bridge between the infimum-based perturbation API and the coarse
operator, with no additional minimizer or normalization premise. -/
lemma cellInf_eq_coarseQuadratic (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (K : Rect.EdgeField U →ₗ[ℝ] Rect.EdgeField U) (X : Datum) :
    cellInf ν K (Rect.dataEmbedding U X.1) (Rect.dataEmbedding U X.2)
      (Rect.potZero U) (Rect.pot U) =
    inner ℝ (pairOf X) (coarseOperator ν hν K (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) (pairOf X)) := by
  unfold cellInf
  rw [cellEnergies_eq_primalEnergies]
  exact (celmin ν hν K (datumConstant U) (Rect.potZero U)
    (Rect.solZero U) (pairOf X)).csInf_eq

/-- The same bridge for the perturbation API's `cellForm`. -/
lemma cellForm_eq_coarseQuadratic (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (K : Rect.EdgeField U →ₗ[ℝ] Rect.EdgeField U) (X : Datum) :
    cellForm ν K (Rect.dataEmbedding U) (Rect.potZero U) (Rect.pot U) X =
    inner ℝ (pairOf X) (coarseOperator ν hν K (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) (pairOf X)) := by
  exact cellInf_eq_coarseQuadratic U ν hν K X

/-- Zero-stream `cellForm`, obtained from the audited coarse calculation. -/
lemma zeroStream_cellForm (U : Rect) (ν : ℝ) (hν : 0 < ν) (X : Datum) :
    cellForm ν 0 (Rect.dataEmbedding U) (Rect.potZero U) (Rect.pot U) X =
      ν * ‖vectorOf X.1‖ ^ 2 + ν⁻¹ * ‖vectorOf X.2‖ ^ 2 := by
  rw [cellForm_eq_coarseQuadratic U ν hν, ← streamOperator_zero U,
    grid_coarseQuadratic_zero U ν hν]
  rfl

/-- Exact constant-height gauge on the actual finite cell. -/
lemma constantStream_cellForm (U : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (X : Datum) :
    cellForm ν (Rect.streamOperator U (fun _ => c)) (Rect.dataEmbedding U)
      (Rect.potZero U) (Rect.pot U) X =
      ν * ‖vectorOf X.1‖ ^ 2 +
        ν⁻¹ * ‖vectorOf (X.2 - constantData c X.1)‖ ^ 2 := by
  calc
    _ = cellForm ν (0 + Rect.streamOperator U (fun _ => c))
        (Rect.dataEmbedding U) (Rect.potZero U) (Rect.pot U) X := by rw [zero_add]
    _ = cellForm ν 0 (Rect.dataEmbedding U) (Rect.potZero U) (Rect.pot U)
        (shear c X) := by
      exact celgaug ν 0 (Rect.streamOperator U (fun _ => c)) c
        (Rect.dataEmbedding U) (Rect.potZero U) (Rect.pot U)
        (Rect.streamOperator_const_map_potZero U c)
        (Rect.streamOperator_const_dataEmbedding U c) X
    _ = _ := by rw [zeroStream_cellForm U ν hν]; rfl

/-- The actual coarse quadratic for a single constant, generally nonzero stream. -/
lemma constantStream_coarseQuadratic (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (c : ℝ) (X : Datum) :
    inner ℝ (pairOf X) (coarseOperator ν hν (Rect.streamOperator U (fun _ => c))
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) (pairOf X)) =
      ν * ‖vectorOf X.1‖ ^ 2 +
        ν⁻¹ * ‖vectorOf (X.2 - constantData c X.1)‖ ^ 2 := by
  rw [← cellForm_eq_coarseQuadratic]
  exact constantStream_cellForm U ν hν c X

/-- Equal weighting of opposite constant heights cancels the mixed term and
leaves the exact quadratic shear cost `4*c²/ν`. -/
theorem symmetricConstantStream_average_coarseQuadratic
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (X : Datum) :
    (inner ℝ (pairOf X)
        (coarseOperator ν hν (Rect.streamOperator U (fun _ => c))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) (pairOf X)) +
      inner ℝ (pairOf X)
        (coarseOperator ν hν (Rect.streamOperator U (fun _ => -c))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) (pairOf X))) / 2 =
    (ν + 4 * c ^ 2 * ν⁻¹) * ‖vectorOf X.1‖ ^ 2 + ν⁻¹ * ‖vectorOf X.2‖ ^ 2 := by
  rw [constantStream_coarseQuadratic, constantStream_coarseQuadratic,
    constantData_neg]
  simp only [LinearMap.neg_apply, sub_neg_eq_add, vectorOf_norm_sq,
    constantData_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

/-- Explicit finite-trial parameters in the source notation: `s=ν` and
`d=8*c²/ν²`, hence in particular `d≥0`. -/
lemma symmetricConstantStream_defect_nonneg (ν : ℝ) (hν : 0 < ν) (c : ℝ) :
    0 ≤ 8 * c ^ 2 / ν ^ 2 := by positivity

/-- Literal normalized `celiso` value for the equally weighted trial supported
on the two constant face heights `+c` and `-c`. -/
theorem symmetricConstantStream_celiso_quadratic
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (inner ℝ (pair p (ν • p))
        (coarseOperator ν hν (Rect.streamOperator U (fun _ => c))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) (pair p (ν • p))) +
      inner ℝ (pair p (ν • p))
        (coarseOperator ν hν (Rect.streamOperator U (fun _ => -c))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) (pair p (ν • p)))) / 2 =
      2 * ν + ν * (8 * c ^ 2 / ν ^ 2) / 2 := by
  let X : Datum := (planeOf p, planeOf (ν • p))
  have hpair : pairOf X = pair p (ν • p) := by simp [X, pairOf]
  rw [← hpair, symmetricConstantStream_average_coarseQuadratic]
  have hp' : ‖vectorOf X.1‖ ^ 2 = 1 := by simpa [X] using hp
  have hνp : ‖vectorOf X.2‖ ^ 2 = ν ^ 2 := by
    rw [show vectorOf X.2 = ν • p by simp [X], norm_smul, Real.norm_eq_abs,
      abs_of_pos hν, mul_pow, hp, mul_one]
  rw [hp', hνp]
  field_simp
  <;> ring

end

#print axioms SquareIce.FiniteCell.CellIsotropy.cellInf_eq_coarseQuadratic
#print axioms SquareIce.FiniteCell.CellIsotropy.constantStream_coarseQuadratic
#print axioms SquareIce.FiniteCell.CellIsotropy.symmetricConstantStream_average_coarseQuadratic
#print axioms SquareIce.FiniteCell.CellIsotropy.symmetricConstantStream_celiso_quadratic

end SquareIce.FiniteCell.CellIsotropy
