import SquareIce.Analysis.CellResponse
import SquareIce.InfiniteVolume.StationaryCellTrial

/-!
# Exact finite-cell trials behind `celiso`

This file separates the algebraic normalization in `main.tex` (`celiso`) from
its probabilistic input.  It proves the coarse quadratic exactly for zero
stream on every nondegenerate weighted rectangle, and evaluates the normalized
datum `(p, νp)`.  No stationary or nonzero-band law is asserted.
-/

namespace SquareIce.FiniteCell.CellIsotropy

open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory
open SquareIce SquareIce.CellGrid SquareIce.FiniteCell
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response

noncomputable section

local instance cellIsotropyNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance cellIsotropyNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance cellIsotropyOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- At zero stream, constants orthogonal to both variation spaces are already
the affine minimizers.  The proof identifies the transported projection, not
merely the variational upper bound. -/
lemma primalMinimizer_zero_of_constant_orthogonal
    (ν : ℝ) (hν : 0 < ν) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (hcU : ∀ d u, u ∈ U → inner ℝ (c d) u = 0)
    (hcS : ∀ d j, j ∈ S → inner ℝ (c d) j = 0) (Q : PairSpace D) :
    primalMinimizer ν hν 0 c U S Q = constantMap c Q := by
  unfold primalMinimizer transportedMinimizer
  have hproj :
      ((pairSubspace U S).map (residualTransform ν hν 0).toLinearMap).starProjection
        (residualTransform ν hν 0 (constantMap c Q)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    rintro y ⟨v, hv, rfl⟩
    rw [real_inner_comm]
    have hT (x : PairSpace E) : residualTransform ν hν 0 x =
        pair (Real.sqrt ν • WithLp.fst x) (Real.sqrt ν⁻¹ • WithLp.snd x) := by
      apply pair_ext <;> simp [residualTransform]
    have hTl (x : PairSpace E) : (residualTransform ν hν 0).toLinearMap x =
        pair (Real.sqrt ν • WithLp.fst x) (Real.sqrt ν⁻¹ • WithLp.snd x) := hT x
    have hC : constantMap c Q = pair (c (WithLp.fst Q)) (c (WithLp.snd Q)) := rfl
    rw [hC]
    simp only [hT, hTl, withLp_fst_pair, withLp_snd_pair, inner_pair,
      real_inner_smul_left, real_inner_smul_right]
    have hu : inner ℝ (c (WithLp.fst Q)) (WithLp.fst v) = 0 := hcU _ _ hv.1
    have hj : inner ℝ (c (WithLp.snd Q)) (WithLp.snd v) = 0 := hcS _ _ hv.2
    rw [hu, hj]
    ring
  rw [hproj, map_zero, sub_zero]

/-- With zero stream and orthogonal constants, the coarse quadratic has no
hidden area or factor-two normalization. -/
lemma coarseQuadratic_zero_of_constant_orthogonal
    (ν : ℝ) (hν : 0 < ν) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (hcU : ∀ d u, u ∈ U → inner ℝ (c d) u = 0)
    (hcS : ∀ d j, j ∈ S → inner ℝ (c d) j = 0)
    (hcnorm : ∀ d, ‖c d‖ ^ 2 = ‖d‖ ^ 2) (Q : PairSpace D) :
    inner ℝ Q (coarseOperator ν hν 0 c U S Q) =
      ν * ‖WithLp.fst Q‖ ^ 2 + ν⁻¹ * ‖WithLp.snd Q‖ ^ 2 := by
  rw [coarseOperator_inner_constant,
    primalMinimizer_zero_of_constant_orthogonal ν hν c U S hcU hcS]
  have hcell : cellOperator ν 0 (constantMap c Q) =
      pair (ν • c (WithLp.fst Q)) (ν⁻¹ • c (WithLp.snd Q)) := by
    apply pair_ext <;> simp
  rw [hcell]
  change inner ℝ (c (WithLp.fst Q)) (ν • c (WithLp.fst Q)) +
    inner ℝ (c (WithLp.snd Q)) (ν⁻¹ • c (WithLp.snd Q)) = _
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hcnorm, hcnorm]

/-- The Riesz stream operator vanishes at the identically zero face height. -/
lemma streamOperator_zero (U : Rect) :
    Rect.streamOperator U (fun _ => 0) = 0 := by
  apply LinearMap.ext
  intro F
  apply ext_inner_left ℝ
  intro H
  rw [real_inner_comm, Rect.streamOperator_inner_left]
  simp [Rect.streamForm]

/-- The weighted constant embedding preserves the Euclidean datum norm. -/
lemma datumConstant_norm_sq (U : Rect) (d : EuclideanSpace ℝ (Fin 2)) :
    ‖datumConstant U d‖ ^ 2 = ‖d‖ ^ 2 := by
  change ‖Rect.constantField U d.ofLp‖ ^ 2 = ‖d‖ ^ 2
  rw [Rect.constantField_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- On the actual grid, zero-Dirichlet gradients are orthogonal to constants. -/
lemma datumConstant_inner_potZero (U : Rect) (d : EuclideanSpace ℝ (Fin 2))
    (u : Rect.EdgeField U) (hu : u ∈ Rect.potZero U) :
    inner ℝ (datumConstant U d) u = 0 := by
  rw [datum_constant_inner, datum_mean_potZero U u hu, inner_zero_right]

/-- On the actual grid, zero-mean solenoidal variations are orthogonal to
constants, since every constant edge field is a gradient. -/
lemma datumConstant_inner_solZero (U : Rect) (d : EuclideanSpace ℝ (Fin 2))
    (j : Rect.EdgeField U) (hj : j ∈ Rect.solZero U) :
    inner ℝ (datumConstant U d) j = 0 := by
  exact hj _ (datum_constant_pot U d)

/-- The finite-cell minimizer at zero stream is exactly the constant field pair. -/
lemma grid_primalMinimizer_zero (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    primalMinimizer ν hν (Rect.streamOperator U (fun _ => 0)) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) Q = constantMap (datumConstant U) Q := by
  rw [streamOperator_zero]
  exact primalMinimizer_zero_of_constant_orthogonal ν hν (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) (datumConstant_inner_potZero U)
    (datumConstant_inner_solZero U) Q

/-- The full zero-stream coarse operator is diagonal, including its action on
mixed potential/flux data, not merely its quadratic on the diagonal. -/
lemma grid_coarseOperator_zero (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    coarseOperator ν hν (Rect.streamOperator U (fun _ => 0)) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) Q =
      pair (ν • WithLp.fst Q) (ν⁻¹ • WithLp.snd Q) := by
  apply ext_inner_left ℝ
  intro P
  rw [coarseOperator_inner_constant, grid_primalMinimizer_zero, streamOperator_zero]
  have hcell : cellOperator ν 0 (constantMap (datumConstant U) Q) =
      pair (ν • datumConstant U (WithLp.fst Q))
        (ν⁻¹ • datumConstant U (WithLp.snd Q)) := by
    apply pair_ext <;> simp
  rw [hcell]
  change inner ℝ (datumConstant U (WithLp.fst P))
      (ν • datumConstant U (WithLp.fst Q)) +
    inner ℝ (datumConstant U (WithLp.snd P))
      (ν⁻¹ • datumConstant U (WithLp.snd Q)) = _
  rw [real_inner_smul_right, real_inner_smul_right,
    datum_constant_inner, datum_constant_inner,
    datum_mean_constant, datum_mean_constant]
  simp [real_inner_smul_right, mul_comm]

/-- Exact zero-stream quadratic on every nondegenerate weighted rectangle. -/
lemma grid_coarseQuadratic_zero (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    inner ℝ Q (coarseOperator ν hν (Rect.streamOperator U (fun _ => 0))
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q) =
      ν * ‖WithLp.fst Q‖ ^ 2 + ν⁻¹ * ‖WithLp.snd Q‖ ^ 2 := by
  rw [streamOperator_zero]
  exact coarseQuadratic_zero_of_constant_orthogonal ν hν (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) (datumConstant_inner_potZero U)
    (datumConstant_inner_solZero U) (datumConstant_norm_sq U) Q

/-- The literal `celiso` quadratic at the normalized datum `(p,νp)`, with
`s=ν` and `d=0`, is exact for the zero-stream finite trial. -/
theorem zeroStream_celiso_quadratic (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    inner ℝ (pair p (ν • p))
      (coarseOperator ν hν (Rect.streamOperator U (fun _ => 0)) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair p (ν • p))) =
      2 * ν + ν * 0 / 2 := by
  rw [grid_coarseQuadratic_zero]
  change ν * ‖p‖ ^ 2 + ν⁻¹ * ‖ν • p‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν, hp]
  field_simp
  rw [hp]
  <;> ring

/-- The constant zero field is a legal bounded finite-range covariant field.
It is an explicit comparison trial, not an assertion that a square-ice height
or a nonzero component band vanishes. -/
def zeroFiniteRangeFaceField : FiniteRangeFaceField where
  data :=
    { toFun := fun _ _ => 0
      measurable_toFun := measurable_const
      finite_range := by
        apply Set.Finite.subset (Set.finite_singleton (fun _ : Lattice => (0 : ℝ)))
        rintro f ⟨ω, rfl⟩
        rfl }
  covariant := by intros; rfl

@[simp] lemma zeroFiniteRangeFaceField_cellData (U : Rect)
    (a : Environment × GridOffset U) (x : Lattice) :
    fieldCellFaceData zeroFiniteRangeFaceField U a x = (fun _ => 0) := by
  funext f
  rfl

/-- Literal `jointLaw` expectation used by the residual modules, evaluated for
the explicit zero finite-range trial.  Arbitrary anchors and arbitrary supplied
stationary environment laws are allowed because the observable is constant. -/
theorem zeroFiniteRangeFaceField_integral_celiso
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (y : Lattice) :
    ∫ a, inner ℝ (pair p (ν • p))
      (coarseOperator ν hν
        (Rect.streamOperator U (fieldCellFaceData zeroFiniteRangeFaceField U a y))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (pair p (ν • p)))
      ∂jointLaw D U = 2 * ν + ν * 0 / 2 := by
  simp_rw [zeroFiniteRangeFaceField_cellData,
    zeroStream_celiso_quadratic U ν hν p hp]
  simp [measureReal_def]

end

#print axioms SquareIce.FiniteCell.CellIsotropy.primalMinimizer_zero_of_constant_orthogonal
#print axioms SquareIce.FiniteCell.CellIsotropy.coarseQuadratic_zero_of_constant_orthogonal
#print axioms SquareIce.FiniteCell.CellIsotropy.grid_primalMinimizer_zero
#print axioms SquareIce.FiniteCell.CellIsotropy.grid_coarseOperator_zero
#print axioms SquareIce.FiniteCell.CellIsotropy.grid_coarseQuadratic_zero
#print axioms SquareIce.FiniteCell.CellIsotropy.zeroStream_celiso_quadratic
#print axioms SquareIce.FiniteCell.CellIsotropy.zeroFiniteRangeFaceField_integral_celiso

end SquareIce.FiniteCell.CellIsotropy
