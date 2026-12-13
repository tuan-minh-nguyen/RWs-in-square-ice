/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.MassiveResponse.ActualTiledAxisCommonScale
import SquareIce.Analysis.FiniteCell.ConstantStreamCoarseResponse
import SquareIce.InfiniteVolume.JointDualResponseComparison

/-!
# Constant streams and the degenerate common-scale response comparison

The optimized common-scale comparison is extended to zero primal and dual
budgets.  A constant, possibly nonzero stream is then evaluated exactly: its
constant affine competitor is the minimizer, its zero-boundary corrector
vanishes, and therefore its common-scale Dirichlet and primal budgets vanish.
This is a degeneracy certificate, not a changing-cell statistical estimate.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.FiniteCell.CellIsotropy

noncomputable section

private local instance constantStreamOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

private local instance constantStreamJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure (jointLaw D U) := by
  unfold jointLaw
  infer_instance

/-- The common-scale response comparison without strict positivity of either
upper budget.  The exact primal and dual errors are controlled before taking
square roots, so the zero-corrector and zero-residual cases are included. -/
theorem abs_massiveResponse_axisTiledTrial_le_commonScale_including_zero
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (i : Axis) (s : ℝ) {d lambda a e : ℝ} (hlambda : 0 < lambda)
    (hscale : lambda * (U.m : ℝ) ^ 2 * s ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (axisDatum i s)
      (coarseOperator 1 one_pos (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i s))
      ∂jointLaw D U = 2 * s + s * d / 2)
    (hcell : |2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D G U i s) - a| ≤ e) :
    |D.massiveResponse hlambda (D.phi i) - a| ≤
      e + 2 * Real.sqrt (axisCommonScalePrimalBudget D G U i s *
        axisCommonScaleResidualBudget D G U i s d lambda) +
      axisCommonScaleResidualBudget D G U i s d lambda := by
  have hresponse : D.massiveResponse hlambda (D.phi i) =
      2 * D.dissipativeSkewPair.resolventQuadratic hlambda (D.phi i) := by
    rw [D.massiveResponse_eq_two_schurResponse,
      D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse]
  rw [hresponse]
  have h := D.dissipativeSkewPair.abs_two_resolventQuadratic_sub_cell_le_sqrt
    hlambda (D.phi i) (axisTiledTrial D G U i s) a e hcell
  have hprimal := two_hEnergy_axisTiledTrial_le_commonScalePrimalBudget
    D G U i s hlambda hscale
  have hdual := two_hMinusEnergy_axisTiledTrial_le_commonScaleBudget
    D G U i s hlambda hscale hceliso
  have hprimal0 : 0 ≤ 2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D G U i s) :=
    mul_nonneg (by norm_num) (D.dissipativeSkewPair.hEnergy_nonneg hlambda.le _)
  have hdual0 : 0 ≤ 2 * D.dissipativeSkewPair.hMinusEnergy hlambda
      (D.dissipativeSkewPair.minus lambda (axisTiledTrial D G U i s) - D.phi i) :=
    mul_nonneg (by norm_num) (D.dissipativeSkewPair.hMinusEnergy_nonneg hlambda _)
  have hP0 : 0 ≤ axisCommonScalePrimalBudget D G U i s := hprimal0.trans hprimal
  have hB0 : 0 ≤ axisCommonScaleResidualBudget D G U i s d lambda := hdual0.trans hdual
  have hmul : (2 * D.dissipativeSkewPair.hEnergy lambda
        (axisTiledTrial D G U i s)) *
      (2 * D.dissipativeSkewPair.hMinusEnergy hlambda
        (D.dissipativeSkewPair.minus lambda (axisTiledTrial D G U i s) - D.phi i)) ≤
      axisCommonScalePrimalBudget D G U i s *
        axisCommonScaleResidualBudget D G U i s d lambda :=
    mul_le_mul hprimal hdual hdual0 hP0
  calc
    |2 * D.dissipativeSkewPair.resolventQuadratic hlambda (D.phi i) - a| ≤
        e + 2 * Real.sqrt ((2 * D.dissipativeSkewPair.hEnergy lambda
          (axisTiledTrial D G U i s)) *
          (2 * D.dissipativeSkewPair.hMinusEnergy hlambda
            (D.dissipativeSkewPair.minus lambda (axisTiledTrial D G U i s) - D.phi i))) +
          2 * D.dissipativeSkewPair.hMinusEnergy hlambda
            (D.dissipativeSkewPair.minus lambda (axisTiledTrial D G U i s) - D.phi i) := h
    _ ≤ e + 2 * Real.sqrt (axisCommonScalePrimalBudget D G U i s *
          axisCommonScaleResidualBudget D G U i s d lambda) +
        axisCommonScaleResidualBudget D G U i s d lambda := by
      gcongr

/-- A bounded finite-range covariant field with constant face height `c`.
The height is genuine nonzero field data when `c ≠ 0`; it is not a band
realization or a claim about the intended square-ice Gibbs law. -/
def constantFaceField (c : ℝ) : FiniteRangeFaceField where
  data :=
    { toFun := fun _ _ => c
      measurable_toFun := measurable_const
      finite_range := Set.finite_singleton (fun _ : Lattice => c) |>.subset (by
        rintro _ ⟨ω, rfl⟩
        rfl) }
  covariant := by intros; rfl

@[simp] lemma constantFaceField_cellData (U : Rect)
    (a : Environment × GridOffset U) (x : Lattice) (c : ℝ) :
    fieldCellFaceData (constantFaceField c) U a x = (fun _ => c) := by
  funext f
  rfl

/-- For a constant stream, the constant affine competitor is itself the
primal minimizer.  The mixed terms are still present in its coarse response;
only the zero-boundary variation vanishes. -/
theorem localPrimalMinimizer_constantStream
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) :
    localPrimalMinimizer U ν hν (fun _ => c) P = constantMap (datumConstant U) P := by
  symm
  change constantMap (datumConstant U) P = primalMinimizer ν hν
    (Rect.streamOperator U (fun _ => c)) (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) P
  refine VariationalGap.eq_primalMinimizer_of_streamEnergy_eq_coarse
    ν hν (Rect.streamOperator U (fun _ => c)) (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) P (constantMap (datumConstant U) P) 0
    (by simp) (pairSubspace _ _).zero_mem ?_
  have hquad := constantStream_coarseQuadratic U ν hν c (datumOf P)
  rw [pairOf_datumOf] at hquad
  rw [hquad]
  rcases X : datumOf P with ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩⟩
  have hP : P = pairOf ((p₀, p₁), (q₀, q₁)) := by
    calc
      P = pairOf (datumOf P) := (pairOf_datumOf P).symm
      _ = pairOf ((p₀, p₁), (q₀, q₁)) := by rw [X]
  subst P
  simp only [streamEnergy, constantMap, pairOf, datumConstant_vectorOf,
    withLp_fst_pair, withLp_snd_pair, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Rect.streamOperator_const_dataEmbedding]
  rw [show Rect.dataEmbedding U (q₀, q₁) -
        Rect.dataEmbedding U (Perturbation.constantData c (p₀, p₁)) =
      Rect.dataEmbedding U ((q₀, q₁) - Perturbation.constantData c (p₀, p₁)) by
        exact (map_sub (Rect.dataEmbedding U) _ _).symm]
  rw [← datumConstant_vectorOf U (p₀, p₁),
    ← datumConstant_vectorOf U ((q₀, q₁) - Perturbation.constantData c (p₀, p₁)),
    datumConstant_norm_sq, datumConstant_norm_sq]


/-- The zero-boundary corrector gradient of a constant stream vanishes. -/
theorem dirichletGradient_localPotential_constantStream
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) :
    Rect.dirichletGradient U (localPotential U ν hν (fun _ => c) P) = 0 := by
  have h := gradient_localPotential U ν hν (fun _ => c) P
  rw [localPrimalMinimizer_constantStream] at h
  change datumConstant U (WithLp.fst P) =
    datumConstant U (WithLp.fst P) + _ at h
  apply add_left_cancel (a := datumConstant U (WithLp.fst P))
  simpa using h.symm

/-- The full axis coarse quadratic for a constant stream.  In ordinary
coordinates it is `1+s^2+4*c^2`: the pp and qq terms survive and the rotation
is orthogonal to the collinear axis datum. -/
theorem axis_constantStream_coarseQuadratic
    (U : Rect) (i : Axis) (s c : ℝ) :
    inner ℝ (axisDatum i s)
      (coarseOperator 1 one_pos (Rect.streamOperator U (fun _ => c))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i s)) =
      1 + s ^ 2 + 4 * c ^ 2 := by
  have h := constantStream_coarseQuadratic U 1 one_pos c (datumOf (axisDatum i s))
  rw [pairOf_datumOf] at h
  rw [h]
  fin_cases i <;>
    norm_num [datumOf, axisDatum, axisVector, Rect.unitVector, pairOf,
      planeOf, vectorOf_norm_sq, Perturbation.constantData_apply] <;> ring

/-- Consequently the exact constant-stream `celiso` normalization at `s=1`
uses defect `d=8*c^2`, on every rectangle and every stationary law. -/
theorem integral_celiso_constantFaceField_unit
    (D : StationaryModel) (U : Rect) (i : Axis) (c : ℝ) :
    ∫ a, inner ℝ (axisDatum i 1)
      (coarseOperator 1 one_pos
        (Rect.streamOperator U (fieldCellFaceData (constantFaceField c) U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i 1))
      ∂jointLaw D U = 2 * (1 : ℝ) + 1 * (8 * c ^ 2) / 2 := by
  have hpoint (a : Environment × GridOffset U) :
      inner ℝ (axisDatum i 1)
        (coarseOperator 1 one_pos
          (Rect.streamOperator U (fieldCellFaceData (constantFaceField c) U a 0))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i 1)) =
        1 + (1 : ℝ) ^ 2 + 4 * c ^ 2 := by
    rw [constantFaceField_cellData]
    exact axis_constantStream_coarseQuadratic U i 1 c
  simp_rw [hpoint]
  simp
  ring

/-- The literal Dirichlet statistic of the actual tiled axis trial is exactly
zero for every constant face field, including nonzero stream heights. -/
theorem axisDirichletEnergy_constantFaceField
    (D : StationaryModel) (U : Rect) (i : Axis) (s c : ℝ) :
    axisDirichletEnergy D (constantFaceField c) U i s = 0 := by
  unfold axisDirichletEnergy
  have hpoint (a : Environment × GridOffset U) :
      Rect.dirichletGradient U (localPotential U 1 one_pos
        (fieldCellFaceData (constantFaceField c) U a 0) (axisDatum i s)) = 0 := by
    rw [constantFaceField_cellData]
    exact dirichletGradient_localPotential_constantStream U 1 one_pos c (axisDatum i s)
  simp_rw [hpoint]
  simp

/-- The constant-stream common-scale primal upper budget is zero, not the
nonzero full constant-datum coarse energy. -/
theorem axisCommonScalePrimalBudget_constantFaceField
    (D : StationaryModel) (U : Rect) (i : Axis) (s c : ℝ) :
    axisCommonScalePrimalBudget D (constantFaceField c) U i s = 0 := by
  simp [axisCommonScalePrimalBudget, axisDirichletEnergy_constantFaceField]

/-- In particular the strict positive-primal premise of the original optimized
common-scale theorem is never available for a constant stream. -/
theorem not_pos_axisCommonScalePrimalBudget_constantFaceField
    (D : StationaryModel) (U : Rect) (i : Axis) (s c : ℝ) :
    ¬ 0 < axisCommonScalePrimalBudget D (constantFaceField c) U i s := by
  rw [axisCommonScalePrimalBudget_constantFaceField]
  exact lt_irrefl 0

/-- The full residual budget retains its local `celiso` defect, strong omitted
stream, and separate inverse-mass omitted forcing after the constant-stream
Dirichlet simplification. -/
theorem axisCommonScaleResidualBudget_constantFaceField
    (D : StationaryModel) (U : Rect) (i : Axis) (s d lambda c : ℝ) :
    axisCommonScaleResidualBudget D (constantFaceField c) U i s d lambda =
      8 * (s * d) +
        8 * ((4 * Real.sqrt 2 * omittedStreamFaceNorm D
          (StationaryModel.cutoffFace D (constantFaceField c)) *
          ‖environmentMarginalTrialL4 D (constantFaceField c) U 1 one_pos
            (axisDatum i s)‖) ^ 2) +
        8 * ((2 * lambda)⁻¹ * axisOmittedForcingNorm D (constantFaceField c) ^ 2) := by
  rw [axisCommonScaleResidualBudget, axisDirichletEnergy_constantFaceField]
  ring


/-- On the common mass ladder at `s=1`, the common-scale energy certificate
and nonnegativity identify twice the actual tiled energy exactly as zero. -/
theorem two_hEnergy_axisTiledTrial_constantFaceField_unit
    (D : StationaryModel) (U : Rect) (i : Axis) (c : ℝ) {lambda : ℝ}
    (hlambda : 0 < lambda) (hscale : lambda * (U.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 1) :
    2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D (constantFaceField c) U i 1) = 0 := by
  have hle := two_hEnergy_axisTiledTrial_le_commonScalePrimalBudget
    D (constantFaceField c) U i 1 hlambda hscale
  rw [axisCommonScalePrimalBudget_constantFaceField] at hle
  exact le_antisymm hle
    (mul_nonneg (by norm_num) (D.dissipativeSkewPair.hEnergy_nonneg hlambda.le _))

/-- Positive-mass coercivity therefore forces the actual tiled trial itself to
vanish for a constant stream. -/
theorem axisTiledTrial_constantFaceField_unit
    (D : StationaryModel) (U : Rect) (i : Axis) (c : ℝ) {lambda : ℝ}
    (hlambda : 0 < lambda) (hscale : lambda * (U.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 1) :
    axisTiledTrial D (constantFaceField c) U i 1 = 0 := by
  apply D.dissipativeSkewPair.eq_zero_of_hEnergy_eq_zero hlambda
  have h := two_hEnergy_axisTiledTrial_constantFaceField_unit D U i c hlambda hscale
  linarith

/-- Its canonical environment-marginal `L⁴` representative vanishes as well.
This is what permits simplification of the strong omitted-stream coefficient;
it is not a separate zero-forcing assumption. -/
theorem environmentMarginalTrialL4_constantFaceField_unit_of_hscale
    (D : StationaryModel) (U : Rect) (i : Axis) (c : ℝ) {lambda : ℝ}
    (hlambda : 0 < lambda) (hscale : lambda * (U.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 1) :
    environmentMarginalTrialL4 D (constantFaceField c) U 1 one_pos
      (axisDatum i 1) = 0 := by
  have htrial : fourToTwo D (environmentMarginalTrialL4 D
      (constantFaceField c) U 1 one_pos (axisDatum i 1)) = 0 := by
    rw [fourToTwo_environmentMarginalTrialL4]
    exact axisTiledTrial_constantFaceField_unit D U i c hlambda hscale
  apply Lp.ext
  filter_upwards [coeFn_fourToTwo D (environmentMarginalTrialL4 D
    (constantFaceField c) U 1 one_pos (axisDatum i 1))] with ω hω
  have hzero := congrArg (fun v : D.H => v ω) htrial
  rw [← hω]
  simpa using hzero

/-- The exact unit-scale residual budget for a constant face field.  The first
term is `64*c^2` when the exact defect `d=8*c^2` is used.  The inverse-mass
omitted forcing is still present with its original coefficient. -/
theorem axisCommonScaleResidualBudget_constantFaceField_unit
    (D : StationaryModel) (U : Rect) (i : Axis) (c : ℝ) {lambda : ℝ}
    (hlambda : 0 < lambda) (hscale : lambda * (U.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 1) :
    axisCommonScaleResidualBudget D (constantFaceField c) U i 1 (8 * c ^ 2) lambda =
      64 * c ^ 2 + 8 * ((2 * lambda)⁻¹ *
        axisOmittedForcingNorm D (constantFaceField c) ^ 2) := by
  rw [axisCommonScaleResidualBudget_constantFaceField,
    environmentMarginalTrialL4_constantFaceField_unit_of_hscale D U i c hlambda hscale]
  simp
  ring

/-- **Actual constant-field statistic on the common-scale mass ladder.**  All
`celiso`, energy, and omitted-stream hypotheses are proved from the constant
stream.  The result bounds the literal massive response of `D.phi i` by the
local defect and the retained inverse-mass omitted forcing.  It supplies no
uniform small-mass bound when that forcing is nonzero. -/
theorem abs_massiveResponse_constantFaceField_unit
    (D : StationaryModel) (U : Rect) (i : Axis) (c : ℝ) {lambda : ℝ}
    (hlambda : 0 < lambda) (hscale : lambda * (U.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 1) :
    |D.massiveResponse hlambda (D.phi i)| ≤
      64 * c ^ 2 + 8 * ((2 * lambda)⁻¹ *
        axisOmittedForcingNorm D (constantFaceField c) ^ 2) := by
  have henergy := two_hEnergy_axisTiledTrial_constantFaceField_unit
    D U i c hlambda hscale
  have hcell : |2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D (constantFaceField c) U i 1) - 0| ≤ 0 := by
    rw [henergy]
    norm_num
  have h := abs_massiveResponse_axisTiledTrial_le_commonScale_including_zero
    D (constantFaceField c) U i 1 (d := 8 * c ^ 2) (a := 0) (e := 0)
    hlambda hscale (integral_celiso_constantFaceField_unit D U i c) hcell
  rw [axisCommonScalePrimalBudget_constantFaceField,
    axisCommonScaleResidualBudget_constantFaceField_unit D U i c hlambda hscale] at h
  simpa using h


/-- The nonzero constant-stream coarse response is not close to the tiled
trial energy: their absolute gap is exactly `2+4*c^2`.  This is the precise
obstruction to reading the zero-corrector identity as a small response-error
certificate. -/
theorem abs_two_hEnergy_sub_axisCoarse_constantFaceField_unit
    (D : StationaryModel) (U : Rect) (i : Axis) (c : ℝ) {lambda : ℝ}
    (hlambda : 0 < lambda) (hscale : lambda * (U.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 1) :
    |2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D (constantFaceField c) U i 1) -
      inner ℝ (axisDatum i 1)
        (coarseOperator 1 one_pos (Rect.streamOperator U (fun _ => c))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i 1))| =
      2 + 4 * c ^ 2 := by
  rw [two_hEnergy_axisTiledTrial_constantFaceField_unit D U i c hlambda hscale,
    axis_constantStream_coarseQuadratic]
  rw [zero_sub, abs_neg]
  calc
    |1 + 1 ^ 2 + 4 * c ^ 2| = 1 + 1 ^ 2 + 4 * c ^ 2 :=
      abs_of_nonneg (by positivity)
    _ = 2 + 4 * c ^ 2 := by ring

end

end SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
