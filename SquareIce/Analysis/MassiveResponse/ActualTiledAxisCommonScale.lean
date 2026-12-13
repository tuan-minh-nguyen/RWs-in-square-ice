import SquareIce.InfiniteVolume.CellMassivePoincareBudget
import SquareIce.Analysis.MassiveResponse.ActualTiledAxisResidual

/-!
# Common-scale residual budget for the actual tiled axis trial

At symmetric rate one, this module combines the literal environment-marginal
axis trial with Poincare, area-uniform `celiso`, and the complete omitted
stream/forcing estimate.  The common-scale identity replaces the potential
moment by the Dirichlet moment divided by `s^2`; the nonlocal remainder still
contains all three stream coefficients and the separate inverse-mass datum
forcing.  An optimized response comparison and two necessary changing-cell
consequences are proved.  No square-ice instance of those statistical bounds
is supplied.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge

noncomputable section

/-- The actual joint Dirichlet moment at the coordinate-unit tiled datum. -/
noncomputable def axisDirichletEnergy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ) : ℝ :=
  ∫ a, ‖Rect.dirichletGradient U (localPotential U 1 one_pos
    (fieldCellFaceData G U a 0) (axisDatum i s))‖ ^ 2 ∂jointLaw D U

/-- Primal upper budget on the common scale.  The mass relation changes the
Poincare coefficient `2*lambda*r^2` into exactly `2/s^2`. -/
noncomputable def axisCommonScalePrimalBudget (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ) : ℝ :=
  (2 / s ^ 2 + 1) * axisDirichletEnergy D G U i s

/-- Full dual residual budget on the common scale.  In order, its terms are
`4*G/s^2`, the complete local `celiso` residual `8*s*d`, the three-coefficient
strong omitted-stream estimate, and the exact inverse-mass omitted forcing. -/
noncomputable def axisCommonScaleResidualBudget (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s d lambda : ℝ) : ℝ :=
  4 * axisDirichletEnergy D G U i s / s ^ 2 + 8 * (s * d) +
    8 * ((4 * Real.sqrt 2 * omittedStreamFaceNorm D
      (StationaryModel.cutoffFace D G) *
      ‖environmentMarginalTrialL4 D G U 1 one_pos (axisDatum i s)‖) ^ 2) +
    8 * ((2 * lambda)⁻¹ * axisOmittedForcingNorm D G ^ 2)

/-- **Common-scale full residual certificate.**  The vector is the actual
environment-marginal tiled `D.H` trial and the source is literally `D.phi i`.
No omitted-stream or datum-forcing term is set to zero. -/
theorem two_hMinusEnergy_axisTiledTrial_le_commonScaleBudget
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (i : Axis) (s : ℝ) {d lambda : ℝ} (hlambda : 0 < lambda)
    (hscale : lambda * (U.m : ℝ) ^ 2 * s ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (axisDatum i s)
      (coarseOperator 1 one_pos (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i s))
      ∂jointLaw D U = 2 * s + s * d / 2) :
    2 * D.dissipativeSkewPair.hMinusEnergy hlambda
      (D.dissipativeSkewPair.minus lambda (axisTiledTrial D G U i s) - D.phi i) ≤
      axisCommonScaleResidualBudget D G U i s d lambda := by
  let B := environmentMarginalBridge D G U 1 one_pos (axisDatum i s)
  have hdecomp := environmentMarginalBridge_scaledStreamResidual_hdecomp_two_lambda
    D G U 1 one_pos (axisDatum i s) lambda
  have hbase := B.two_scaled_hMinusEnergy_actualResidual_le hlambda
    (fun j => (WithLp.fst (axisDatum i s)).ofLp j)
    (axisOmittedResidual D G U i s) hdecomp
  rw [scaleSymmetric_one, axisDatum_forcing, driftXi_unitVector] at hbase
  have hp := stationary_tiledPotential_sq_le_gradient D G U 1 one_pos (axisDatum i s)
  rw [← integral_tiledGradient_energy D G U 1 one_pos (axisDatum i s)] at hp
  have hz := integral_residualZ_sq_add_sq_le_of_celiso_areaUniform
    D G U 1 one_pos (axisVector i) (axisVector_norm_sq i) 0 hceliso
  have hz' : 1 * ((∫ a, (tiledResidualZValue G U 1 one_pos
        (axisDatum i s) 0 a 0) ^ 2 ∂jointLaw D U) +
      ∫ a, (tiledResidualZValue G U 1 one_pos (axisDatum i s) 1 a 0) ^ 2
        ∂jointLaw D U) ≤ s * d := by
    simpa only [axisDatum] using hz
  have htail := D.scaledStreamDualEnergy_omittedResidual_le
    (StationaryModel.cutoffFace D G) (Rect.unitVector i) one_pos
    (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
    (environmentMarginalTrialL4 D G U 1 one_pos (axisDatum i s))
  have hunit : |Rect.unitVector i 0 + Rect.unitVector i 1| *
        (‖(omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 2‖ +
          ‖(omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 2‖) +
      |Rect.unitVector i 0 - Rect.unitVector i 1| *
        ‖(omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 2‖ =
      axisOmittedForcingNorm D G := by
    fin_cases i <;> simp [Rect.unitVector, axisOmittedForcingNorm]
  rw [hunit] at htail
  have hmass : 4 * lambda * (∫ a, (tiledPotentialValue G U 1 one_pos
      (axisDatum i s) a 0) ^ 2 ∂jointLaw D U) ≤
      4 * axisDirichletEnergy D G U i s / s ^ 2 := by
    have hmul : 4 * lambda * (∫ a, (tiledPotentialValue G U 1 one_pos
        (axisDatum i s) a 0) ^ 2 ∂jointLaw D U) ≤
        4 * lambda * ((U.m : ℝ) ^ 2 * axisDirichletEnergy D G U i s) :=
      mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 4 * lambda by positivity)
    have hcoeff := poincare_residual_coefficient_of_commonScale hscale
      (axisDirichletEnergy D G U i s)
    calc
      _ ≤ 4 * lambda * ((U.m : ℝ) ^ 2 * axisDirichletEnergy D G U i s) := hmul
      _ = _ := by linear_combination hcoeff
  have hlocal : 8 * ((∫ a, (tiledResidualZValue G U 1 one_pos
        (axisDatum i s) 0 a 0) ^ 2 ∂jointLaw D U) +
      ∫ a, (tiledResidualZValue G U 1 one_pos (axisDatum i s) 1 a 0) ^ 2
        ∂jointLaw D U) ≤ 8 * (s * d) := by
    norm_num only [one_mul] at hz'
    nlinarith
  have htail4 := mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 4 by norm_num)
  unfold axisOmittedResidual at hbase
  change 2 * D.dissipativeSkewPair.hMinusEnergy hlambda
      (D.dissipativeSkewPair.minus lambda B.trial - D.phi i) ≤ _
  unfold axisCommonScaleResidualBudget
  norm_num only [Nat.cast_one, Complex.ofReal_one, one_smul, one_mul,
    div_one] at hbase htail4 ⊢
  nlinarith

/-- Poincare and the common-scale identity bound the actual tiled trial's
primal energy by `(2/s^2+1)*G`. -/
theorem two_hEnergy_axisTiledTrial_le_commonScalePrimalBudget
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (i : Axis) (s : ℝ) {lambda : ℝ} (hlambda : 0 < lambda)
    (hscale : lambda * (U.m : ℝ) ^ 2 * s ^ 2 = 1) :
    2 * D.dissipativeSkewPair.hEnergy lambda (axisTiledTrial D G U i s) ≤
      axisCommonScalePrimalBudget D G U i s := by
  let B := environmentMarginalBridge D G U 1 one_pos (axisDatum i s)
  have h := B.two_scaleSymmetric_hEnergy_trial_le_poincare_gradient
    (lambda := lambda) hlambda
  rw [scaleSymmetric_one] at h
  have hcoeff := poincare_residual_coefficient_of_commonScale hscale
    (axisDirichletEnergy D G U i s)
  change 2 * D.dissipativeSkewPair.hEnergy lambda B.trial ≤ _
  unfold axisCommonScalePrimalBudget
  change 2 * D.dissipativeSkewPair.hEnergy lambda B.trial ≤
      (2 * lambda * (U.m : ℝ) ^ 2 + 1) * axisDirichletEnergy D G U i s at h
  calc
    _ ≤ (2 * lambda * (U.m : ℝ) ^ 2 + 1) * axisDirichletEnergy D G U i s := h
    _ = (2 / s ^ 2 + 1) * axisDirichletEnergy D G U i s := by
      linear_combination hcoeff / 2

/-- **Actual optimized response comparison on the common scale.**  Positivity
of the two upper budgets is explicit, as is the scalar cell-energy comparison.
The residual budget in the error retains its complete nonlocal forcing. -/
theorem abs_massiveResponse_axisTiledTrial_le_commonScale
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (i : Axis) (s : ℝ) {d lambda a e : ℝ} (hlambda : 0 < lambda)
    (hscale : lambda * (U.m : ℝ) ^ 2 * s ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (axisDatum i s)
      (coarseOperator 1 one_pos (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i s))
      ∂jointLaw D U = 2 * s + s * d / 2)
    (hcell : |2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D G U i s) - a| ≤ e)
    (hprimal : 0 < axisCommonScalePrimalBudget D G U i s)
    (hresidual : 0 < axisCommonScaleResidualBudget D G U i s d lambda) :
    |D.massiveResponse hlambda (D.phi i) - a| ≤
      e + 2 * Real.sqrt (axisCommonScalePrimalBudget D G U i s *
        axisCommonScaleResidualBudget D G U i s d lambda) +
      axisCommonScaleResidualBudget D G U i s d lambda := by
  exact D.abs_massiveResponse_sub_cellResponse_le_sqrt hlambda (D.phi i)
    (axisTiledTrial D G U i s) hprimal hresidual hcell
    (two_hEnergy_axisTiledTrial_le_commonScalePrimalBudget D G U i s
      hlambda hscale)
    (two_hMinusEnergy_axisTiledTrial_le_commonScaleBudget D G U i s
      hlambda hscale hceliso)

/-- Any upper bound `delta` on the complete common-scale residual budget forces
the Dirichlet moment to decay at least like `s^2`: `4*G ≤ delta*s^2`.
This is a necessary changing-cell estimate, not one proved for square ice. -/
theorem four_axisDirichletEnergy_le_of_commonScaleBudget_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (i : Axis) (s : ℝ) {d lambda delta : ℝ} (hlambda : 0 < lambda)
    (hscale : lambda * (U.m : ℝ) ^ 2 * s ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (axisDatum i s)
      (coarseOperator 1 one_pos (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i s))
      ∂jointLaw D U = 2 * s + s * d / 2)
    (hbudget : axisCommonScaleResidualBudget D G U i s d lambda ≤ delta) :
    4 * axisDirichletEnergy D G U i s ≤ delta * s ^ 2 := by
  have hs : s ≠ 0 := by
    intro hs
    subst s
    simp at hscale
  have hz := integral_residualZ_sq_add_sq_le_of_celiso_areaUniform
    D G U 1 one_pos (axisVector i) (axisVector_norm_sq i) 0 hceliso
  have hz' : 1 * ((∫ a, (tiledResidualZValue G U 1 one_pos
        (axisDatum i s) 0 a 0) ^ 2 ∂jointLaw D U) +
      ∫ a, (tiledResidualZValue G U 1 one_pos (axisDatum i s) 1 a 0) ^ 2
        ∂jointLaw D U) ≤ s * d := by
    simpa only [axisDatum] using hz
  have hsd : 0 ≤ s * d := by
    have hnon : 0 ≤ (∫ a, (tiledResidualZValue G U 1 one_pos
        (axisDatum i s) 0 a 0) ^ 2 ∂jointLaw D U) +
        ∫ a, (tiledResidualZValue G U 1 one_pos (axisDatum i s) 1 a 0) ^ 2
          ∂jointLaw D U := by positivity
    norm_num only [one_mul] at hz'
    linarith
  have hlocal : 4 * axisDirichletEnergy D G U i s / s ^ 2 ≤ delta := by
    have hR : 0 ≤ 8 * ((4 * Real.sqrt 2 * omittedStreamFaceNorm D
        (StationaryModel.cutoffFace D G) *
        ‖environmentMarginalTrialL4 D G U 1 one_pos (axisDatum i s)‖) ^ 2) := by
      positivity
    have hN : 0 ≤ 8 * ((2 * lambda)⁻¹ * axisOmittedForcingNorm D G ^ 2) := by
      positivity
    unfold axisCommonScaleResidualBudget at hbudget
    nlinarith [sq_nonneg s]
  have hp2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  exact (div_le_iff₀ hp2).mp hlocal

/-- The same complete budget bound forces the omitted datum forcing to decay
at least linearly in mass: `4*N_forcing^2 ≤ delta*lambda`.  In particular, a
fixed nonzero forcing cannot be used in a uniformly bounded small-mass gate. -/
theorem four_axisOmittedForcingNorm_sq_le_of_commonScaleBudget_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (i : Axis) (s : ℝ) {d lambda delta : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (axisDatum i s)
      (coarseOperator 1 one_pos (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (axisDatum i s))
      ∂jointLaw D U = 2 * s + s * d / 2)
    (hbudget : axisCommonScaleResidualBudget D G U i s d lambda ≤ delta) :
    4 * axisOmittedForcingNorm D G ^ 2 ≤ delta * lambda := by
  have hz := integral_residualZ_sq_add_sq_le_of_celiso_areaUniform
    D G U 1 one_pos (axisVector i) (axisVector_norm_sq i) 0 hceliso
  have hz' : 1 * ((∫ a, (tiledResidualZValue G U 1 one_pos
        (axisDatum i s) 0 a 0) ^ 2 ∂jointLaw D U) +
      ∫ a, (tiledResidualZValue G U 1 one_pos (axisDatum i s) 1 a 0) ^ 2
        ∂jointLaw D U) ≤ s * d := by
    simpa only [axisDatum] using hz
  have hsd : 0 ≤ s * d := by
    have hnon : 0 ≤ (∫ a, (tiledResidualZValue G U 1 one_pos
        (axisDatum i s) 0 a 0) ^ 2 ∂jointLaw D U) +
        ∫ a, (tiledResidualZValue G U 1 one_pos (axisDatum i s) 1 a 0) ^ 2
          ∂jointLaw D U := by positivity
    norm_num only [one_mul] at hz'
    linarith
  have hN : 8 * ((2 * lambda)⁻¹ * axisOmittedForcingNorm D G ^ 2) ≤ delta := by
    have hG : 0 ≤ 4 * axisDirichletEnergy D G U i s / s ^ 2 := by
      unfold axisDirichletEnergy
      positivity
    have hR : 0 ≤ 8 * ((4 * Real.sqrt 2 * omittedStreamFaceNorm D
        (StationaryModel.cutoffFace D G) *
        ‖environmentMarginalTrialL4 D G U 1 one_pos (axisDatum i s)‖) ^ 2) := by
      positivity
    unfold axisCommonScaleResidualBudget at hbudget
    nlinarith
  calc
    4 * axisOmittedForcingNorm D G ^ 2 =
        (8 * ((2 * lambda)⁻¹ * axisOmittedForcingNorm D G ^ 2)) * lambda := by
      field_simp
      ring
    _ ≤ delta * lambda := mul_le_mul_of_nonneg_right hN hlambda.le

end

end SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale
