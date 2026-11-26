/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.JointCelmass2Comparison

/-!
# Local statistics implied by `celiso` for the massive tiled trial

The common-scale `celmass2` comparison has four local statistical premises in
addition to its omitted-stream tails. They are consequences of the single
`celiso` cell-energy identity and Poincare, not independent physical inputs.
This file proves that reduction on the actual environment/grid-offset law.
The omitted `L4` trial moment and the two omitted-stream norms are deliberately
left untouched.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial.Celmass2LocalStatistics

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

/-- The corrector gradient statistic is nonnegative on the literal joint law. -/
theorem celmass2CellGradient_nonneg
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ celmass2CellGradient D G U ν hν P := by
  unfold celmass2CellGradient
  exact integral_nonneg fun a => sq_nonneg _

/-- Poincare controls the actual tiled potential by its cell gradient with no
rectangle-area loss. This is the second-moment input in `celmass2`. -/
theorem augmentedTiledTrial_norm_sq_le_radius_sq_mul_cellGradient
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖augmentedTiledTrial D G U ν hν P‖ ^ 2 ≤
      (U.m : ℝ) ^ 2 * celmass2CellGradient D G U ν hν P := by
  have hp := stationary_tiledPotential_sq_le_gradient D G U ν hν P
  rw [← integral_tiledGradient_energy] at hp
  rw [norm_tiledPotentialL2_sq]
  exact hp

/-- The full physical residual-current second moment is bounded by `s*d`.
Both glued components are retained; there is no area factor or projection. -/
theorem eight_nu_mul_celmass2CurrentSq_le_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    8 * ν * celmass2CurrentSq D G U ν hν (FiniteCell.pair p (s • p)) ≤
      8 * s * d := by
  have hz := integral_residualZ_sq_add_sq_le_of_celiso_areaUniform
    D G U ν hν p hp 0 hceliso
  have hnorm0 := FiniteRangeJointField.norm_l2_sq D
    (tiledResidualZJointField G U ν hν (FiniteCell.pair p (s • p)) 0) 0
  have hnorm1 := FiniteRangeJointField.norm_l2_sq D
    (tiledResidualZJointField G U ν hν (FiniteCell.pair p (s • p)) 1) 0
  simp only [tiledResidualZJointField_toFun] at hnorm0 hnorm1
  unfold celmass2CurrentSq
  rw [hnorm0, hnorm1]
  calc
    _ = 8 * (ν * ((∫ a, (tiledResidualZValue G U ν hν
        (FiniteCell.pair p (s • p)) 0 a 0) ^ 2 ∂jointLaw D U) +
        ∫ a, (tiledResidualZValue G U ν hν
        (FiniteCell.pair p (s • p)) 1 a 0) ^ 2 ∂jointLaw D U)) := by ring
    _ ≤ 8 * (s * d) := mul_le_mul_of_nonneg_left hz (by norm_num)
    _ = _ := by ring

/-- `celiso` bounds the corrector gradient by `2*s/nu`. This is the
`celener` estimate, weakened only by `sqrt d ≤ 1` and `s-nu ≤ s`. -/
theorem celmass2CellGradient_le_two_inv_nu_mul_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    celmass2CellGradient D G U ν hν (FiniteCell.pair p (s • p)) ≤
      (2 * ν⁻¹) * s := by
  let X := celmass2CellGradient D G U ν hν (FiniteCell.pair p (s • p))
  have he := integral_tiledCorrector_abs_gradientEnergy_sub_celiso
    D G U ν hν hνs hd hd1 p hp hceliso
  change |ν * X - (s - ν)| ≤ s * Real.sqrt d at he
  have hsqrt : Real.sqrt d ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hd1
  have hupper : ν * X ≤ 2 * s := by
    have habs := (abs_le.mp he).2
    change ν * X ≤ 2 * s
    nlinarith [Real.sqrt_nonneg d]
  calc
    X = ν⁻¹ * (ν * X) := by field_simp
    _ ≤ ν⁻¹ * (2 * s) :=
      mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr hν.le)
    _ = (2 * ν⁻¹) * s := by ring

/-- At any positive mass, the actual primal energy has the explicit bound
`(2*lambda*r^2+nu) * G`; afterwards `celiso` supplies `G ≤ 2*s/nu`. -/
theorem celmass2Primal_le_two_add_nu_mul_cellGradient
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {lambda : ℝ} (hlambda : 0 < lambda) :
    celmass2Primal D G U ν hν P lambda ≤
      (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
        celmass2CellGradient D G U ν hν P := by
  rw [celmass2Primal, ← twoJointMassiveEnergy_eq_actual_joint_hEnergy D U hν]
  exact twoJointMassiveEnergy_augmentedTiledTrial_le_poincare_gradient
    D G U ν hν P hlambda

/-- The common-scale potential bound is completely discharged by `celiso`.
Its constant is `2/nu`, with no additional statistical hypothesis. -/
theorem augmentedTiledTrial_norm_sq_le_commonScale_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ‖augmentedTiledTrial D G U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 ≤
      (2 * ν⁻¹) * (U.m : ℝ) ^ 2 * s := by
  have hpot := augmentedTiledTrial_norm_sq_le_radius_sq_mul_cellGradient
    D G U ν hν (FiniteCell.pair p (s • p))
  have hgrad := celmass2CellGradient_le_two_inv_nu_mul_of_celiso
    D G U ν hν hνs hd hd1 p hp hceliso
  calc
    _ ≤ (U.m : ℝ) ^ 2 * celmass2CellGradient D G U ν hν
        (FiniteCell.pair p (s • p)) := hpot
    _ ≤ (U.m : ℝ) ^ 2 * ((2 * ν⁻¹) * s) :=
      mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
    _ = _ := by ring

/-- At `lambda*r^2*s^2=1`, the local cell identity also bounds the primal
by `((2+nu)*(2/nu))*s`. -/
theorem celmass2Primal_le_commonScale_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hs : 1 ≤ s)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda r : ℝ} (hlambda : 0 < lambda) (hr : 0 < r)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1) (hmr : (U.m : ℝ) = r)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    celmass2Primal D G U ν hν (FiniteCell.pair p (s • p)) lambda ≤
      ((2 + ν) * (2 * ν⁻¹)) * s := by
  let X := celmass2CellGradient D G U ν hν (FiniteCell.pair p (s • p))
  have hgrad := celmass2CellGradient_le_two_inv_nu_mul_of_celiso
    D G U ν hν hνs hd hd1 p hp hceliso
  have hprimal := celmass2Primal_le_two_add_nu_mul_cellGradient
    D G U ν hν (FiniteCell.pair p (s • p)) hlambda
  rw [hmr] at hprimal
  have hX0 : 0 ≤ X := celmass2CellGradient_nonneg D G U ν hν _
  have hlr0 : 0 ≤ lambda * r ^ 2 := by positivity
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hlr : lambda * r ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hs2 hlr0
    simpa only [mul_one, hscale] using hmul
  have hcoeff : 2 * lambda * r ^ 2 + ν ≤ 2 + ν := by nlinarith
  have hpr : celmass2Primal D G U ν hν (FiniteCell.pair p (s • p)) lambda ≤
      (2 + ν) * X := by
    calc
      _ ≤ (2 * lambda * r ^ 2 + ν) * X := hprimal
      _ ≤ (2 + ν) * X := mul_le_mul_of_nonneg_right hcoeff hX0
  calc
    _ ≤ (2 + ν) * X := hpr
    _ ≤ (2 + ν) * ((2 * ν⁻¹) * s) := by
      apply mul_le_mul_of_nonneg_left hgrad
      positivity
    _ = _ := by ring

/-- **Reduced common-scale `celmass2` gate.** The local potential, primal,
current and corrector-gradient premises of the original theorem are proved
from its `celiso` identity. Only the genuinely nonlocal trial `L4` bound and
the two omitted-stream budgets remain statistical inputs. -/
theorem abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_localStatistics
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hs : 1 ≤ s)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ‖p‖ ^ 2 = 1) {lambda r CU4 B4 C2 : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r)
    (hCU4 : 0 ≤ CU4) (hB4 : 0 ≤ B4) (hC2 : 0 ≤ C2)
    (hU4 : ‖augmentedTiledTrialL4 D G U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 /
      (r ^ 2 * s ^ 2) ≤ CU4)
    (hN4 : (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      B4 * (s * d + s⁻¹))
    (hN2 : 4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      C2 * (s * d + s⁻¹))
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |D.scaledMassiveResponse hν.le hlambda
        (D.driftXi (fun i => (WithLp.fst (FiniteCell.pair p (s • p))).ofLp i)) -
      (s - ν)| ≤
      (1 + 2 * (2 * ν⁻¹) + (4 * (2 * ν⁻¹) + 8 + CU4 * B4 + C2) +
        2 * Real.sqrt (((2 + ν) * (2 * ν⁻¹)) *
          (4 * (2 * ν⁻¹) + 8 + CU4 * B4 + C2))) *
        (s * Real.sqrt d + 1) := by
  have hU := augmentedTiledTrial_norm_sq_le_commonScale_of_celiso
    D G U ν hν hνs hd hd1 p hp hceliso
  rw [hmr] at hU
  have hM := celmass2Primal_le_commonScale_of_celiso
    D G U ν hν hνs hs hd hd1 p hp hlambda hr hscale hmr hceliso
  have hZ := eight_nu_mul_celmass2CurrentSq_le_of_celiso
    D G U ν hν p hp hceliso
  have hG := celmass2CellGradient_le_two_inv_nu_mul_of_celiso
    D G U ν hν hνs hd hd1 p hp hceliso
  exact abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale
    D G U ν hν hνs hs hd hd1 p hp hlambda hr hscale hmr
    (CU := 2 * ν⁻¹) (CM := (2 + ν) * (2 * ν⁻¹)) (CZ := 8)
    (CG := 2 * ν⁻¹) (CU4 := CU4) (B4 := B4) (C2 := C2)
    (by positivity) (by positivity) (by norm_num) (by positivity)
    hCU4 hB4 hC2 hU hM hZ hG hU4 hN4 hN2 hceliso

end

end SquareIce.InfiniteVolume.StationaryCellTrial.Celmass2LocalStatistics
