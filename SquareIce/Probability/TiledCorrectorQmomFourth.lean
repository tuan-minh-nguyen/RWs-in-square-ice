import SquareIce.Probability.TiledCorrectorQbrackResidual

/-!
# Fourth cell moments of the actual tiled minimizing field

The existing cell-to-stationary conversion is quadratic. This file applies it
again to squared covariant fields, obtaining the literal weighted fourth cell
moment. The full field is `F = p + ∇u`, not the corrector value `u`. Convexity
reduces its fourth moment to datum fourth powers and stationary gradient fourth
moments. No Moser iteration or sharp `C*r^2*sbar^8` conclusion is supplied.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory InnerProductSpace

namespace SquareIce

/-- Sharp real form of `(a+b)^4 ≤ 8(a^4+b^4)`. -/
lemma add_pow_four_le_eight_real (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h₁ : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have h₂ : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have hsq : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
    exact (sq_le_sq₀ (sq_nonneg _) (by positivity)).mpr h₁
  nlinarith

namespace CellGrid.Rect

/-- Unnormalized horizontal fourth energy with the original boundary weights. -/
noncomputable def horizontalFourthEnergy (U : Rect) (F : EdgeField U) : ℝ :=
  ∑ e : HEdge U, coordWeight U.n e.2 * F (Sum.inl e) ^ 4

/-- Unnormalized vertical fourth energy with the original boundary weights. -/
noncomputable def verticalFourthEnergy (U : Rect) (F : EdgeField U) : ℝ :=
  ∑ e : VEdge U, coordWeight U.m e.1 * F (Sum.inr e) ^ 4

/-- The literal weighted cell average `⟨|F|^4⟩_U`. -/
noncomputable def fourthEnergy (U : Rect) (F : EdgeField U) : ℝ :=
  (area U)⁻¹ * (horizontalFourthEnergy U F + verticalFourthEnergy U F)

lemma horizontalFourthEnergy_nonneg (U : Rect) (F : EdgeField U) :
    0 ≤ horizontalFourthEnergy U F := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (coordWeight_pos e.2).le (by positivity)

lemma verticalFourthEnergy_nonneg (U : Rect) (F : EdgeField U) :
    0 ≤ verticalFourthEnergy U F := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (coordWeight_pos e.1).le (by positivity)

lemma fourthEnergy_nonneg (U : Rect) (F : EdgeField U) :
    0 ≤ fourthEnergy U F := by
  exact mul_nonneg (inv_nonneg.mpr (area_pos U).le)
    (add_nonneg (horizontalFourthEnergy_nonneg U F) (verticalFourthEnergy_nonneg U F))

private lemma weighted_sum_add_pow_four_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : ι → ℝ) :
    (∑ i, w i * (a i + b i) ^ 4) ≤
      8 * ((∑ i, w i * a i ^ 4) + ∑ i, w i * b i ^ 4) := by
  calc
    (∑ i, w i * (a i + b i) ^ 4) ≤
        ∑ i, w i * (8 * (a i ^ 4 + b i ^ 4)) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (add_pow_four_le_eight_real (a i) (b i)) (hw i)
    _ = 8 * ((∑ i, w i * a i ^ 4) + ∑ i, w i * b i ^ 4) := by
      calc
        (∑ i, w i * (8 * (a i ^ 4 + b i ^ 4))) =
            ∑ i, (8 * (w i * a i ^ 4) + 8 * (w i * b i ^ 4)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring

/-- Fourth-energy convexity in the original weighted cell norm. -/
lemma fourthEnergy_add_le_eight (U : Rect) (A B : EdgeField U) :
    fourthEnergy U (A + B) ≤ 8 * (fourthEnergy U A + fourthEnergy U B) := by
  have hh := weighted_sum_add_pow_four_le
    (fun e : HEdge U => coordWeight U.n e.2) (fun e => (coordWeight_pos e.2).le)
    (fun e => A (Sum.inl e)) (fun e => B (Sum.inl e))
  have hv := weighted_sum_add_pow_four_le
    (fun e : VEdge U => coordWeight U.m e.1) (fun e => (coordWeight_pos e.1).le)
    (fun e => A (Sum.inr e)) (fun e => B (Sum.inr e))
  have hA : 0 ≤ (area U)⁻¹ := inv_nonneg.mpr (area_pos U).le
  change (∑ e : HEdge U, coordWeight U.n e.2 *
      (A (Sum.inl e) + B (Sum.inl e)) ^ 4) ≤
    8 * ((∑ e : HEdge U, coordWeight U.n e.2 * A (Sum.inl e) ^ 4) +
      ∑ e : HEdge U, coordWeight U.n e.2 * B (Sum.inl e) ^ 4) at hh
  change (∑ e : VEdge U, coordWeight U.m e.1 *
      (A (Sum.inr e) + B (Sum.inr e)) ^ 4) ≤
    8 * ((∑ e : VEdge U, coordWeight U.m e.1 * A (Sum.inr e) ^ 4) +
      ∑ e : VEdge U, coordWeight U.m e.1 * B (Sum.inr e) ^ 4) at hv
  have h := add_le_add hh hv
  have hm := mul_le_mul_of_nonneg_left h hA
  have haddEdge (e : Edge U) : (A + B) e = A e + B e := rfl
  unfold fourthEnergy horizontalFourthEnergy verticalFourthEnergy
  simp only [haddEdge]
  nlinarith

end CellGrid.Rect
end SquareIce

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance qmomFourthOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

namespace FiniteRangeJointField

variable {U : Rect}

lemma sq_sq_toFun (F : FiniteRangeJointField U)
    (a : Environment × GridOffset U) (x : Lattice) :
    F.sq.sq.data.toFun a x = (F.data.toFun a x) ^ 4 := by
  change ((F.data.toFun a x) ^ 2) ^ 2 = _
  ring

lemma integrable_fourth_atZero (F : FiniteRangeJointField U)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => (F.data.toFun a 0) ^ 4) μ := by
  simpa only [sq_sq_toFun] using F.sq.sq.integrable_atZero

end FiniteRangeJointField

/-- Horizontal fourth cell form of the literal minimizing field. -/
lemma cellHEdgeForm_sq_sq_tiledMinimizing (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledMinimizingJointField G U ν hν P 0).sq.sq.cellHEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.horizontalFourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P) := by
  unfold FiniteRangeJointField.cellHEdgeForm Rect.horizontalFourthEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change Rect.coordWeight U.n e.2 *
      ((tiledMinimizingValue G U ν hν P 0 a (cellHEdgePoint U a.2 e)) ^ 2) ^ 2 = _
  rw [tiledMinimizing_cellHEdgePoint]
  ring

/-- Vertical fourth cell form of the literal minimizing field. -/
lemma cellVEdgeForm_sq_sq_tiledMinimizing (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledMinimizingJointField G U ν hν P 1).sq.sq.cellVEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.verticalFourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P) := by
  unfold FiniteRangeJointField.cellVEdgeForm Rect.verticalFourthEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change Rect.coordWeight U.m e.1 *
      ((tiledMinimizingValue G U ν hν P 1 a (cellVEdgePoint U a.2 e)) ^ 2) ^ 2 = _
  rw [tiledMinimizing_cellVEdgePoint]
  ring

/-- The weighted fourth cell moment is the sum of two covariant edge forms. -/
lemma localMinimizing_fourthEnergy_eq_edgeForms (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    Rect.fourthEnergy U (localGradient U ν hν (fieldCellFaceData G U a 0) P) =
      (tiledMinimizingJointField G U ν hν P 0).sq.sq.cellHEdgeForm a +
        (tiledMinimizingJointField G U ν hν P 1).sq.sq.cellVEdgeForm a := by
  rw [cellHEdgeForm_sq_sq_tiledMinimizing, cellVEdgeForm_sq_sq_tiledMinimizing]
  unfold Rect.fourthEnergy
  ring

/-- Horizontal fourth cell form of the corrector gradient alone. -/
lemma cellHEdgeForm_sq_sq_tiledGradient (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledGradientJointField G U ν hν P 0).sq.sq.cellHEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.horizontalFourthEnergy U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) := by
  unfold FiniteRangeJointField.cellHEdgeForm Rect.horizontalFourthEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change Rect.coordWeight U.n e.2 *
      ((tiledGradientValue G U ν hν P 0 a (cellHEdgePoint U a.2 e)) ^ 2) ^ 2 = _
  rw [tiledGradient_cellHEdgePoint, Rect.dirichletGradient_apply]
  ring

/-- Vertical fourth cell form of the corrector gradient alone. -/
lemma cellVEdgeForm_sq_sq_tiledGradient (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledGradientJointField G U ν hν P 1).sq.sq.cellVEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.verticalFourthEnergy U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) := by
  unfold FiniteRangeJointField.cellVEdgeForm Rect.verticalFourthEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change Rect.coordWeight U.m e.1 *
      ((tiledGradientValue G U ν hν P 1 a (cellVEdgePoint U a.2 e)) ^ 2) ^ 2 = _
  rw [tiledGradient_cellVEdgePoint, Rect.dirichletGradient_apply]
  ring

/-- The corrector-gradient fourth cell moment, kept separate from `M4(u)`. -/
lemma cellGradient_fourthEnergy_eq_edgeForms (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    Rect.fourthEnergy U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) =
      (tiledGradientJointField G U ν hν P 0).sq.sq.cellHEdgeForm a +
        (tiledGradientJointField G U ν hν P 1).sq.sq.cellVEdgeForm a := by
  rw [cellHEdgeForm_sq_sq_tiledGradient, cellVEdgeForm_sq_sq_tiledGradient]
  unfold Rect.fourthEnergy
  ring

/-- Exact offset-to-stationary conversion for `E⟨|F|^4⟩_U`. -/
theorem integral_localMinimizing_fourthEnergy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U) =
      (∫ a, (tiledMinimizingValue G U ν hν P 0 a 0) ^ 4 ∂jointLaw D U) +
        ∫ a, (tiledMinimizingValue G U ν hν P 1 a 0) ^ 4 ∂jointLaw D U := by
  calc
    _ = ∫ a, ((tiledMinimizingJointField G U ν hν P 0).sq.sq.cellHEdgeForm a +
        (tiledMinimizingJointField G U ν hν P 1).sq.sq.cellVEdgeForm a)
        ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => localMinimizing_fourthEnergy_eq_edgeForms G U ν hν P a)
    _ = (∫ a, (tiledMinimizingJointField G U ν hν P 0).sq.sq.cellHEdgeForm a
        ∂jointLaw D U) + ∫ a, (tiledMinimizingJointField G U ν hν P 1).sq.sq.cellVEdgeForm a
        ∂jointLaw D U := by
      rw [integral_add
        (tiledMinimizingJointField G U ν hν P 0).sq.sq.integrable_cellHEdgeForm
        (tiledMinimizingJointField G U ν hν P 1).sq.sq.integrable_cellVEdgeForm]
    _ = _ := by
      rw [FiniteRangeJointField.integral_cellHEdgeForm,
        FiniteRangeJointField.integral_cellVEdgeForm]
      simp only [FiniteRangeJointField.sq_sq_toFun, tiledMinimizingJointField_toFun]

/-- Exact offset-to-stationary conversion for the fourth moment of `∇u`. -/
theorem integral_tiledGradient_fourthEnergy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, Rect.fourthEnergy U (Rect.dirichletGradient U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P)) ∂jointLaw D U) =
      (∫ a, (tiledGradientValue G U ν hν P 0 a 0) ^ 4 ∂jointLaw D U) +
        ∫ a, (tiledGradientValue G U ν hν P 1 a 0) ^ 4 ∂jointLaw D U := by
  calc
    _ = ∫ a, ((tiledGradientJointField G U ν hν P 0).sq.sq.cellHEdgeForm a +
        (tiledGradientJointField G U ν hν P 1).sq.sq.cellVEdgeForm a)
        ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => cellGradient_fourthEnergy_eq_edgeForms G U ν hν P a)
    _ = (∫ a, (tiledGradientJointField G U ν hν P 0).sq.sq.cellHEdgeForm a
        ∂jointLaw D U) + ∫ a, (tiledGradientJointField G U ν hν P 1).sq.sq.cellVEdgeForm a
        ∂jointLaw D U := by
      rw [integral_add
        (tiledGradientJointField G U ν hν P 0).sq.sq.integrable_cellHEdgeForm
        (tiledGradientJointField G U ν hν P 1).sq.sq.integrable_cellVEdgeForm]
    _ = _ := by
      rw [FiniteRangeJointField.integral_cellHEdgeForm,
        FiniteRangeJointField.integral_cellVEdgeForm]
      simp only [FiniteRangeJointField.sq_sq_toFun, tiledGradientJointField_toFun]

/-- Deterministic cell form of the full-field reduction, using the literal
`localGradient = datumConstant + dirichletGradient localPotential` identity. -/
theorem localGradient_fourthEnergy_le_datum_add_gradient
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g : Rect.Face U → ℝ) (P : Datum2) :
    Rect.fourthEnergy U (localGradient U ν hν g P) ≤
      8 * (Rect.fourthEnergy U (datumConstant U (WithLp.fst P)) +
        Rect.fourthEnergy U (Rect.dirichletGradient U (localPotential U ν hν g P))) := by
  unfold localGradient
  rw [gradient_localPotential]
  exact Rect.fourthEnergy_add_le_eight U _ _

/-- Full-field fourth-moment reduction to datum and gradient fourth moments. -/
theorem integral_localMinimizing_fourthEnergy_le_datum_add_gradient
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U) ≤
      8 * (((WithLp.fst P).ofLp 0) ^ 4 + ((WithLp.fst P).ofLp 1) ^ 4) +
        8 * ((∫ a, (tiledGradientValue G U ν hν P 0 a 0) ^ 4 ∂jointLaw D U) +
          ∫ a, (tiledGradientValue G U ν hν P 1 a 0) ^ 4 ∂jointLaw D U) := by
  rw [integral_localMinimizing_fourthEnergy D G U ν hν P]
  have hadd : (fun a => (tiledMinimizingValue G U ν hν P 0 a 0) ^ 4 +
      (tiledMinimizingValue G U ν hν P 1 a 0) ^ 4) = fun a =>
        (((WithLp.fst P).ofLp 0 + tiledGradientValue G U ν hν P 0 a 0) ^ 4 +
          ((WithLp.fst P).ofLp 1 + tiledGradientValue G U ν hν P 1 a 0) ^ 4) := by
    funext a
    rw [tiledMinimizingValue_eq_datum_add_gradient,
      tiledMinimizingValue_eq_datum_add_gradient]
  have hF0 : Integrable (fun a =>
      (tiledMinimizingValue G U ν hν P 0 a 0) ^ 4) (jointLaw D U) := by
    simpa only [tiledMinimizingJointField_toFun] using
      (tiledMinimizingJointField G U ν hν P 0).integrable_fourth_atZero (μ := jointLaw D U)
  have hF1 : Integrable (fun a =>
      (tiledMinimizingValue G U ν hν P 1 a 0) ^ 4) (jointLaw D U) := by
    simpa only [tiledMinimizingJointField_toFun] using
      (tiledMinimizingJointField G U ν hν P 1).integrable_fourth_atZero (μ := jointLaw D U)
  have hG0 : Integrable (fun a =>
      (tiledGradientValue G U ν hν P 0 a 0) ^ 4) (jointLaw D U) := by
    simpa only [tiledGradientJointField_toFun] using
      (tiledGradientJointField G U ν hν P 0).integrable_fourth_atZero (μ := jointLaw D U)
  have hG1 : Integrable (fun a =>
      (tiledGradientValue G U ν hν P 1 a 0) ^ 4) (jointLaw D U) := by
    simpa only [tiledGradientJointField_toFun] using
      (tiledGradientJointField G U ν hν P 1).integrable_fourth_atZero (μ := jointLaw D U)
  rw [← integral_add hF0 hF1, hadd]
  calc
    (∫ a, (((WithLp.fst P).ofLp 0 + tiledGradientValue G U ν hν P 0 a 0) ^ 4 +
        ((WithLp.fst P).ofLp 1 + tiledGradientValue G U ν hν P 1 a 0) ^ 4)
        ∂jointLaw D U) ≤
        ∫ a, (8 * (((WithLp.fst P).ofLp 0) ^ 4 +
            (tiledGradientValue G U ν hν P 0 a 0) ^ 4) +
          8 * (((WithLp.fst P).ofLp 1) ^ 4 +
            (tiledGradientValue G U ν hν P 1 a 0) ^ 4)) ∂jointLaw D U := by
      apply integral_mono
      · apply (hF0.add hF1).congr
        filter_upwards with a
        dsimp only [Pi.add_apply]
        rw [tiledMinimizingValue_eq_datum_add_gradient,
          tiledMinimizingValue_eq_datum_add_gradient]
      · have h0 : Integrable (fun a => 8 * (((WithLp.fst P).ofLp 0) ^ 4 +
            (tiledGradientValue G U ν hν P 0 a 0) ^ 4)) (jointLaw D U) := by
          exact ((integrable_const _).add hG0).const_mul 8
        have h1 : Integrable (fun a => 8 * (((WithLp.fst P).ofLp 1) ^ 4 +
            (tiledGradientValue G U ν hν P 1 a 0) ^ 4)) (jointLaw D U) := by
          exact ((integrable_const _).add hG1).const_mul 8
        exact h0.add h1
      · intro a
        exact add_le_add (add_pow_four_le_eight_real _ _) (add_pow_four_le_eight_real _ _)
    _ = _ := by
      rw [integral_add]
      · simp_rw [integral_const_mul]
        rw [integral_add (integrable_const _) hG0]
        rw [integral_add (integrable_const _) hG1]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
          one_smul]
        ring
      · exact ((integrable_const _).add hG0).const_mul 8
      · exact ((integrable_const _).add hG1).const_mul 8

end

end SquareIce.InfiniteVolume.StationaryCellTrial
