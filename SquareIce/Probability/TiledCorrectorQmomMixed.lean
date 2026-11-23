import SquareIce.Probability.TiledCorrectorFullFieldCellBridge

/-!
# Exact mixed cell moments for the joint full field

For two scalar full minimizing fields `F` and `K`, the Euclidean fourth power
of `(F,K)` contains the mixed term `2 * F² * K²`. This file constructs the
corresponding finite-range covariant field and proves the exact weighted cell
conversion for that term. Consequently the four-choice joint full-field
fourth moment is a sum of two scalar fourth cell energies and a mixed second
cell energy, rather than merely an upper bound obtained by dropping the mixed
term.

The process full-field moment remains bounded by the joint moment through the
nonnegative offset-marginalisation defect from `TiledCorrectorFullFieldCellBridge`.
That defect is kept explicitly. No sharp `C * r² * sbar⁸` estimate, Moser
iteration, tightness, corrector removal, `thm:main`, or `qip` is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

set_option maxHeartbeats 800000

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open InfiniteVolume

noncomputable section

namespace FiniteRangeJointField

variable {U : Rect}

/-- Pointwise product of the squares of two covariant finite-range fields.
Finite range and exact translation covariance are inherited from the two
inputs; no almost-everywhere representative or new measurability premise is
needed. -/
def sqMul (F K : FiniteRangeJointField U) : FiniteRangeJointField U where
  data := (F.data.pair K.data).map (fun f x => (f.1 x) ^ 2 * (f.2 x) ^ 2)
  covariant := by
    intro z a x
    dsimp only [FiniteRangeMap.map, FiniteRangeMap.pair]
    rw [F.covariant, K.covariant]

@[simp] lemma sqMul_toFun (F K : FiniteRangeJointField U)
    (a : Environment × GridOffset U) (x : Lattice) :
    (F.sqMul K).data.toFun a x =
      (F.data.toFun a x) ^ 2 * (K.data.toFun a x) ^ 2 := rfl

lemma integrable_sqMul_at (F K : FiniteRangeJointField U) (x : Lattice)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => (F.data.toFun a x) ^ 2 * (K.data.toFun a x) ^ 2) μ := by
  simpa only [sqMul_toFun] using (F.sqMul K).data.integrable_comp (fun H => H x)

end FiniteRangeJointField

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.CellGrid.Rect

open SquareIce CellGrid FiniteCell

/-- Horizontal weighted cell energy of `F² * K²`. -/
noncomputable def horizontalMixedSecondEnergy (U : Rect) (F K : EdgeField U) : ℝ :=
  ∑ e : HEdge U, coordWeight U.n e.2 * (F (Sum.inl e)) ^ 2 * (K (Sum.inl e)) ^ 2

/-- Vertical weighted cell energy of `F² * K²`. -/
noncomputable def verticalMixedSecondEnergy (U : Rect) (F K : EdgeField U) : ℝ :=
  ∑ e : VEdge U, coordWeight U.m e.1 * (F (Sum.inr e)) ^ 2 * (K (Sum.inr e)) ^ 2

/-- The literal area-normalised weighted cell average of `F² * K²`. -/
noncomputable def mixedSecondEnergy (U : Rect) (F K : EdgeField U) : ℝ :=
  (area U)⁻¹ *
    (horizontalMixedSecondEnergy U F K + verticalMixedSecondEnergy U F K)

lemma horizontalMixedSecondEnergy_nonneg (U : Rect) (F K : EdgeField U) :
    0 ≤ horizontalMixedSecondEnergy U F K := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (mul_nonneg (coordWeight_pos e.2).le (sq_nonneg _)) (sq_nonneg _)

lemma verticalMixedSecondEnergy_nonneg (U : Rect) (F K : EdgeField U) :
    0 ≤ verticalMixedSecondEnergy U F K := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (mul_nonneg (coordWeight_pos e.1).le (sq_nonneg _)) (sq_nonneg _)

lemma mixedSecondEnergy_nonneg (U : Rect) (F K : EdgeField U) :
    0 ≤ mixedSecondEnergy U F K := by
  exact mul_nonneg (inv_nonneg.mpr (area_pos U).le)
    (add_nonneg (horizontalMixedSecondEnergy_nonneg U F K)
      (verticalMixedSecondEnergy_nonneg U F K))

lemma mixedSecondEnergy_self (U : Rect) (F : EdgeField U) :
    mixedSecondEnergy U F F = fourthEnergy U F := by
  unfold mixedSecondEnergy fourthEnergy horizontalMixedSecondEnergy
    verticalMixedSecondEnergy horizontalFourthEnergy verticalFourthEnergy
  congr 2 <;> apply Finset.sum_congr rfl <;> intro e _ <;> ring

end SquareIce.CellGrid.Rect

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance mixedMomentOffsetProbability (U : CellGrid.Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The mixed stationary origin moment of two scalar minimizing fields. -/
noncomputable def tiledOriginMixedSecondMoment (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) (i : Axis) : ℝ :=
  ∫ a, (tiledMinimizingValue G U ν hν P i a 0) ^ 2 *
    (tiledMinimizingValue G U ν hν Q i a 0) ^ 2 ∂jointLaw D U

lemma integrable_tiledMinimizingValue_sq_mul (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) (i : Axis) (x : Lattice)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => (tiledMinimizingValue G U ν hν P i a x) ^ 2 *
      (tiledMinimizingValue G U ν hν Q i a x) ^ 2) μ := by
  simpa only [tiledMinimizingJointField_toFun] using
    (tiledMinimizingJointField G U ν hν P i).integrable_sqMul_at
      (tiledMinimizingJointField G U ν hν Q i) x

lemma cellHEdgeForm_sqMul_tiledMinimizing (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (a : Environment × GridOffset U) :
    (((tiledMinimizingJointField G U ν hν P 0).sqMul
      (tiledMinimizingJointField G U ν hν Q 0)).cellHEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.horizontalMixedSecondEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P)
        (localGradient U ν hν (fieldCellFaceData G U a 0) Q) := by
  unfold FiniteRangeJointField.cellHEdgeForm Rect.horizontalMixedSecondEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change Rect.coordWeight U.n e.2 *
    ((tiledMinimizingValue G U ν hν P 0 a (cellHEdgePoint U a.2 e)) ^ 2 *
      (tiledMinimizingValue G U ν hν Q 0 a (cellHEdgePoint U a.2 e)) ^ 2) = _
  rw [tiledMinimizing_cellHEdgePoint, tiledMinimizing_cellHEdgePoint]
  ring

lemma cellVEdgeForm_sqMul_tiledMinimizing (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (a : Environment × GridOffset U) :
    (((tiledMinimizingJointField G U ν hν P 1).sqMul
      (tiledMinimizingJointField G U ν hν Q 1)).cellVEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.verticalMixedSecondEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P)
        (localGradient U ν hν (fieldCellFaceData G U a 0) Q) := by
  unfold FiniteRangeJointField.cellVEdgeForm Rect.verticalMixedSecondEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  change Rect.coordWeight U.m e.1 *
    ((tiledMinimizingValue G U ν hν P 1 a (cellVEdgePoint U a.2 e)) ^ 2 *
      (tiledMinimizingValue G U ν hν Q 1 a (cellVEdgePoint U a.2 e)) ^ 2) = _
  rw [tiledMinimizing_cellVEdgePoint, tiledMinimizing_cellVEdgePoint]
  ring

/-- Exact deterministic conversion of the mixed weighted cell energy into
its two covariant edge forms. -/
lemma localMinimizing_mixedSecondEnergy_eq_edgeForms (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (a : Environment × GridOffset U) :
    Rect.mixedSecondEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) P)
      (localGradient U ν hν (fieldCellFaceData G U a 0) Q) =
      (((tiledMinimizingJointField G U ν hν P 0).sqMul
        (tiledMinimizingJointField G U ν hν Q 0)).cellHEdgeForm a) +
      (((tiledMinimizingJointField G U ν hν P 1).sqMul
        (tiledMinimizingJointField G U ν hν Q 1)).cellVEdgeForm a) := by
  rw [cellHEdgeForm_sqMul_tiledMinimizing, cellVEdgeForm_sqMul_tiledMinimizing]
  unfold Rect.mixedSecondEnergy
  ring

/-- Offset-to-stationary conversion for the mixed weighted cell moment. -/
theorem integral_localMinimizing_mixedSecondEnergy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    (∫ a, Rect.mixedSecondEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) P)
      (localGradient U ν hν (fieldCellFaceData G U a 0) Q) ∂jointLaw D U) =
      tiledOriginMixedSecondMoment D G U ν hν P Q 0 +
        tiledOriginMixedSecondMoment D G U ν hν P Q 1 := by
  calc
    _ = ∫ a, ((((tiledMinimizingJointField G U ν hν P 0).sqMul
        (tiledMinimizingJointField G U ν hν Q 0)).cellHEdgeForm a) +
        (((tiledMinimizingJointField G U ν hν P 1).sqMul
          (tiledMinimizingJointField G U ν hν Q 1)).cellVEdgeForm a)) ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => localMinimizing_mixedSecondEnergy_eq_edgeForms G U ν hν P Q a)
    _ = (∫ a, (((tiledMinimizingJointField G U ν hν P 0).sqMul
        (tiledMinimizingJointField G U ν hν Q 0)).cellHEdgeForm a) ∂jointLaw D U) +
        ∫ a, (((tiledMinimizingJointField G U ν hν P 1).sqMul
          (tiledMinimizingJointField G U ν hν Q 1)).cellVEdgeForm a) ∂jointLaw D U := by
      rw [integral_add
        (tiledMinimizingJointField G U ν hν P 0 |>.sqMul
          (tiledMinimizingJointField G U ν hν Q 0)).integrable_cellHEdgeForm
        (tiledMinimizingJointField G U ν hν P 1 |>.sqMul
          (tiledMinimizingJointField G U ν hν Q 1)).integrable_cellVEdgeForm]
    _ = _ := by
      rw [FiniteRangeJointField.integral_cellHEdgeForm,
        FiniteRangeJointField.integral_cellVEdgeForm]
      rfl

end
end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance mixedJumpOffsetProbability (U : CellGrid.Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Exact Euclidean fourth-power expansion; the mixed term is not estimated. -/
lemma norm_tiledJointFieldJump_pow_four_eq (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) (c : Choice)
    (a : Environment × GridOffset U) :
    ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4 =
      tiledSignedFieldJump G U ν hν P c a ^ 4 +
        2 * (tiledSignedFieldJump G U ν hν P c a ^ 2 *
          tiledSignedFieldJump G U ν hν Q c a ^ 2) +
        tiledSignedFieldJump G U ν hν Q c a ^ 4 := by
  rw [show ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4 =
    (‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 2) ^ 2 by ring,
    WithLp.prod_norm_sq_eq_of_L2]
  change (‖tiledSignedFieldJump G U ν hν P c a‖ ^ 2 +
    ‖tiledSignedFieldJump G U ν hν Q c a‖ ^ 2) ^ 2 = _
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The common jump sign disappears from the mixed squared term. -/
@[simp] lemma tiledSignedFieldJump_sq_mul_sq (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) (c : Choice)
    (a : Environment × GridOffset U) :
    tiledSignedFieldJump G U ν hν P c a ^ 2 *
        tiledSignedFieldJump G U ν hν Q c a ^ 2 =
      tiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c) ^ 2 *
        tiledMinimizingValue G U ν hν Q c.1 a (tiledJumpPoint c) ^ 2 := by
  unfold tiledSignedFieldJump
  calc
    (tiledJumpSign c * tiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c)) ^ 2 *
        (tiledJumpSign c * tiledMinimizingValue G U ν hν Q c.1 a (tiledJumpPoint c)) ^ 2 =
      tiledJumpSign c ^ 4 *
        (tiledMinimizingValue G U ν hν P c.1 a (tiledJumpPoint c) ^ 2 *
          tiledMinimizingValue G U ν hν Q c.1 a (tiledJumpPoint c) ^ 2) := by ring
    _ = _ := by rw [tiledJumpSign_pow_four, one_mul]

lemma integrable_tiledSignedFieldJump_sq_mul_sq (G : FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) (c : Choice)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => tiledSignedFieldJump G U ν hν P c a ^ 2 *
      tiledSignedFieldJump G U ν hν Q c a ^ 2) μ := by
  simpa only [tiledSignedFieldJump_sq_mul_sq] using
    integrable_tiledMinimizingValue_sq_mul G U ν hν P Q c.1 (tiledJumpPoint c) (μ := μ)

/-- Joint stationarity also removes the backward point in the mixed term. -/
lemma integral_tiledSignedFieldJump_sq_mul_sq_eq_origin (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) (c : Choice) :
    (∫ a, tiledSignedFieldJump G U ν hν P c a ^ 2 *
      tiledSignedFieldJump G U ν hν Q c a ^ 2 ∂jointLaw D U) =
      tiledOriginMixedSecondMoment D G U ν hν P Q c.1 := by
  simp_rw [tiledSignedFieldJump_sq_mul_sq]
  rcases c with ⟨i, b⟩
  cases b with
  | false =>
      simp only [tiledJumpPoint, Bool.false_eq_true, ↓reduceIte]
      simpa only [zero_sub, tiledOriginMixedSecondMoment] using
        (integral_jointBackward_of_covariant D U
          (fun a x => (tiledMinimizingValue G U ν hν P i a x) ^ 2 *
            (tiledMinimizingValue G U ν hν Q i a x) ^ 2)
          (by
            intro z a x
            rw [tiledMinimizingValue_translate, tiledMinimizingValue_translate]) i 0)
  | true =>
      simp [tiledOriginMixedSecondMoment, tiledJumpPoint]

/-- Exact one-choice fourth moment, retaining both scalar terms and their
mixed second moment. -/
lemma integral_tiledJointFieldJump_norm_pow_four (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) (c : Choice) :
    (∫ a, ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4 ∂jointLaw D U) =
      tiledOriginFourthMoment D G U ν hν P c.1 +
        2 * tiledOriginMixedSecondMoment D G U ν hν P Q c.1 +
        tiledOriginFourthMoment D G U ν hν Q c.1 := by
  let hP := integrable_tiledSignedFieldJump_pow_four G U ν hν P c (μ := jointLaw D U)
  let hQ := integrable_tiledSignedFieldJump_pow_four G U ν hν Q c (μ := jointLaw D U)
  let hX := integrable_tiledSignedFieldJump_sq_mul_sq G U ν hν P Q c (μ := jointLaw D U)
  have h2X : Integrable (fun a => 2 * (tiledSignedFieldJump G U ν hν P c a ^ 2 *
      tiledSignedFieldJump G U ν hν Q c a ^ 2)) (jointLaw D U) := hX.const_mul 2
  calc
    _ = ∫ a, (tiledSignedFieldJump G U ν hν P c a ^ 4 +
        2 * (tiledSignedFieldJump G U ν hν P c a ^ 2 *
          tiledSignedFieldJump G U ν hν Q c a ^ 2) +
        tiledSignedFieldJump G U ν hν Q c a ^ 4) ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => norm_tiledJointFieldJump_pow_four_eq G U ν hν P Q c a)
    _ = (∫ a, (tiledSignedFieldJump G U ν hν P c a ^ 4 +
        2 * (tiledSignedFieldJump G U ν hν P c a ^ 2 *
          tiledSignedFieldJump G U ν hν Q c a ^ 2)) ∂jointLaw D U) +
        ∫ a, tiledSignedFieldJump G U ν hν Q c a ^ 4 ∂jointLaw D U := by
      exact integral_add (hP.add h2X) hQ
    _ = (∫ a, tiledSignedFieldJump G U ν hν P c a ^ 4 ∂jointLaw D U) +
        (∫ a, 2 * (tiledSignedFieldJump G U ν hν P c a ^ 2 *
          tiledSignedFieldJump G U ν hν Q c a ^ 2) ∂jointLaw D U) +
        ∫ a, tiledSignedFieldJump G U ν hν Q c a ^ 4 ∂jointLaw D U := by
      exact congrArg (fun z : ℝ => z + ∫ a, tiledSignedFieldJump G U ν hν Q c a ^ 4
        ∂jointLaw D U) (integral_add hP h2X)
    _ = _ := by
      rw [integral_const_mul, integral_tiledSignedFieldJump_pow_four_eq_origin,
        integral_tiledSignedFieldJump_sq_mul_sq_eq_origin,
        integral_tiledSignedFieldJump_pow_four_eq_origin]

lemma integrable_tiledJointFieldJump_pow_four (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) (c : Choice) :
    Integrable (fun a => ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4) (jointLaw D U) := by
  apply (integrable_tiledJointFieldFourthEnvelope D G U ν hν P Q).mono'
    ((measurable_tiledJointFieldJump G U ν hν P Q c).norm.pow_const 4).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4)]
  unfold tiledJointFieldFourthEnvelope
  exact Finset.single_le_sum
    (f := fun k : Choice => ‖tiledJointFieldJump G U ν hν P Q k a‖ ^ 4)
    (fun k _ => by positivity) (Finset.mem_univ c)

/-- The two signs for each axis contribute exactly a factor two in the mixed
term as well. -/
lemma sum_integral_tiledSignedFieldJump_sq_mul_sq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    (∑ c : Choice, ∫ a, tiledSignedFieldJump G U ν hν P c a ^ 2 *
      tiledSignedFieldJump G U ν hν Q c a ^ 2 ∂jointLaw D U) =
      2 * (tiledOriginMixedSecondMoment D G U ν hν P Q 0 +
        tiledOriginMixedSecondMoment D G U ν hν P Q 1) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, integral_tiledSignedFieldJump_sq_mul_sq_eq_origin]
  simp only [Fin.sum_univ_two]
  ring

/-- **Exact four-choice joint full-field fourth moment at stationary origin.**
No mixed-component inequality is used. -/
theorem tiledJointFieldFourthMoment_eq_originMoments (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    tiledJointFieldFourthMoment D G U ν hν P Q =
      2 * (tiledOriginFourthMoment D G U ν hν P 0 +
        tiledOriginFourthMoment D G U ν hν P 1 +
        tiledOriginFourthMoment D G U ν hν Q 0 +
        tiledOriginFourthMoment D G U ν hν Q 1) +
      4 * (tiledOriginMixedSecondMoment D G U ν hν P Q 0 +
        tiledOriginMixedSecondMoment D G U ν hν P Q 1) := by
  unfold tiledJointFieldFourthMoment tiledJointFieldFourthEnvelope
  calc
    (∫ a, ∑ c : Choice, ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4 ∂jointLaw D U) =
        ∑ c : Choice, ∫ a, ‖tiledJointFieldJump G U ν hν P Q c a‖ ^ 4 ∂jointLaw D U := by
      apply integral_finsetSum
      intro c _
      exact integrable_tiledJointFieldJump_pow_four D G U ν hν P Q c
    _ = ∑ c : Choice, ((∫ a, tiledSignedFieldJump G U ν hν P c a ^ 4 ∂jointLaw D U) +
        2 * (∫ a, tiledSignedFieldJump G U ν hν P c a ^ 2 *
          tiledSignedFieldJump G U ν hν Q c a ^ 2 ∂jointLaw D U) +
        ∫ a, tiledSignedFieldJump G U ν hν Q c a ^ 4 ∂jointLaw D U) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [integral_tiledJointFieldJump_norm_pow_four,
        integral_tiledSignedFieldJump_pow_four_eq_origin,
        integral_tiledSignedFieldJump_sq_mul_sq_eq_origin,
        integral_tiledSignedFieldJump_pow_four_eq_origin]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_integral_tiledSignedFieldJump_pow_four,
        sum_integral_tiledSignedFieldJump_sq_mul_sq]
      ring

/-- **Exact all-cell assembly of the joint fourth envelope.** The first term
is twice the sum of the two scalar fourth cell energies; the second is four
times the literal weighted `F_P² F_Q²` cell energy. -/
theorem tiledJointFieldFourthMoment_eq_cellEnergies (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    tiledJointFieldFourthMoment D G U ν hν P Q =
      2 * (((∫ a, Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U) +
        ∫ a, Rect.fourthEnergy U
          (localGradient U ν hν (fieldCellFaceData G U a 0) Q) ∂jointLaw D U)) +
      4 * (∫ a, Rect.mixedSecondEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P)
        (localGradient U ν hν (fieldCellFaceData G U a 0) Q) ∂jointLaw D U) := by
  rw [tiledJointFieldFourthMoment_eq_originMoments]
  have hP := integral_localMinimizing_fourthEnergy_eq_originMoments D G U ν hν P
  have hQ := integral_localMinimizing_fourthEnergy_eq_originMoments D G U ν hν Q
  have hX := integral_localMinimizing_mixedSecondEnergy D G U ν hν P Q
  linarith

/-- The original coordinate trial-vector full-field moment plus its exact
nonnegative offset-marginalisation defect has the same all-cell expression.
No equality between the process moment and the joint envelope is asserted. -/
theorem fullFieldFourthMoment_add_defect_eq_cellEnergies (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) +
      tiledOffsetMarginalFourthDefect D G U ν hν qP qQ =
    2 * (((∫ a, Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0)
          (coordinateDatum 0 qP)) ∂jointLaw D U) +
      ∫ a, Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0)
          (coordinateDatum 1 qQ)) ∂jointLaw D U)) +
    4 * (∫ a, Rect.mixedSecondEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) (coordinateDatum 0 qP))
      (localGradient U ν hν (fieldCellFaceData G U a 0) (coordinateDatum 1 qQ))
      ∂jointLaw D U) := by
  rw [fullFieldFourthMoment_add_tiledOffsetMarginalFourthDefect,
    tiledJointFieldFourthMoment_eq_cellEnergies]

/-- Direct qjump-client form for the actual process full-field moment. The
left side is not a corrector-value moment or a rectangle energy. -/
theorem fullFieldFourthMoment_le_exact_cellEnergies (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ≤
    2 * (((∫ a, Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0)
          (coordinateDatum 0 qP)) ∂jointLaw D U) +
      ∫ a, Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0)
          (coordinateDatum 1 qQ)) ∂jointLaw D U)) +
    4 * (∫ a, Rect.mixedSecondEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) (coordinateDatum 0 qP))
      (localGradient U ν hν (fieldCellFaceData G U a 0) (coordinateDatum 1 qQ))
      ∂jointLaw D U) := by
  rw [← tiledJointFieldFourthMoment_eq_cellEnergies]
  exact fullFieldFourthMoment_le_tiledJointFieldFourthMoment D G U ν hν qP qQ

end
end SquareIce.FullPlaneWalk
