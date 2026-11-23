import SquareIce.Probability.TiledCorrectorPredictableBracket

/-!
# The actual cell residual in `qbrack`

The one-step bracket identity is deliberately not reproved here.  We define
`cellBracketError` directly from the literal minimizing fields `F` and `R_U`.
It is half the weighted cell average of `|F|²-|R_U|²`, equivalently half of
`⟨F-R_U,F+R_U⟩_U`.  Cauchy--Schwarz and the parallelogram identity give the
sharp bound `|ε|² ≤ (s g)(d/2)`, hence `|ε| ≤ √(s g d/2)`.

The tiled full-field edge-form identities identify the `F²` part with the
covariant field used by `tiledPredictableBracketDensity`.  This file does not
assemble the four cells incident to a vertex and makes no time-integrated or
diffusive-limit assertion.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance qbrackResidualOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The symmetric cell error in `qbrack`, defined from the actual minimizing
fields rather than from the already accepted one-step bracket identity. -/
def cellBracketError {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F R : E) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (F - R) (F + R)

/-- The cell energy density `d_U^p` in the paper's `qdens`. -/
def cellBracketD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F R : E) : ℝ := ‖F‖ ^ 2 + ‖R‖ ^ 2

/-- The cell difference density `g_U^p`, including the paper's inverse
`bar{s}` normalization. -/
def cellBracketG {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (F R : E) : ℝ := s⁻¹ * ‖F - R‖ ^ 2

/-- The cell error is exactly one half of the average of `|F|²-|R|²`. -/
theorem cellBracketError_eq_half_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F R : E) :
    cellBracketError F R = (1 / 2 : ℝ) * (‖F‖ ^ 2 - ‖R‖ ^ 2) := by
  unfold cellBracketError
  simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm R F]
  ring

/-- Sharp inner-product form of the incident-minus-cell estimate. -/
theorem abs_cellBracketError_le_sqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F R : E) :
    |cellBracketError F R| ≤
      Real.sqrt (‖F - R‖ ^ 2 * (cellBracketD F R / 2)) := by
  let A : ℝ := ‖F - R‖
  let B : ℝ := ‖F + R‖
  let S : ℝ := ‖F‖ ^ 2 + ‖R‖ ^ 2
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hpar := parallelogram_law_with_norm ℝ F R
  have hplus : B ^ 2 ≤ 2 * S := by
    dsimp [A, B, S] at *
    nlinarith [sq_nonneg ‖F - R‖]
  have hc := abs_real_inner_le_norm (F - R) (F + R)
  have hcSq : |inner ℝ (F - R) (F + R)| ^ 2 ≤
      (‖F - R‖ * ‖F + R‖) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hc
  have hsquare : |cellBracketError F R| ^ 2 ≤ A ^ 2 * (S / 2) := by
    calc
      |cellBracketError F R| ^ 2 =
          (1 / 4 : ℝ) * |inner ℝ (F - R) (F + R)| ^ 2 := by
        unfold cellBracketError
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      _ ≤ (1 / 4 : ℝ) * (‖F - R‖ * ‖F + R‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hcSq (by norm_num)
      _ = A ^ 2 * (B ^ 2 / 4) := by dsimp [A, B]; ring
      _ ≤ A ^ 2 * (S / 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
        nlinarith
  have hrad : 0 ≤ A ^ 2 * (S / 2) := mul_nonneg (sq_nonneg _) (by positivity)
  have hmain : |cellBracketError F R| ≤ Real.sqrt (A ^ 2 * (S / 2)) :=
    (Real.le_sqrt (abs_nonneg _) hrad).mpr hsquare
  simpa only [A, S, cellBracketD] using hmain

/-- With `g=s⁻¹‖F-R‖²` and `d=‖F‖²+‖R‖²`, the actual cell error has the
`qbrack` upper bound with explicit constant `2⁻¹/²`. -/
theorem abs_cellBracketError_le_sqrt_s_g_d_half {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (F R : E) :
    |cellBracketError F R| ≤
      Real.sqrt (s * cellBracketG s F R * (cellBracketD F R / 2)) := by
  have h := abs_cellBracketError_le_sqrt F R
  have hcancel : s * cellBracketG s F R = ‖F - R‖ ^ 2 := by
    unfold cellBracketG
    exact mul_inv_cancel_left₀ hs.ne' _
  rwa [hcancel]

/-- The horizontal full minimizing field on a tile edge is literally the
local minimizing field of the tile containing zero. -/
theorem tiledMinimizing_cellHEdgePoint (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (e : Rect.HEdge U) :
    tiledMinimizingValue G U ν hν P 0 a (cellHEdgePoint U a.2 e) =
      localGradient U ν hν (fieldCellFaceData G U a 0) P (Sum.inl e) := by
  rw [tiledMinimizingValue_eq_datum_add_gradient, tiledGradient_cellHEdgePoint]
  change _ = WithLp.fst (localPrimalMinimizer U ν hν
    (fieldCellFaceData G U a 0) P) (Sum.inl e)
  rw [gradient_localPotential]
  rfl

/-- Vertical counterpart of `tiledMinimizing_cellHEdgePoint`. -/
theorem tiledMinimizing_cellVEdgePoint (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (e : Rect.VEdge U) :
    tiledMinimizingValue G U ν hν P 1 a (cellVEdgePoint U a.2 e) =
      localGradient U ν hν (fieldCellFaceData G U a 0) P (Sum.inr e) := by
  rw [tiledMinimizingValue_eq_datum_add_gradient, tiledGradient_cellVEdgePoint]
  change _ = WithLp.fst (localPrimalMinimizer U ν hν
    (fieldCellFaceData G U a 0) P) (Sum.inr e)
  rw [gradient_localPotential]
  rfl

/-- The horizontal covariant full-field square form is the exact local
horizontal energy; no extra boundary factor is introduced. -/
lemma cellHEdgeForm_sq_tiledMinimizing (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledMinimizingJointField G U ν hν P 0).sq.cellHEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.horizontalEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P) := by
  unfold FiniteRangeJointField.cellHEdgeForm Rect.horizontalEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _he
  change Rect.coordWeight U.n e.2 *
      (tiledMinimizingValue G U ν hν P 0 a (cellHEdgePoint U a.2 e)) ^ 2 = _
  rw [tiledMinimizing_cellHEdgePoint]
  ring

/-- Vertical counterpart of `cellHEdgeForm_sq_tiledMinimizing`. -/
lemma cellVEdgeForm_sq_tiledMinimizing (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ((tiledMinimizingJointField G U ν hν P 1).sq.cellVEdgeForm a) =
      (Rect.area U)⁻¹ * Rect.verticalEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P) := by
  unfold FiniteRangeJointField.cellVEdgeForm Rect.verticalEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _he
  change Rect.coordWeight U.m e.1 *
      (tiledMinimizingValue G U ν hν P 1 a (cellVEdgePoint U a.2 e)) ^ 2 = _
  rw [tiledMinimizing_cellVEdgePoint]
  ring

/-- The two covariant tiled square forms sum to the actual local full-field
energy used by the symmetric bracket density. -/
theorem cellMinimizingEnergy_eq_edgeForms (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) :
    ‖localGradient U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2 =
      (tiledMinimizingJointField G U ν hν P 0).sq.cellHEdgeForm a +
        (tiledMinimizingJointField G U ν hν P 1).sq.cellVEdgeForm a := by
  rw [cellHEdgeForm_sq_tiledMinimizing, cellVEdgeForm_sq_tiledMinimizing,
    Rect.norm_sq_eq_unnormalizedEnergy, Rect.unnormalizedEnergy_eq]
  ring


/-- The exact residual on the literal cell minimizer, with `F=localGradient`
and `R_U=localResidual`; this is not defined from the bracket density. -/
theorem localCellBracketError_eq_half_sq_sub (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    cellBracketError (localGradient U ν hν g P) (localResidual U ν hν g P) =
      (1 / 2 : ℝ) * (‖localGradient U ν hν g P‖ ^ 2 -
        ‖localResidual U ν hν g P‖ ^ 2) :=
  cellBracketError_eq_half_sq_sub _ _

/-- **Actual cell `qbrack` residual bound.**  The fields are the original
finite-cell minimizing `F` and `R_U`, and the scale is the literal inverse
`s`-normalized difference energy. -/
theorem abs_localCellBracketError_le_sqrt_s_g_d_half (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (g : Rect.Face U → ℝ) (P : Datum2)
    {s : ℝ} (hs : 0 < s) :
    |cellBracketError (localGradient U ν hν g P) (localResidual U ν hν g P)| ≤
      Real.sqrt (s *
        cellBracketG s (localGradient U ν hν g P) (localResidual U ν hν g P) *
        (cellBracketD (localGradient U ν hν g P) (localResidual U ν hν g P) / 2)) :=
  abs_cellBracketError_le_sqrt_s_g_d_half hs _ _

/-- Offset-averaging the two covariant full-field square forms gives exactly
the stationary full-field square moment at the origin.  This is the `F²`
portion of the symmetric bracket, not merely the corrector-gradient energy. -/
theorem integral_localMinimizing_energy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, ‖localGradient U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2 ∂jointLaw D U) =
      (∫ a, (tiledMinimizingValue G U ν hν P 0 a 0) ^ 2 ∂jointLaw D U) +
        ∫ a, (tiledMinimizingValue G U ν hν P 1 a 0) ^ 2 ∂jointLaw D U := by
  calc
    _ = ∫ a, ((tiledMinimizingJointField G U ν hν P 0).sq.cellHEdgeForm a +
        (tiledMinimizingJointField G U ν hν P 1).sq.cellVEdgeForm a) ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => cellMinimizingEnergy_eq_edgeForms G U ν hν P a)
    _ = (∫ a, (tiledMinimizingJointField G U ν hν P 0).sq.cellHEdgeForm a
        ∂jointLaw D U) +
        ∫ a, (tiledMinimizingJointField G U ν hν P 1).sq.cellVEdgeForm a
          ∂jointLaw D U := by
      rw [integral_add
        (tiledMinimizingJointField G U ν hν P 0).sq.integrable_cellHEdgeForm
        (tiledMinimizingJointField G U ν hν P 1).sq.integrable_cellVEdgeForm]
    _ = _ := by
      rw [FiniteRangeJointField.integral_cellHEdgeForm,
        FiniteRangeJointField.integral_cellVEdgeForm]
      rfl

end

end SquareIce.InfiniteVolume.StationaryCellTrial
