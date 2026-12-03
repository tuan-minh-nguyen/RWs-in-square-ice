/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorGluingClient
import SquareIce.Components.CumulativeFairResidual
import SquareIce.InfiniteVolume.NativeO3QmomFourth

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

/-!
# Fourth-moment budget for the genuine wide-corrector insertion defect

The residual whose square occurs in `insertionDefectEnergy` is decomposed into
four terms: the macro dual defect, the added stream on the macro primal, the
old stream on the macro primal defect, and the projected old corrector.  The
last term is retained.  Cauchy--Schwarz converts every stream second moment
into a product of genuine fourth moments.  No smallness of any moment is
assumed.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect
open SquareIce.InfiniteVolume.NativeO3MaximumMoments

noncomputable section

/-- The square of a four-term sum is at most four times the sum of the
squares.  This elementary form avoids losing any of the four residual terms. -/
theorem norm_add_four_sq_le {H : Type*} [NormedAddCommGroup H]
    (x y z w : H) :
    ‖x + y + z + w‖ ^ 2 ≤
      4 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have htri : ‖x + y + z + w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
    calc
      ‖x + y + z + w‖ ≤ ‖x + y + z‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (‖x + y‖ + ‖z‖) + ‖w‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ ((‖x‖ + ‖y‖) + ‖z‖) + ‖w‖ := by
        gcongr
        exact norm_add_le _ _
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
  have hreal (a b c d : ℝ) :
      (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  exact hsq.trans (hreal _ _ _ _)

/-- Every face square is below the defined cell maximum square. -/
theorem sq_le_cellFaceMaxSq (U : Rect) (g : Face U → ℝ) (z : Face U) :
    g z ^ 2 ≤ cellFaceMaxSq U g := by
  unfold cellFaceMaxSq
  exact Finset.le_sup' (fun w : Face U => g w ^ 2) (Finset.mem_univ z)

/-- Pointwise stream estimate using the actual cell maximum, before any
probabilistic assumption. -/
theorem streamOperator_norm_sq_le_cellFaceMaxSq (U : Rect)
    (g : Face U → ℝ) (F : EdgeField U) :
    ‖streamOperator U g F‖ ^ 2 ≤ 4 * cellFaceMaxSq U g * ‖F‖ ^ 2 := by
  have hg (z : Face U) : |g z| ≤ Real.sqrt (cellFaceMaxSq U g) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (cellFaceMaxSq_nonneg U g)]
    exact sq_le_cellFaceMaxSq U g z
  have h := streamOperator_norm_apply_le U g F hg
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  calc
    ‖streamOperator U g F‖ ^ 2 ≤
        (2 * Real.sqrt (cellFaceMaxSq U g) * ‖F‖) ^ 2 := hs
    _ = 4 * cellFaceMaxSq U g * ‖F‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (cellFaceMaxSq_nonneg U g)]
      ring

/-- The macro-residual-minus-projection decomposition, retaining its exact
signs. -/
theorem macroResidual_sub_projected_eq_four_terms (U : Rect) (ν : ℝ)
    (hν : 0 < ν) (g ψ : Face U → ℝ) (P : Datum2) (F J : EdgeField U) :
    macroResidualDefect U g ψ P F J - projectedCorrectorDefect U ν hν g ψ P =
      macroDualDefect U P J + (-streamOperator U ψ F) +
        (-streamOperator U g (macroPrimalDefect U P F)) +
        (-projectedCorrectorDefect U ν hν g ψ P) := by
  unfold macroResidualDefect macroDualDefect
  abel

/-- Exact pointwise four-term budget for the insertion defect. -/
theorem insertionDefectEnergy_le_four_terms (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Face U → ℝ) (P : Datum2) (F J : EdgeField U) :
    insertionDefectEnergy U ν hν g ψ P F J ≤
      ν * ‖macroPrimalDefect U P F‖ ^ 2 + 4 * ν⁻¹ *
        (‖macroDualDefect U P J‖ ^ 2 + ‖streamOperator U ψ F‖ ^ 2 +
          ‖streamOperator U g (macroPrimalDefect U P F)‖ ^ 2 +
          ‖projectedCorrectorDefect U ν hν g ψ P‖ ^ 2) := by
  have hdecomp := macroResidual_sub_projected_eq_four_terms U ν hν g ψ P F J
  have hnorm := norm_add_four_sq_le
    (macroDualDefect U P J) (-streamOperator U ψ F)
    (-streamOperator U g (macroPrimalDefect U P F))
    (-projectedCorrectorDefect U ν hν g ψ P)
  simp only [norm_neg] at hnorm
  rw [← hdecomp] at hnorm
  unfold insertionDefectEnergy
  have hmul := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hν.le)
  nlinarith

/-- Finite-range Cauchy--Schwarz input for a stream square.  Its RHS is the
product of a fourth source-height moment and a fourth edge-field moment. -/
theorem integral_streamOperator_norm_sq_le_fourth
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (A : FiniteRangeMap α β) (U : Rect)
    (g : β → Face U → ℝ) (F : β → EdgeField U) :
    (∫ a, ‖streamOperator U (g (A.toFun a)) (F (A.toFun a))‖ ^ 2 ∂μ) ≤
      4 * Real.sqrt (∫ a, cellFaceMaxSq U (g (A.toFun a)) ^ 2 ∂μ) *
        Real.sqrt (∫ a, ‖F (A.toFun a)‖ ^ 4 ∂μ) := by
  let e : α → ℝ := fun a =>
    ‖streamOperator U (g (A.toFun a)) (F (A.toFun a))‖ ^ 2 / 4
  let X : α → ℝ := fun a => cellFaceMaxSq U (g (A.toFun a)) ^ 2
  let Y : α → ℝ := fun a => ‖F (A.toFun a)‖ ^ 4
  have hXi : Integrable X μ := A.integrable_comp (fun b => cellFaceMaxSq U (g b) ^ 2)
  have hYi : Integrable Y μ := A.integrable_comp (fun b => ‖F b‖ ^ 4)
  have hX0 : 0 ≤ᵐ[μ] X := ae_of_all _ (fun a => sq_nonneg _)
  have hY0 : 0 ≤ᵐ[μ] Y := ae_of_all _ (fun a => by positivity)
  have he : ∀ᵐ a ∂μ, |e a| ≤ Real.sqrt (X a) * Real.sqrt (Y a) := by
    filter_upwards [] with a
    have hpoint := streamOperator_norm_sq_le_cellFaceMaxSq U
      (g (A.toFun a)) (F (A.toFun a))
    have hYs : Real.sqrt (Y a) = ‖F (A.toFun a)‖ ^ 2 := by
      dsimp only [Y]
      rw [show ‖F (A.toFun a)‖ ^ 4 = (‖F (A.toFun a)‖ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rw [Real.sqrt_sq (cellFaceMaxSq_nonneg _ _), hYs]
    rw [abs_of_nonneg (by positivity : 0 ≤ e a)]
    dsimp only [e, X, Y]
    linarith
  have hcs := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    hXi hYi hX0 hY0 he
  have he0 : 0 ≤ ∫ a, e a ∂μ := integral_nonneg (fun a => by positivity)
  rw [abs_of_nonneg he0] at hcs
  have hleft : (∫ a, e a ∂μ) =
      (∫ a, ‖streamOperator U (g (A.toFun a)) (F (A.toFun a))‖ ^ 2 ∂μ) / 4 := by
    dsimp only [e]
    rw [integral_div]
  rw [hleft] at hcs
  dsimp only [X, Y] at hcs
  linarith

/-- The projected-corrector second moment uses the projection contraction and
then the same fourth-moment Cauchy--Schwarz estimate for the old corrector. -/
theorem integral_projectedCorrectorDefect_norm_sq_le_fourth
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (A : FiniteRangeMap α β) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : β → Face U → ℝ) (P : β → Datum2) :
    (∫ a, ‖projectedCorrectorDefect U ν hν (g (A.toFun a)) (ψ (A.toFun a))
      (P (A.toFun a))‖ ^ 2 ∂μ) ≤
      4 * Real.sqrt (∫ a, cellFaceMaxSq U (ψ (A.toFun a)) ^ 2 ∂μ) *
        Real.sqrt (∫ a, ‖oldCorrectorGradient U ν hν (g (A.toFun a))
          (P (A.toFun a))‖ ^ 4 ∂μ) := by
  let e : α → ℝ := fun a =>
    ‖projectedCorrectorDefect U ν hν (g (A.toFun a)) (ψ (A.toFun a))
      (P (A.toFun a))‖ ^ 2 / 4
  let X : α → ℝ := fun a => cellFaceMaxSq U (ψ (A.toFun a)) ^ 2
  let Y : α → ℝ := fun a => ‖oldCorrectorGradient U ν hν (g (A.toFun a))
    (P (A.toFun a))‖ ^ 4
  have hXi : Integrable X μ := A.integrable_comp (fun b => cellFaceMaxSq U (ψ b) ^ 2)
  have hYi : Integrable Y μ := A.integrable_comp (fun b =>
    ‖oldCorrectorGradient U ν hν (g b) (P b)‖ ^ 4)
  have hX0 : 0 ≤ᵐ[μ] X := ae_of_all _ (fun a => sq_nonneg _)
  have hY0 : 0 ≤ᵐ[μ] Y := ae_of_all _ (fun a => by positivity)
  have he : ∀ᵐ a ∂μ, |e a| ≤ Real.sqrt (X a) * Real.sqrt (Y a) := by
    filter_upwards [] with a
    have hp := projectedCorrectorDefect_norm_le U ν hν
      (g (A.toFun a)) (ψ (A.toFun a)) (P (A.toFun a))
    have hpsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hp
    have hstream := streamOperator_norm_sq_le_cellFaceMaxSq U (ψ (A.toFun a))
      (oldCorrectorGradient U ν hν (g (A.toFun a)) (P (A.toFun a)))
    have hYs : Real.sqrt (Y a) =
        ‖oldCorrectorGradient U ν hν (g (A.toFun a)) (P (A.toFun a))‖ ^ 2 := by
      dsimp only [Y]
      rw [show ‖oldCorrectorGradient U ν hν (g (A.toFun a)) (P (A.toFun a))‖ ^ 4 =
        (‖oldCorrectorGradient U ν hν (g (A.toFun a)) (P (A.toFun a))‖ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rw [Real.sqrt_sq (cellFaceMaxSq_nonneg _ _), hYs]
    rw [abs_of_nonneg (by positivity : 0 ≤ e a)]
    dsimp only [e, X, Y]
    linarith
  have hcs := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    hXi hYi hX0 hY0 he
  have he0 : 0 ≤ ∫ a, e a ∂μ := integral_nonneg (fun a => by positivity)
  rw [abs_of_nonneg he0] at hcs
  have hleft : (∫ a, e a ∂μ) =
      (∫ a, ‖projectedCorrectorDefect U ν hν (g (A.toFun a)) (ψ (A.toFun a))
        (P (A.toFun a))‖ ^ 2 ∂μ) / 4 := by
    dsimp only [e]
    rw [integral_div]
  rw [hleft] at hcs
  dsimp only [X, Y] at hcs
  linarith

/-- Projection kills the constant part of the added stream on the old
zero-boundary corrector. -/
theorem projectedCorrectorDefect_eq_centered (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Face U → ℝ) (P : Datum2) (c : ℝ) :
    projectedCorrectorDefect U ν hν g ψ P =
      projectedCorrectorDefect U ν hν g (fun x => ψ x - c) P := by
  let u := oldCorrectorGradient U ν hν g P
  have hu : u ∈ potZero U := oldCorrectorGradient_mem_potZero U ν hν g P
  have hc : streamOperator U (fun _ => c) u ∈ solZero U :=
    (streamOperator_const_map_potZero U c) ⟨u, hu, rfl⟩
  have hz : (pot U).starProjection (streamOperator U (fun _ => c) u) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (pot U)).2 hc
  have hsplit : streamOperator U ψ u =
      streamOperator U (fun x => ψ x - c) u + streamOperator U (fun _ => c) u := by
    rw [← LinearMap.add_apply, ← streamOperator_add]
    apply congrArg (fun h : Face U → ℝ => streamOperator U h u)
    funext x
    ring
  unfold projectedCorrectorDefect
  change (pot U).starProjection (streamOperator U ψ u) =
    (pot U).starProjection (streamOperator U (fun x => ψ x - c) u)
  rw [hsplit, map_add, hz, add_zero]

/-- Centered fourth-moment estimate for the projected corrector. -/
theorem integral_projectedCorrectorDefect_norm_sq_le_centered_fourth
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (A : FiniteRangeMap α β) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : β → Face U → ℝ) (P : β → Datum2) (c : β → ℝ) :
    (∫ a, ‖projectedCorrectorDefect U ν hν (g (A.toFun a)) (ψ (A.toFun a))
      (P (A.toFun a))‖ ^ 2 ∂μ) ≤
      4 * Real.sqrt (∫ a, cellFaceMaxSq U
        (fun x => ψ (A.toFun a) x - c (A.toFun a)) ^ 2 ∂μ) *
        Real.sqrt (∫ a, ‖oldCorrectorGradient U ν hν (g (A.toFun a))
          (P (A.toFun a))‖ ^ 4 ∂μ) := by
  have heq : (∫ a, ‖projectedCorrectorDefect U ν hν (g (A.toFun a))
      (ψ (A.toFun a)) (P (A.toFun a))‖ ^ 2 ∂μ) =
      ∫ a, ‖projectedCorrectorDefect U ν hν (g (A.toFun a))
        (fun x => ψ (A.toFun a) x - c (A.toFun a)) (P (A.toFun a))‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with a
    rw [projectedCorrectorDefect_eq_centered U ν hν (g (A.toFun a))
      (ψ (A.toFun a)) (P (A.toFun a)) (c (A.toFun a))]
  rw [heq]
  exact integral_projectedCorrectorDefect_norm_sq_le_fourth μ A U ν hν g
    (fun b x => ψ b x - c b) P

/-- The complete one-cell fourth-moment budget.  The three square-root
products are respectively added-stream/macro-primal, old-stream/macro-defect,
and added-stream/old-corrector. -/
noncomputable def insertionDefectFourthBudget
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (A : FiniteRangeMap α β) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : β → Face U → ℝ) (P : β → Datum2) (c : β → ℝ)
    (F J : β → EdgeField U) : ℝ :=
  ν * (∫ a, ‖macroPrimalDefect U (P (A.toFun a)) (F (A.toFun a))‖ ^ 2 ∂μ) +
    4 * ν⁻¹ * ((∫ a, ‖macroDualDefect U (P (A.toFun a)) (J (A.toFun a))‖ ^ 2 ∂μ) +
      4 * (Real.sqrt (∫ a, cellFaceMaxSq U (ψ (A.toFun a)) ^ 2 ∂μ) *
          Real.sqrt (∫ a, ‖F (A.toFun a)‖ ^ 4 ∂μ) +
        Real.sqrt (∫ a, cellFaceMaxSq U (g (A.toFun a)) ^ 2 ∂μ) *
          Real.sqrt (∫ a, ‖macroPrimalDefect U (P (A.toFun a))
            (F (A.toFun a))‖ ^ 4 ∂μ) +
        Real.sqrt (∫ a, cellFaceMaxSq U
          (fun x => ψ (A.toFun a) x - c (A.toFun a)) ^ 2 ∂μ) *
          Real.sqrt (∫ a, ‖oldCorrectorGradient U ν hν (g (A.toFun a))
            (P (A.toFun a))‖ ^ 4 ∂μ)))

/-- `celpatch` on one cell, before the macro moment bounds are inserted.
The right side contains every `ν` weight and the projected-corrector term. -/
theorem integral_insertionDefectEnergy_le_fourthBudget
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (A : FiniteRangeMap α β) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : β → Face U → ℝ) (P : β → Datum2) (c : β → ℝ)
    (F J : β → EdgeField U) :
    (∫ a, insertionDefectEnergy U ν hν (g (A.toFun a)) (ψ (A.toFun a))
      (P (A.toFun a)) (F (A.toFun a)) (J (A.toFun a)) ∂μ) ≤
      insertionDefectFourthBudget μ A U ν hν g ψ P c F J := by
  let p2 : α → ℝ := fun a => ‖macroPrimalDefect U (P (A.toFun a))
    (F (A.toFun a))‖ ^ 2
  let d2 : α → ℝ := fun a => ‖macroDualDefect U (P (A.toFun a))
    (J (A.toFun a))‖ ^ 2
  let x2 : α → ℝ := fun a => ‖streamOperator U (ψ (A.toFun a))
    (F (A.toFun a))‖ ^ 2
  let y2 : α → ℝ := fun a => ‖streamOperator U (g (A.toFun a))
    (macroPrimalDefect U (P (A.toFun a)) (F (A.toFun a)))‖ ^ 2
  let z2 : α → ℝ := fun a => ‖projectedCorrectorDefect U ν hν
    (g (A.toFun a)) (ψ (A.toFun a)) (P (A.toFun a))‖ ^ 2
  let E : α → ℝ := fun a => insertionDefectEnergy U ν hν
    (g (A.toFun a)) (ψ (A.toFun a)) (P (A.toFun a))
    (F (A.toFun a)) (J (A.toFun a))
  let T : α → ℝ := fun a => ν * p2 a + 4 * ν⁻¹ *
    (d2 a + x2 a + y2 a + z2 a)
  have hEi : Integrable E μ := A.integrable_comp (fun b =>
    insertionDefectEnergy U ν hν (g b) (ψ b) (P b) (F b) (J b))
  have hTi : Integrable T μ := A.integrable_comp (fun b =>
    ν * ‖macroPrimalDefect U (P b) (F b)‖ ^ 2 + 4 * ν⁻¹ *
      (‖macroDualDefect U (P b) (J b)‖ ^ 2 + ‖streamOperator U (ψ b) (F b)‖ ^ 2 +
        ‖streamOperator U (g b) (macroPrimalDefect U (P b) (F b))‖ ^ 2 +
        ‖projectedCorrectorDefect U ν hν (g b) (ψ b) (P b)‖ ^ 2))
  have hp2 : Integrable p2 μ := A.integrable_comp (fun b =>
    ‖macroPrimalDefect U (P b) (F b)‖ ^ 2)
  have hd2 : Integrable d2 μ := A.integrable_comp (fun b =>
    ‖macroDualDefect U (P b) (J b)‖ ^ 2)
  have hx2 : Integrable x2 μ := A.integrable_comp (fun b =>
    ‖streamOperator U (ψ b) (F b)‖ ^ 2)
  have hy2 : Integrable y2 μ := A.integrable_comp (fun b =>
    ‖streamOperator U (g b) (macroPrimalDefect U (P b) (F b))‖ ^ 2)
  have hz2 : Integrable z2 μ := A.integrable_comp (fun b =>
    ‖projectedCorrectorDefect U ν hν (g b) (ψ b) (P b)‖ ^ 2)
  have hpoint (a : α) : E a ≤ T a := insertionDefectEnergy_le_four_terms
    U ν hν (g (A.toFun a)) (ψ (A.toFun a)) (P (A.toFun a))
    (F (A.toFun a)) (J (A.toFun a))
  have hx := integral_streamOperator_norm_sq_le_fourth μ A U ψ F
  have hy := integral_streamOperator_norm_sq_le_fourth μ A U g
    (fun b => macroPrimalDefect U (P b) (F b))
  have hz := integral_projectedCorrectorDefect_norm_sq_le_centered_fourth
    μ A U ν hν g ψ P c
  have hsum : 4 * ν⁻¹ * ((∫ a, d2 a ∂μ) + (∫ a, x2 a ∂μ) +
      (∫ a, y2 a ∂μ) + (∫ a, z2 a ∂μ)) ≤
      4 * ν⁻¹ * ((∫ a, d2 a ∂μ) +
        4 * (Real.sqrt (∫ a, cellFaceMaxSq U (ψ (A.toFun a)) ^ 2 ∂μ) *
            Real.sqrt (∫ a, ‖F (A.toFun a)‖ ^ 4 ∂μ) +
          Real.sqrt (∫ a, cellFaceMaxSq U (g (A.toFun a)) ^ 2 ∂μ) *
            Real.sqrt (∫ a, ‖macroPrimalDefect U (P (A.toFun a))
              (F (A.toFun a))‖ ^ 4 ∂μ) +
          Real.sqrt (∫ a, cellFaceMaxSq U
            (fun x => ψ (A.toFun a) x - c (A.toFun a)) ^ 2 ∂μ) *
            Real.sqrt (∫ a, ‖oldCorrectorGradient U ν hν (g (A.toFun a))
              (P (A.toFun a))‖ ^ 4 ∂μ))) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (inv_nonneg.mpr hν.le))
    dsimp only [x2, y2, z2] at hx hy hz ⊢
    linarith
  calc
    (∫ a, insertionDefectEnergy U ν hν (g (A.toFun a)) (ψ (A.toFun a))
      (P (A.toFun a)) (F (A.toFun a)) (J (A.toFun a)) ∂μ) ≤ ∫ a, T a ∂μ :=
      integral_mono hEi hTi hpoint
    _ = ν * (∫ a, p2 a ∂μ) + 4 * ν⁻¹ * ((∫ a, d2 a ∂μ) +
        (∫ a, x2 a ∂μ) + (∫ a, y2 a ∂μ) + (∫ a, z2 a ∂μ)) := by
      dsimp only [T]
      rw [integral_add (f := fun a => ν * p2 a)
        (g := fun a => 4 * ν⁻¹ * (d2 a + x2 a + y2 a + z2 a))
        (hp2.const_mul ν)
        ((((hd2.add hx2).add hy2).add hz2).const_mul (4 * ν⁻¹)),
        integral_const_mul, integral_const_mul,
        integral_add (f := fun a => d2 a + x2 a + y2 a) (g := z2)
          ((hd2.add hx2).add hy2) hz2,
        integral_add (f := fun a => d2 a + x2 a) (g := y2)
          (hd2.add hx2) hy2,
        integral_add (f := d2) (g := x2) hd2 hx2]
    _ ≤ ν * (∫ a, p2 a ∂μ) + 4 * ν⁻¹ * ((∫ a, d2 a ∂μ) +
        4 * (Real.sqrt (∫ a, cellFaceMaxSq U (ψ (A.toFun a)) ^ 2 ∂μ) *
            Real.sqrt (∫ a, ‖F (A.toFun a)‖ ^ 4 ∂μ) +
          Real.sqrt (∫ a, cellFaceMaxSq U (g (A.toFun a)) ^ 2 ∂μ) *
            Real.sqrt (∫ a, ‖macroPrimalDefect U (P (A.toFun a))
              (F (A.toFun a))‖ ^ 4 ∂μ) +
          Real.sqrt (∫ a, cellFaceMaxSq U
            (fun x => ψ (A.toFun a) x - c (A.toFun a)) ^ 2 ∂μ) *
            Real.sqrt (∫ a, ‖oldCorrectorGradient U ν hν (g (A.toFun a))
              (P (A.toFun a))‖ ^ 4 ∂μ))) := add_le_add (le_refl _) hsum
    _ = insertionDefectFourthBudget μ A U ν hν g ψ P c F J := by
      rfl

/-- The literal expected tile-weighted insertion-defect sum.  Integration and
summation are interchanged only after finite-range integrability is proved. -/
theorem integral_sum_tile_insertionDefectEnergy_le_fourthBudget
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (A : (Fin N × Fin N) → FiniteRangeMap α β)
    (g ψ : (Fin N × Fin N) → β → Face (smallSquare r hr) → ℝ)
    (P : (Fin N × Fin N) → β → Datum2) (c : (Fin N × Fin N) → β → ℝ)
    (F J : (Fin N × Fin N) → β → EdgeField (smallSquare r hr))
    (ν : ℝ) (hν : 0 < ν) :
    (∫ a, ∑ q : Fin N × Fin N, tileMass N r hN hr *
      insertionDefectEnergy (smallSquare r hr) ν hν
        (g q ((A q).toFun a)) (ψ q ((A q).toFun a)) (P q ((A q).toFun a))
        (F q ((A q).toFun a)) (J q ((A q).toFun a)) ∂μ) ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        insertionDefectFourthBudget μ (A q) (smallSquare r hr) ν hν
          (g q) (ψ q) (P q) (c q) (F q) (J q) := by
  have hInt (q : Fin N × Fin N) : Integrable (fun a => tileMass N r hN hr *
      insertionDefectEnergy (smallSquare r hr) ν hν
        (g q ((A q).toFun a)) (ψ q ((A q).toFun a)) (P q ((A q).toFun a))
        (F q ((A q).toFun a)) (J q ((A q).toFun a))) μ :=
    ((A q).integrable_comp (fun b => insertionDefectEnergy (smallSquare r hr)
      ν hν (g q b) (ψ q b) (P q b) (F q b) (J q b))).const_mul _
  rw [integral_finsetSum Finset.univ (fun q _ => hInt q)]
  simp_rw [integral_const_mul]
  apply Finset.sum_le_sum
  intro q _hq
  exact mul_le_mul_of_nonneg_left
    (integral_insertionDefectEnergy_le_fourthBudget μ (A q) (smallSquare r hr)
      ν hν (g q) (ψ q) (P q) (c q) (F q) (J q))
    (tileMass_nonneg N r hN hr)

/-- Variational control of the old corrector at arbitrary positive `ν`.
This is not the coefficient-one cell-energy estimate. -/
theorem oldCorrectorGradient_norm_sq_le_variational
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g : Face U → ℝ) (P : Datum2) :
    ‖oldCorrectorGradient U ν hν g P‖ ^ 2 ≤
      4 * ‖datumConstant U (WithLp.fst P)‖ ^ 2 +
        4 * (ν⁻¹) ^ 2 * ‖datumConstant U (WithLp.snd P)‖ ^ 2 +
        16 * (ν⁻¹) ^ 2 * cellFaceMeanSq U g *
          ‖datumConstant U (WithLp.fst P)‖ ^ 2 := by
  let K := streamOperator U g
  let p := datumConstant U (WithLp.fst P)
  let q := datumConstant U (WithLp.snd P)
  let G := localGradient U ν hν g P
  have hmin := primalMinimizer_energy_le ν hν K (datumConstant U)
    (potZero U) (solZero U) P 0 (pairSubspace (potZero U) (solZero U)).zero_mem
  simp only [add_zero] at hmin
  change FiniteCell.streamEnergy ν K (localPrimalMinimizer U ν hν g P) ≤ _ at hmin
  have htrial : FiniteCell.streamEnergy ν K (constantMap (datumConstant U) P) =
      ν * ‖p‖ ^ 2 + ν⁻¹ * ‖q - K p‖ ^ 2 := by
    unfold FiniteCell.streamEnergy
    simp only [constantMap_fst, constantMap_snd, p, q, K]
  rw [htrial] at hmin
  change ν * ‖G‖ ^ 2 + ν⁻¹ * ‖localFlux U ν hν g P - K G‖ ^ 2 ≤
    ν * ‖p‖ ^ 2 + ν⁻¹ * ‖q - K p‖ ^ 2 at hmin
  have hnon : 0 ≤ ν⁻¹ * ‖localFlux U ν hν g P - K G‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _)
  have hG : ν * ‖G‖ ^ 2 ≤ ν * ‖p‖ ^ 2 + ν⁻¹ * ‖q - K p‖ ^ 2 := by
    linarith
  have hG' : ‖G‖ ^ 2 ≤ ‖p‖ ^ 2 + (ν⁻¹) ^ 2 * ‖q - K p‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hν
    calc
      ν * ‖G‖ ^ 2 ≤ ν * ‖p‖ ^ 2 + ν⁻¹ * ‖q - K p‖ ^ 2 := hG
      _ = ν * (‖p‖ ^ 2 + (ν⁻¹) ^ 2 * ‖q - K p‖ ^ 2) := by
        field_simp [hν.ne']
  have hsub : ‖G - p‖ ^ 2 ≤ 2 * (‖G‖ ^ 2 + ‖p‖ ^ 2) := by
    have ht := norm_sub_le G p
    have hs := (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
    nlinarith [sq_nonneg (‖G‖ - ‖p‖)]
  have hres : ‖q - K p‖ ^ 2 ≤ 2 * (‖q‖ ^ 2 + ‖K p‖ ^ 2) := by
    have ht := norm_sub_le q (K p)
    have hs := (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
    nlinarith [sq_nonneg (‖q‖ - ‖K p‖)]
  have hK := streamOperator_constant_norm_sq_le_meanSq U g (WithLp.fst P).ofLp
  change ‖K p‖ ^ 2 ≤ 4 * cellFaceMeanSq U g * ‖p‖ ^ 2 at hK
  unfold oldCorrectorGradient
  change ‖G - p‖ ^ 2 ≤ _
  nlinarith

/-- Fourth-power form, with the literal source mean-square fourth moment. -/
theorem oldCorrectorGradient_norm_pow_four_le_meanSq
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g : Face U → ℝ) (P : Datum2) :
    ‖oldCorrectorGradient U ν hν g P‖ ^ 4 ≤
      48 * ‖datumConstant U (WithLp.fst P)‖ ^ 4 +
        48 * ((ν⁻¹) ^ 2) ^ 2 * ‖datumConstant U (WithLp.snd P)‖ ^ 4 +
        768 * ((ν⁻¹) ^ 2) ^ 2 * ‖datumConstant U (WithLp.fst P)‖ ^ 4 *
          (cellFaceMeanSq U g) ^ 2 := by
  let p := datumConstant U (WithLp.fst P)
  let q := datumConstant U (WithLp.snd P)
  let v := (ν⁻¹) ^ 2
  let H := cellFaceMeanSq U g
  have hnorm := oldCorrectorGradient_norm_sq_le_variational U ν hν g P
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hH : 0 ≤ H := cellFaceMeanSq_nonneg U g
  have hX : 0 ≤ 4 * ‖p‖ ^ 2 + 4 * v * ‖q‖ ^ 2 + 16 * v * H * ‖p‖ ^ 2 := by
    nlinarith [mul_nonneg hv (sq_nonneg ‖q‖),
      mul_nonneg (mul_nonneg hv hH) (sq_nonneg ‖p‖), sq_nonneg ‖p‖]
  change ‖oldCorrectorGradient U ν hν g P‖ ^ 2 ≤
    4 * ‖p‖ ^ 2 + 4 * v * ‖q‖ ^ 2 + 16 * v * H * ‖p‖ ^ 2 at hnorm
  have hs := (sq_le_sq₀ (sq_nonneg ‖oldCorrectorGradient U ν hν g P‖) hX).mpr hnorm
  have hthree (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  calc
    ‖oldCorrectorGradient U ν hν g P‖ ^ 4 =
        (‖oldCorrectorGradient U ν hν g P‖ ^ 2) ^ 2 := by ring
    _ ≤ (4 * ‖p‖ ^ 2 + 4 * v * ‖q‖ ^ 2 + 16 * v * H * ‖p‖ ^ 2) ^ 2 := hs
    _ ≤ 3 * ((4 * ‖p‖ ^ 2) ^ 2 + (4 * v * ‖q‖ ^ 2) ^ 2 +
        (16 * v * H * ‖p‖ ^ 2) ^ 2) := hthree _ _ _
    _ = _ := by ring

/-- Integrating the second power of `cellFaceMeanSq` gives exactly one
source fourth moment; no cardinality factor survives. -/
theorem integral_cellFaceMeanSq_sq_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsProbabilityMeasure μ]
    (A : FiniteRangeMap α β) (U : Rect) (g : β → Face U → ℝ) (C : ℝ)
    (hC : ∀ z : Face U, (∫ a, g (A.toFun a) z ^ 4 ∂μ) ≤ C) :
    (∫ a, cellFaceMeanSq U (g (A.toFun a)) ^ 2 ∂μ) ≤ C := by
  let H : α → ℝ := fun a => cellFaceMeanSq U (g (A.toFun a)) ^ 2
  let B : α → ℝ := fun a => (area U)⁻¹ * ∑ z : Face U, g (A.toFun a) z ^ 4
  have hHi : Integrable H μ := A.integrable_comp (fun b => cellFaceMeanSq U (g b) ^ 2)
  have hBi : Integrable B μ := A.integrable_comp (fun b =>
    (area U)⁻¹ * ∑ z : Face U, g b z ^ 4)
  have hCard : (Fintype.card (Face U) : ℝ) = area U := by
    simp [Face, area, Fintype.card_prod]
  calc
    (∫ a, cellFaceMeanSq U (g (A.toFun a)) ^ 2 ∂μ) ≤ ∫ a, B a ∂μ := by
      apply integral_mono hHi hBi
      intro a
      exact cellFaceMeanSq_pow_le_mean_even U (g (A.toFun a)) 1
    _ = (area U)⁻¹ * ∑ z : Face U, ∫ a, g (A.toFun a) z ^ 4 ∂μ := by
      dsimp only [B]
      rw [integral_const_mul, integral_finsetSum Finset.univ]
      intro z _hz
      exact A.integrable_comp (fun b => g b z ^ 4)
    _ ≤ (area U)⁻¹ * ∑ _z : Face U, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun z _ => hC z))
        (inv_nonneg.mpr (area_pos U).le)
    _ = C := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
      field_simp [area_ne_zero U]

/-- Old-corrector fourth moment controlled by the source fourth moment. -/
theorem integral_oldCorrectorGradient_norm_pow_four_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsProbabilityMeasure μ]
    (A : FiniteRangeMap α β) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : β → Face U → ℝ) (P : Datum2) (C : ℝ)
    (hC : ∀ z : Face U, (∫ a, g (A.toFun a) z ^ 4 ∂μ) ≤ C) :
    (∫ a, ‖oldCorrectorGradient U ν hν (g (A.toFun a)) P‖ ^ 4 ∂μ) ≤
      48 * ‖datumConstant U (WithLp.fst P)‖ ^ 4 +
        48 * ((ν⁻¹) ^ 2) ^ 2 * ‖datumConstant U (WithLp.snd P)‖ ^ 4 +
        768 * ((ν⁻¹) ^ 2) ^ 2 * ‖datumConstant U (WithLp.fst P)‖ ^ 4 * C := by
  let c0 := 48 * ‖datumConstant U (WithLp.fst P)‖ ^ 4 +
    48 * ((ν⁻¹) ^ 2) ^ 2 * ‖datumConstant U (WithLp.snd P)‖ ^ 4
  let c1 := 768 * ((ν⁻¹) ^ 2) ^ 2 * ‖datumConstant U (WithLp.fst P)‖ ^ 4
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hsource : (∫ a, cellFaceMeanSq U (g (A.toFun a)) ^ 2 ∂μ) ≤ C :=
    integral_cellFaceMeanSq_sq_le μ A U g C hC
  have hEi : Integrable (fun a => ‖oldCorrectorGradient U ν hν
    (g (A.toFun a)) P‖ ^ 4) μ := A.integrable_comp (fun b =>
      ‖oldCorrectorGradient U ν hν (g b) P‖ ^ 4)
  have hBi : Integrable (fun a => c0 + c1 * cellFaceMeanSq U
    (g (A.toFun a)) ^ 2) μ :=
    (integrable_const c0).add
      ((A.integrable_comp (fun b => cellFaceMeanSq U (g b) ^ 2)).const_mul c1)
  calc
    (∫ a, ‖oldCorrectorGradient U ν hν (g (A.toFun a)) P‖ ^ 4 ∂μ) ≤
        ∫ a, c0 + c1 * cellFaceMeanSq U (g (A.toFun a)) ^ 2 ∂μ := by
      apply integral_mono hEi hBi
      intro a
      have h := oldCorrectorGradient_norm_pow_four_le_meanSq U ν hν
        (g (A.toFun a)) P
      dsimp only [c0, c1]
      nlinarith
    _ = c0 + c1 * (∫ a, cellFaceMeanSq U (g (A.toFun a)) ^ 2 ∂μ) := by
      rw [integral_add (integrable_const c0)
        ((A.integrable_comp (fun b => cellFaceMeanSq U (g b) ^ 2)).const_mul c1),
        integral_const, integral_const_mul]
      simp
    _ ≤ c0 + c1 * C := add_le_add (le_refl c0) (mul_le_mul_of_nonneg_left hsource hc1)
    _ = _ := by rfl

open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.InfiniteVolume.NativeO3QmomFourth
open SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

local instance insertionOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Genuine coherent native fourth-moment input for the arbitrary-`ν` old
corrector.  Only the established source theorem at exponent four is used. -/
theorem exists_coherentNativeOldCorrectorGradient_fourth_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (ν : ℝ) (hν : 0 < ν),
      (∫ a, ‖oldCorrectorGradient U ν hν (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        U a 0) P‖ ^ 4 ∂(law D).prod (offsetLaw U)) ≤
      48 * ‖datumConstant U (WithLp.fst P)‖ ^ 4 +
        48 * ((ν⁻¹) ^ 2) ^ 2 * ‖datumConstant U (WithLp.snd P)‖ ^ 4 +
        768 * ((ν⁻¹) ^ 2) ^ 2 * ‖datumConstant U (WithLp.fst P)‖ ^ 4 *
          C * (N + 1 : ℝ) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_coherentNativeCellFace_even_bound
    D E hradius hcross S 2 (by omega)
  refine ⟨C, hC, ?_⟩
  intro N U P ν hν
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  have hsource : ∀ z : Face U, (∫ a, (A.toFun a) z ^ 4
      ∂(law D).prod (offsetLaw U)) ≤ C * (N + 1 : ℝ) ^ 2 := by
    intro z
    have hz := hbound N U z
    simpa only [A, augmentedJointCellDataMapOfFiniteRange_apply,
      show 2 * 2 = 4 by norm_num] using hz
  have h := integral_oldCorrectorGradient_norm_pow_four_le
    ((law D).prod (offsetLaw U)) A U ν hν (fun g => g) P
    (C * (N + 1 : ℝ) ^ 2) hsource
  simpa only [G, hfinite, A, augmentedJointCellDataMapOfFiniteRange_apply,
    mul_assoc] using h


end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments
