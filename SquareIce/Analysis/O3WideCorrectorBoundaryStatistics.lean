/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorBoundarySupport
import SquareIce.Analysis.O3WideMacroBoundaryComparisonClient
import SquareIce.InfiniteVolume.NativeO3MaximumMoments

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

/-!
# Finite-range expectation statistics for the wide-corrector boundary

Finite-range source and macro fields make the complete global energy and
boundary defect integrable. Thus the exact macro/tile expectation identity
has no separate integrability premises. The deterministic `128/r` estimate
is then integrated and Cauchy--Schwarz converts it to the product of the
source and macro fourth moments. No factorization of the joint law is used.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundarySupport

noncomputable section

local instance boundaryEdgeFieldMeasurableSpace (U : Rect) :
    MeasurableSpace (EdgeField U) := borel _
local instance boundaryEdgeFieldBorelSpace (U : Rect) :
    BorelSpace (EdgeField U) := ⟨rfl⟩

local instance nonemptyCellEdge (U : Rect) : Nonempty (Edge U) :=
  ⟨Sum.inl (⟨0, U.hm⟩, ⟨0, Nat.zero_lt_succ U.n⟩)⟩

/-- Square of the maximum absolute value on the actual weighted edge set. -/
def cellEdgeMaxSq (U : Rect) (F : EdgeField U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun e : Edge U => F e ^ 2)

lemma cellEdgeMaxSq_nonneg (U : Rect) (F : EdgeField U) :
    0 ≤ cellEdgeMaxSq U F := by
  obtain ⟨e, _he, hmax⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun e : Edge U => F e ^ 2)
  change 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun e : Edge U => F e ^ 2)
  rw [hmax]
  exact sq_nonneg _

lemma sq_le_cellEdgeMaxSq (U : Rect) (F : EdgeField U) (e : Edge U) :
    F e ^ 2 ≤ cellEdgeMaxSq U F := by
  unfold cellEdgeMaxSq
  exact Finset.le_sup' (fun w : Edge U => F w ^ 2) (Finset.mem_univ e)

lemma abs_le_sqrt_cellFaceMaxSq (U : Rect) (g : Face U → ℝ) (z : Face U) :
    |g z| ≤ Real.sqrt (InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U g) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt
    (InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg U g)]
  unfold InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
  exact Finset.le_sup' (fun w : Face U => g w ^ 2) (Finset.mem_univ z)

lemma abs_le_sqrt_cellEdgeMaxSq (U : Rect) (F : EdgeField U) (e : Edge U) :
    |F e| ≤ Real.sqrt (cellEdgeMaxSq U F) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (cellEdgeMaxSq_nonneg U F)]
  exact sq_le_cellEdgeMaxSq U F e

lemma integrable_tileStreamBoundaryDefect_finiteRange
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F : FiniteRangeMap α (EdgeField (largeSquare N r hN hr))) :
    Integrable (fun a => tileStreamBoundaryDefect N r hN hr
      (G.toFun a) (F.toFun a)) μ := by
  simpa only [FiniteRangeMap.pair_toFun] using
    (G.pair F).integrable_comp (μ := μ) (fun z =>
      tileStreamBoundaryDefect N r hN hr z.1 z.2)

lemma integrable_global_streamEnergy_finiteRange
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F J : FiniteRangeMap α (EdgeField (largeSquare N r hN hr))) (s : ℝ) :
    Integrable (fun a => streamEnergy s
      (streamOperator (largeSquare N r hN hr) (G.toFun a))
      (FiniteCell.pair (F.toFun a) (J.toFun a))) μ := by
  simpa only [FiniteRangeMap.pair_toFun] using
    (G.pair (F.pair J)).integrable_comp (μ := μ) (fun z =>
      streamEnergy s (streamOperator (largeSquare N r hN hr) z.1)
        (FiniteCell.pair z.2.1 z.2.2))

/-- Exact expectation transport with finite-range integrability discharged. -/
theorem integral_tile_streamEnergy_eq_global_add_boundary_finiteRange
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F J : FiniteRangeMap α (EdgeField (largeSquare N r hN hr))) (s : ℝ) :
    (∫ a, ∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q (G.toFun a)))
      (FiniteCell.pair (restrictTileEdge N r hN hr q (F.toFun a))
        (restrictTileEdge N r hN hr q (J.toFun a))) ∂μ) =
    (∫ a, streamEnergy s (streamOperator (largeSquare N r hN hr) (G.toFun a))
      (FiniteCell.pair (F.toFun a) (J.toFun a)) ∂μ) +
    s⁻¹ * (∫ a, tileStreamBoundaryDefect N r hN hr
      (G.toFun a) (F.toFun a) ∂μ) := by
  have hglobal := integrable_global_streamEnergy_finiteRange μ N r hN hr G F J s
  have hdef := integrable_tileStreamBoundaryDefect_finiteRange μ N r hN hr G F
  calc
    _ = ∫ a, (streamEnergy s (streamOperator (largeSquare N r hN hr) (G.toFun a))
          (FiniteCell.pair (F.toFun a) (J.toFun a)) +
        s⁻¹ * tileStreamBoundaryDefect N r hN hr (G.toFun a) (F.toFun a)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with a
      exact sum_tile_streamEnergy_eq_global_add_boundary N r hN hr
        (G.toFun a) (F.toFun a) (J.toFun a) s
    _ = _ := by
      rw [integral_add hglobal (hdef.const_mul s⁻¹), integral_const_mul]

/-- Cauchy--Schwarz for two squared caps on one finite-range map. -/
theorem integral_cap_sq_mul_le_sqrt_fourth
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (A : FiniteRangeMap α β) (H X : β → ℝ) :
    (∫ a, H (A.toFun a) ^ 2 * X (A.toFun a) ^ 2 ∂μ) ≤
      Real.sqrt (∫ a, H (A.toFun a) ^ 4 ∂μ) *
        Real.sqrt (∫ a, X (A.toFun a) ^ 4 ∂μ) := by
  let e : α → ℝ := fun a => H (A.toFun a) ^ 2 * X (A.toFun a) ^ 2
  let Y : α → ℝ := fun a => H (A.toFun a) ^ 4
  let Z : α → ℝ := fun a => X (A.toFun a) ^ 4
  have hYi : Integrable Y μ := A.integrable_comp (fun b => H b ^ 4)
  have hZi : Integrable Z μ := A.integrable_comp (fun b => X b ^ 4)
  have hY0 : 0 ≤ᵐ[μ] Y := ae_of_all _ (fun a => by positivity)
  have hZ0 : 0 ≤ᵐ[μ] Z := ae_of_all _ (fun a => by positivity)
  have he : ∀ᵐ a ∂μ, |e a| ≤ Real.sqrt (Y a) * Real.sqrt (Z a) := by
    filter_upwards [] with a
    have hYs : Real.sqrt (Y a) = H (A.toFun a) ^ 2 := by
      dsimp only [Y]
      rw [show H (A.toFun a) ^ 4 = (H (A.toFun a) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    have hZs : Real.sqrt (Z a) = X (A.toFun a) ^ 2 := by
      dsimp only [Z]
      rw [show X (A.toFun a) ^ 4 = (X (A.toFun a) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rw [hYs, hZs, abs_of_nonneg (by positivity : 0 ≤ e a)]
  have hcs := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    hYi hZi hY0 hZ0 he
  have he0 : 0 ≤ ∫ a, e a ∂μ := integral_nonneg (fun a => by positivity)
  rw [abs_of_nonneg he0] at hcs
  exact hcs

/-- Expected complete boundary defect from the actual cap moments. -/
theorem integral_tileStreamBoundaryDefect_le_cap_moments
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F : FiniteRangeMap α (EdgeField (largeSquare N r hN hr)))
    (H : (Face (largeSquare N r hN hr) → ℝ) → ℝ)
    (X : EdgeField (largeSquare N r hN hr) → ℝ)
    (hH : ∀ g, 0 ≤ H g) (hX : ∀ f, 0 ≤ X f)
    (hg : ∀ g z, |g z| ≤ H g) (hF : ∀ f e, |f e| ≤ X f) :
    (∫ a, tileStreamBoundaryDefect N r hN hr (G.toFun a) (F.toFun a) ∂μ) ≤
      128 * (r : ℝ)⁻¹ *
        (∫ a, H (G.toFun a) ^ 2 * X (F.toFun a) ^ 2 ∂μ) := by
  have hdef := integrable_tileStreamBoundaryDefect_finiteRange μ N r hN hr G F
  have hright : Integrable (fun a => 128 * (r : ℝ)⁻¹ *
      (H (G.toFun a) ^ 2 * X (F.toFun a) ^ 2)) μ := by
    exact ((G.pair F).integrable_comp (μ := μ) (fun z =>
      H z.1 ^ 2 * X z.2 ^ 2)).const_mul (128 * (r : ℝ)⁻¹)
  rw [← integral_const_mul]
  apply integral_mono hdef hright
  intro a
  have h := tileStreamBoundaryDefect_le_of_caps N r hN hr
    (G.toFun a) (F.toFun a) (hH _) (hX _) (hg _) (hF _)
  nlinarith

/-- Fourth-moment form of the expected complete boundary estimate. -/
theorem integral_tileStreamBoundaryDefect_le_fourth
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F : FiniteRangeMap α (EdgeField (largeSquare N r hN hr)))
    (H : (Face (largeSquare N r hN hr) → ℝ) → ℝ)
    (X : EdgeField (largeSquare N r hN hr) → ℝ)
    (hH : ∀ g, 0 ≤ H g) (hX : ∀ f, 0 ≤ X f)
    (hg : ∀ g z, |g z| ≤ H g) (hF : ∀ f e, |f e| ≤ X f) :
    (∫ a, tileStreamBoundaryDefect N r hN hr (G.toFun a) (F.toFun a) ∂μ) ≤
      128 * (r : ℝ)⁻¹ *
        (Real.sqrt (∫ a, H (G.toFun a) ^ 4 ∂μ) *
          Real.sqrt (∫ a, X (F.toFun a) ^ 4 ∂μ)) := by
  have hcap := integral_tileStreamBoundaryDefect_le_cap_moments
    μ N r hN hr G F H X hH hX hg hF
  have hcs := integral_cap_sq_mul_le_sqrt_fourth μ (G.pair F)
    (fun z => H z.1) (fun z => X z.2)
  simp only [FiniteRangeMap.pair_toFun] at hcs
  have hr0 : 0 ≤ 128 * (r : ℝ)⁻¹ := by positivity
  exact hcap.trans (mul_le_mul_of_nonneg_left hcs hr0)

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics
