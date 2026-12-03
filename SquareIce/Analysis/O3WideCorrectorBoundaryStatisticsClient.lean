/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorBoundaryStatistics
import SquareIce.Analysis.O3WideCorrectorInsertionMomentsClient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

/-!
# Native client of the wide-corrector boundary statistics

The source is the complete signed `(M,K]` cutoff interval on the actual
fixed-phase cell. The macro primal and dual fields are arbitrary finite-range
fields, including nonconstant ones. Integrability of the global energy and
full boundary defect is proved internally. The final numerical step retains
exactly the source/macro fourth-moment bounds needed by the `128/r` estimate;
it does not assume a generic small-boundary premise.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics.Client

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundarySupport
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments.Client
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

local instance clientEdgeFieldMeasurableSpace (U : Rect) :
    MeasurableSpace (EdgeField U) := borel _
local instance clientEdgeFieldBorelSpace (U : Rect) :
    BorelSpace (EdgeField U) := ⟨rfl⟩

/-- Exact expected macro/tile identity on the full native cutoff interval. -/
theorem nativeCumulativeInterval_macro_boundary_expectation_exact
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (σ : Phase) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (macroF macroJ : FiniteRangeMap Environment (EdgeField (largeSquare N r hN hr)))
    (s : ℝ) :
    let intMap := nativeIntervalCellDataMap D hfinite M K σ
      (largeSquare N r hN hr) θ x
    (∫ ω, ∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q (intMap.toFun ω)))
      (FiniteCell.pair (restrictTileEdge N r hN hr q (macroF.toFun ω))
        (restrictTileEdge N r hN hr q (macroJ.toFun ω))) ∂D.π) =
    (∫ ω, streamEnergy s (streamOperator (largeSquare N r hN hr) (intMap.toFun ω))
      (FiniteCell.pair (macroF.toFun ω) (macroJ.toFun ω)) ∂D.π) +
    s⁻¹ * (∫ ω, tileStreamBoundaryDefect N r hN hr
      (intMap.toFun ω) (macroF.toFun ω) ∂D.π) := by
  dsimp only
  exact integral_tile_streamEnergy_eq_global_add_boundary_finiteRange D.π N r hN hr
    (nativeIntervalCellDataMap D hfinite M K σ (largeSquare N r hN hr) θ x)
    macroF macroJ s

lemma sqrt_cellFaceMaxSq_pow_four (U : Rect) (g : Face U → ℝ) :
    Real.sqrt (cellFaceMaxSq U g) ^ 4 = cellFaceMaxSq U g ^ 2 := by
  rw [show Real.sqrt (cellFaceMaxSq U g) ^ 4 =
    (Real.sqrt (cellFaceMaxSq U g) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (cellFaceMaxSq_nonneg U g)]

lemma sqrt_cellEdgeMaxSq_pow_four (U : Rect) (F : EdgeField U) :
    Real.sqrt (cellEdgeMaxSq U F) ^ 4 = cellEdgeMaxSq U F ^ 2 := by
  rw [show Real.sqrt (cellEdgeMaxSq U F) ^ 4 =
    (Real.sqrt (cellEdgeMaxSq U F) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (cellEdgeMaxSq_nonneg U F)]

/-- Expected full boundary defect on the native interval, controlled by its
maximum-square second moment and the macro maximum-square second moment. -/
theorem nativeCumulativeInterval_boundary_expectation_le_fourth
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (σ : Phase) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (macroF : FiniteRangeMap Environment (EdgeField (largeSquare N r hN hr)))
    {S₄ A₄ : ℝ}
    (hsource : (∫ ω, cellFaceMaxSq (largeSquare N r hN hr)
      ((nativeIntervalCellDataMap D hfinite M K σ
        (largeSquare N r hN hr) θ x).toFun ω) ^ 2 ∂D.π) ≤ S₄)
    (hmacro : (∫ ω, cellEdgeMaxSq (largeSquare N r hN hr)
      (macroF.toFun ω) ^ 2 ∂D.π) ≤ A₄) :
    (∫ ω, tileStreamBoundaryDefect N r hN hr
      ((nativeIntervalCellDataMap D hfinite M K σ
        (largeSquare N r hN hr) θ x).toFun ω) (macroF.toFun ω) ∂D.π) ≤
      128 * (r : ℝ)⁻¹ * (Real.sqrt S₄ * Real.sqrt A₄) := by
  let intMap := nativeIntervalCellDataMap D hfinite M K σ
    (largeSquare N r hN hr) θ x
  let H : (Face (largeSquare N r hN hr) → ℝ) → ℝ := fun g =>
    Real.sqrt (cellFaceMaxSq (largeSquare N r hN hr) g)
  let X : EdgeField (largeSquare N r hN hr) → ℝ := fun F =>
    Real.sqrt (cellEdgeMaxSq (largeSquare N r hN hr) F)
  have h := integral_tileStreamBoundaryDefect_le_fourth D.π N r hN hr intMap macroF
    H X (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun g z => abs_le_sqrt_cellFaceMaxSq _ g z)
    (fun F e => abs_le_sqrt_cellEdgeMaxSq _ F e)
  have hface : (∫ ω, H (intMap.toFun ω) ^ 4 ∂D.π) =
      ∫ ω, cellFaceMaxSq (largeSquare N r hN hr) (intMap.toFun ω) ^ 2 ∂D.π := by
    apply integral_congr_ae
    filter_upwards [] with ω
    exact sqrt_cellFaceMaxSq_pow_four _ _
  have hedge : (∫ ω, X (macroF.toFun ω) ^ 4 ∂D.π) =
      ∫ ω, cellEdgeMaxSq (largeSquare N r hN hr) (macroF.toFun ω) ^ 2 ∂D.π := by
    apply integral_congr_ae
    filter_upwards [] with ω
    exact sqrt_cellEdgeMaxSq_pow_four _ _
  rw [hface, hedge] at h
  have hs := Real.sqrt_le_sqrt hsource
  have hA := Real.sqrt_le_sqrt hmacro
  have hprod : Real.sqrt (∫ ω,
        cellFaceMaxSq (largeSquare N r hN hr) (intMap.toFun ω) ^ 2 ∂D.π) *
      Real.sqrt (∫ ω, cellEdgeMaxSq (largeSquare N r hN hr)
        (macroF.toFun ω) ^ 2 ∂D.π) ≤ Real.sqrt S₄ * Real.sqrt A₄ :=
    mul_le_mul hs hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left hprod (by positivity))

/-- Literal native macro/tile logarithmic comparison. The only statistical
inputs are the displayed source and macro maximum-square second moments and
their comparison with `L*s^4`; all integrability is proved. -/
theorem nativeCumulativeInterval_macro_boundary_log_client
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (σ : Phase) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (macroF macroJ : FiniteRangeMap Environment (EdgeField (largeSquare N r hN hr)))
    {c s L ν S₄ A₄ : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hs3 : 3 ≤ s) (hsc : 24 / c ≤ s)
    (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log (r : ℝ))
    (hsource : (∫ ω, cellFaceMaxSq (largeSquare N r hN hr)
      ((nativeIntervalCellDataMap D hfinite M K σ
        (largeSquare N r hN hr) θ x).toFun ω) ^ 2 ∂D.π) ≤ S₄)
    (hmacro : (∫ ω, cellEdgeMaxSq (largeSquare N r hN hr)
      (macroF.toFun ω) ^ 2 ∂D.π) ≤ A₄)
    (hscale : 128 * (Real.sqrt S₄ * Real.sqrt A₄) ≤ L * s ^ 4) :
    let intMap := nativeIntervalCellDataMap D hfinite M K σ
      (largeSquare N r hN hr) θ x
    (∫ ω, ∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q (intMap.toFun ω)))
      (FiniteCell.pair (restrictTileEdge N r hN hr q (macroF.toFun ω))
        (restrictTileEdge N r hN hr q (macroJ.toFun ω))) ∂D.π) ≤
    (∫ ω, streamEnergy s (streamOperator (largeSquare N r hN hr) (intMap.toFun ω))
      (FiniteCell.pair (macroF.toFun ω) (macroJ.toFun ω)) ∂D.π) +
      (2 * L) * (Real.log s / (ν * s)) := by
  dsimp only
  have hdef := nativeCumulativeInterval_boundary_expectation_le_fourth
    D hfinite M K σ N r hN hr θ x macroF hsource hmacro
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hB : (∫ ω, tileStreamBoundaryDefect N r hN hr
      ((nativeIntervalCellDataMap D hfinite M K σ
        (largeSquare N r hN hr) θ x).toFun ω) (macroF.toFun ω) ∂D.π) ≤
      L * s ^ 4 / (r : ℝ) := by
    apply hdef.trans
    have hmul := div_le_div_of_nonneg_right hscale hrR.le
    convert hmul using 1
    field_simp [hrR.ne']
  rw [nativeCumulativeInterval_macro_boundary_expectation_exact
    D hfinite M K σ N r hN hr θ x macroF macroJ s]
  exact add_le_add (le_refl _)
    (add_scaled_boundary_le_log hc hL hrR hν hνs hs3 hsc hwide hB)

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics.Client
