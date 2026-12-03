/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorGluingClient
import SquareIce.Analysis.O3WideCorrectorInsertionMoments
import SquareIce.Components.CumulativeChangingCellGaugeStatistics

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

/-!
# Literal native client of the weighted insertion fourth-moment budget

The old source is the level-`M` cumulative field and the added source is the
complete `(M,K]` cutoff interval.  Every tile restriction is the one appearing
in `O3WideCorrectorGluing`.  Macro fields can be nonconstant; finite range is
used only to establish all integrability facts.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments.Client

open SquareIce Components InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.ComponentNormalized
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeChangingCellGaugeStatistics
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

local instance clientEdgeFieldMeasurableSpace (U : Rect) :
    MeasurableSpace (EdgeField U) := borel _
local instance clientEdgeFieldBorelSpace (U : Rect) : BorelSpace (EdgeField U) := ⟨rfl⟩

/-- The literal fixed-phase cumulative cell data as a finite-range map. -/
noncomputable def nativeCumulativeCellDataMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Environment (Face U → ℝ) where
  toFun ω := cellFaceData U θ x
    (fun y => cumulativeNormalizedPhaseObservable D hfinite N σ y ω)
  measurable_toFun := by
    apply measurable_pi_lambda
    intro f
    exact measurable_cumulativeNormalizedPhaseObservable D hfinite N σ _
  finite_range := by
    let t : Face U → Set ℝ := fun f => Set.range (fun ω =>
      cumulativeNormalizedPhaseObservable D hfinite N σ
        (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))) ω)
    apply (Set.Finite.pi (t := t) (fun f =>
      finite_range_cumulativeNormalizedPhaseObservable D hfinite N σ _)).subset
    rintro _ ⟨ω, rfl⟩
    intro f _hf
    exact ⟨ω, rfl⟩

/-- The full signed cutoff interval on the same fixed-phase cell, including
all nonconstant face values. -/
noncomputable def nativeIntervalCellDataMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Environment (Face U → ℝ) where
  toFun ω := cumulativeIntervalFaceData D hfinite M K σ U θ x ω
  measurable_toFun := by
    apply measurable_pi_lambda
    intro f
    exact measurable_cumulativeIntervalPhaseValue D hfinite M K σ _
  finite_range := by
    have hf (f : Face U) : (Set.range (fun ω =>
        cumulativeIntervalFaceData D hfinite M K σ U θ x ω f)).Finite := by
      change (Set.range (fun ω => cumulativeIntervalPhaseValue D hfinite M K σ
        (cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))) ω)).Finite
      unfold cumulativeIntervalPhaseValue
      apply finite_range_finset_sum
      intro n _hn
      exact finite_range_normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ _
    let t : Face U → Set ℝ := fun f => Set.range (fun ω =>
      cumulativeIntervalFaceData D hfinite M K σ U θ x ω f)
    apply (Set.Finite.pi (t := t) (fun f => hf f)).subset
    rintro _ ⟨ω, rfl⟩
    intro f _hf
    exact ⟨ω, rfl⟩

/-- Literal expected weighted `celpatch` client on the native old field and
full cutoff interval.  The right side is the same explicit fourth-moment
budget as in the general theorem, with every macro/projection/`ν` factor. -/
theorem nativeCumulative_integral_sum_tile_insertionDefectEnergy_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (σ : Phase)
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (macroF macroJ : FiniteRangeMap Environment (EdgeField (largeSquare N r hN hr)))
    (P : (Fin N × Fin N) →
      ((Face (largeSquare N r hN hr) → ℝ) ×
        (Face (largeSquare N r hN hr) → ℝ)) ×
        (EdgeField (largeSquare N r hN hr) × EdgeField (largeSquare N r hN hr)) → Datum2)
    (c : (Fin N × Fin N) →
      ((Face (largeSquare N r hN hr) → ℝ) ×
        (Face (largeSquare N r hN hr) → ℝ)) ×
        (EdgeField (largeSquare N r hN hr) × EdgeField (largeSquare N r hN hr)) → ℝ)
    (ν : ℝ) (hν : 0 < ν) :
    let oldMap := nativeCumulativeCellDataMap D hfinite M σ
      (largeSquare N r hN hr) θ x
    let intMap := nativeIntervalCellDataMap D hfinite M K σ
      (largeSquare N r hN hr) θ x
    let A := fun _q : Fin N × Fin N => (oldMap.pair intMap).pair (macroF.pair macroJ)
    (∫ ω, ∑ q : Fin N × Fin N, tileMass N r hN hr *
      insertionDefectEnergy (smallSquare r hr) ν hν
        (restrictTileFace N r hN hr q (oldMap.toFun ω))
        (restrictTileFace N r hN hr q (intMap.toFun ω))
        (P q ((A q).toFun ω))
        (restrictTileEdge N r hN hr q (macroF.toFun ω))
        (restrictTileEdge N r hN hr q (macroJ.toFun ω)) ∂D.π) ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        insertionDefectFourthBudget D.π (A q) (smallSquare r hr) ν hν
          (fun b => restrictTileFace N r hN hr q b.1.1)
          (fun b => restrictTileFace N r hN hr q b.1.2)
          (P q) (c q)
          (fun b => restrictTileEdge N r hN hr q b.2.1)
          (fun b => restrictTileEdge N r hN hr q b.2.2) := by
  dsimp only
  exact integral_sum_tile_insertionDefectEnergy_le_fourthBudget D.π N r hN hr
    (fun _q : Fin N × Fin N =>
      ((nativeCumulativeCellDataMap D hfinite M σ (largeSquare N r hN hr) θ x).pair
        (nativeIntervalCellDataMap D hfinite M K σ (largeSquare N r hN hr) θ x)).pair
        (macroF.pair macroJ))
    (fun q b => restrictTileFace N r hN hr q b.1.1)
    (fun q b => restrictTileFace N r hN hr q b.1.2)
    P c
    (fun q b => restrictTileEdge N r hN hr q b.2.1)
    (fun q b => restrictTileEdge N r hN hr q b.2.2)
    ν hν

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments.Client
