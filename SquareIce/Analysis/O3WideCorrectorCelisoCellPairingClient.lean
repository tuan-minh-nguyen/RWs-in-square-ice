import SquareIce.Analysis.O3WideCorrectorCelisoCellPairing
import SquareIce.Analysis.O3WideCorrectorInsertionMomentsClient
import SquareIce.Components.RawCumulativeMeanCellDihedralClient

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Weighted native adjacent-tile client

The sample map consists of the two actual cumulative cell-data fields at
horizontally adjacent members of the contiguous grid.  The second matrix has
the literal phase increment of that grid translation.  Finite range supplies
all moment integrability; the weight is the native `tileMass`.  This is one
paired contribution, not a global pairing or unmatched-cell estimate.
-/

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory
open SquareIce Components InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

namespace SquareIce.Analysis.O3WideCorrectorCelisoCellPairing.Client

open SquareIce.Analysis.O3WideCorrectorCelisoCellPairing
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments.Client

noncomputable section

/-- Native data on tiles `(0,0)` and `(1,0)` of the actual two-by-two
contiguous grid.  Both maps use the same fixed global phase and offset. -/
noncomputable def nativeHorizontalTileDatumMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x₀ : Lattice) :
    FiniteRangeMap Environment ((Face U → ℝ) × (Face U → ℝ)) :=
  (nativeCumulativeCellDataMap D hfinite Ncut σ U θ
    (cumulativeCellContiguousGrid U (N := 2) x₀ ((0 : Fin 2), (0 : Fin 2)))).pair
  (nativeCumulativeCellDataMap D hfinite Ncut σ U θ
    (cumulativeCellContiguousGrid U (N := 2) x₀ ((1 : Fin 2), (0 : Fin 2))))

/-- On odd square cells a horizontal grid step changes the checkerboard phase
by exactly one. -/
lemma smallSquare_horizontal_phaseIncrement (r : ℕ) (hrOdd : Odd r) (σ : Phase) :
    phaseIncrement ((r : ℤ), (0 : ℤ)) + σ = σ + 1 := by
  dsimp only [phaseIncrement]
  push_cast
  rw [Odd.natCast_zmod_two hrOdd]
  ring

/-- Expected weighted discrepancy of the two actual horizontal tiles.  The
second matrix uses its literal grid phase.  All oscillation and boundedness
moments remain displayed; no decay rate is asserted. -/
theorem integral_twoHorizontalTiles_pair_discrepancy_norm_celiso
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {r : ℕ} (hr : 0 < r) (hrOdd : Odd r)
    (θ : GridOffset (smallSquare r hr)) (x₀ : Lattice)
    (P₀ P₁ : ((Face (smallSquare r hr) → ℝ) ×
      (Face (smallSquare r hr) → ℝ)) → Datum2)
    (ν : ℝ) (hν : 0 < ν) :
    let A := nativeHorizontalTileDatumMap D hfinite Ncut σ (smallSquare r hr) θ x₀
    let M₀ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hr ν hν
    let M₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut
      (phaseIncrement ((r : ℤ), (0 : ℤ)) + σ) hr ν hν
    let M := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
      hr ν hν
    let w := tileMass 2 r (by norm_num) hr
    |∫ ω, w * (meanCellQuadratic M₀ (P₀ (A.toFun ω)) +
        meanCellQuadratic M₁ (P₁ (A.toFun ω)) -
        (meanCellQuadratic M (P₀ (A.toFun ω)) +
          meanCellQuadratic M (P₁ (A.toFun ω)))) ∂D.π| ≤
      w * ((1 / 2 : ℝ) * adjacentMeanCellDiagonalError M₀ M₁ *
        Real.sqrt (∫ ω, ‖P₀ (A.toFun ω) - P₁ (A.toFun ω)‖ ^ 2 ∂D.π) *
        Real.sqrt (∫ ω, (‖P₀ (A.toFun ω)‖ + ‖P₁ (A.toFun ω)‖) ^ 2 ∂D.π)) := by
  dsimp only
  rw [smallSquare_horizontal_phaseIncrement r hrOdd σ]
  rw [integral_const_mul, abs_mul,
    abs_of_nonneg (tileMass_nonneg 2 r (by norm_num) hr)]
  have h := integral_native_cumulativeNormalized_pair_discrepancy_norm_celiso
    D hfinite hreflect htrans hrev Ncut σ hr ν hν
    (nativeHorizontalTileDatumMap D hfinite Ncut σ (smallSquare r hr) θ x₀) P₀ P₁
  dsimp only at h
  exact mul_le_mul_of_nonneg_left h (tileMass_nonneg 2 r (by norm_num) hr)

/-- Unconditional consumer on the genuine finite-orbit dihedral-and-reversal
square-ice law.  All three spatial symmetries and the all-odd finite-component
field are discharged by their accepted native proofs. -/
theorem symmetricModel_twoHorizontalTiles_pair_discrepancy_norm_celiso
    (Ncut : ℕ) (σ : Phase) {r : ℕ} (hr : 0 < r) (hrOdd : Odd r)
    (θ : GridOffset (smallSquare r hr)) (x₀ : Lattice)
    (P₀ P₁ : ((Face (smallSquare r hr) → ℝ) ×
      (Face (smallSquare r hr) → ℝ)) → Datum2)
    (ν : ℝ) (hν : 0 < ν) :
    let A := nativeHorizontalTileDatumMap symmetricModel symmetricOddFiniteField
      Ncut σ (smallSquare r hr) θ x₀
    let M₀ := cumulativeNormalizedMeanCellMatrix symmetricModel
      symmetricOddFiniteField Ncut σ hr ν hν
    let M₁ := cumulativeNormalizedMeanCellMatrix symmetricModel
      symmetricOddFiniteField Ncut
      (phaseIncrement ((r : ℤ), (0 : ℤ)) + σ) hr ν hν
    let M := fairPhaseMeanCellMatrix symmetricModel
      (cumulativeAugmentedFaceField symmetricModel symmetricOddFiniteField Ncut)
      hr ν hν
    let w := tileMass 2 r (by norm_num) hr
    |∫ ω, w * (meanCellQuadratic M₀ (P₀ (A.toFun ω)) +
        meanCellQuadratic M₁ (P₁ (A.toFun ω)) -
        (meanCellQuadratic M (P₀ (A.toFun ω)) +
          meanCellQuadratic M (P₁ (A.toFun ω)))) ∂symmetricModel.π| ≤
      w * ((1 / 2 : ℝ) * adjacentMeanCellDiagonalError M₀ M₁ *
        Real.sqrt (∫ ω, ‖P₀ (A.toFun ω) - P₁ (A.toFun ω)‖ ^ 2 ∂symmetricModel.π) *
        Real.sqrt (∫ ω, (‖P₀ (A.toFun ω)‖ + ‖P₁ (A.toFun ω)‖) ^ 2
          ∂symmetricModel.π)) := by
  exact integral_twoHorizontalTiles_pair_discrepancy_norm_celiso
    symmetricModel symmetricOddFiniteField measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel measurePreserving_reverse_symmetricModel
    Ncut σ hr hrOdd θ x₀ P₀ P₁ ν hν

end
end SquareIce.Analysis.O3WideCorrectorCelisoCellPairing.Client
