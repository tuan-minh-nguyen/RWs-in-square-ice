/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AENormalizedMeanCellScalarity
import SquareIce.Components.AEChangingCellResidualDihedralClient

/-!
# Nonzero augmented client of the fixed-band normalized mean cell

All conclusions below use the same explicitly dihedral-and-reversal-augmented
law `symmetricModel` and its actual all-odd dyadic band `symmetricBand 0`.
The two-by-two local energy is positive, the normalized response matrix is
nonzero with both mixed blocks zero, and the fixed-source-phase fair transport
holds for arbitrary data.  No fixed-band `pp/qq` scalarity, full four-block
`celiso`, physical response, or coherent infinite-volume law is inferred.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open TorusLimit

noncomputable section

/-- Fixed-band normalized four-block evidence on the actual all-odd dyadic
level-zero band, at every square size and positive cell weight. -/
theorem symmetricBand_fixed_normalizedMeanCell_evidence
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    0 < normalizedMeanCellMatrix symmetricModel.π (symmetricBand 0) σ hN ν hν
        (Sum.inr 0) (Sum.inr 0) ∧
    1 ≤ normalizedMeanCellMatrix symmetricModel.π (symmetricBand 0) σ hN ν hν
        (Sum.inl 0) (Sum.inl 0) *
      normalizedMeanCellMatrix symmetricModel.π (symmetricBand 0) σ hN ν hν
        (Sum.inr 0) (Sum.inr 0) ∧
    normalizedMeanCellMatrix symmetricModel.π (symmetricBand 0) σ hN ν hν
        (Sum.inl i) (Sum.inr j) = 0 ∧
    normalizedMeanCellMatrix symmetricModel.π (symmetricBand 0) σ hN ν hν
        (Sum.inr i) (Sum.inl j) = 0 ∧
    normalizedMeanCellMatrix symmetricModel.π (symmetricBand 0) σ hN ν hν ≠ 0 := by
  exact ⟨normalizedMeanCellMatrix_qq00_pos symmetricModel.π (symmetricBand 0) σ hN ν hν,
    one_le_normalizedMeanCellMatrix_pp00_mul_qq00 symmetricModel.π
      (symmetricBand 0) σ hN ν hν,
    normalizedMeanCellMatrix_potentialRow_fluxColumn_reverse_eq_zero
      (symmetricBand 0) measurePreserving_reverse_symmetricModel σ hN ν hν i j,
    normalizedMeanCellMatrix_fluxRow_potentialColumn_reverse_eq_zero
      (symmetricBand 0) measurePreserving_reverse_symmetricModel σ hN ν hν i j,
    normalizedMeanCellMatrix_ne_zero symmetricModel.π (symmetricBand 0) σ hN ν hν⟩

/-- The new off-diagonal phase compatibility gives arbitrary cross-datum fair
transport on the explicit augmented all-odd saturated band. -/
theorem symmetricBand_zero_fixedPhase_crossDatum
    (σ : Phase) (hν : 0 < (1 : ℝ)) (P Q : Datum2) :
    let B := symmetricBand 0
    let C := transposedSaturatedData B (symmetricBand_isSeedSaturated 0)
      measurePreserving_transpose_symmetricModel σ
    (∫ τ, centreResponse symmetricModel.π (phaseObservable C τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q)
        ∂phaseLaw) =
      ∫ τ, centreResponse symmetricModel.π (phaseObservable B τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P Q ∂phaseLaw := by
  dsimp only
  exact integral_phaseCentreResponse_transposedSaturatedData_fixedPhase_crossDatum
    (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_transpose_symmetricModel σ (by norm_num) 1 hν P Q

/-- One common nonzero two-by-two client.  The arbitrary `i,j` index two mixed
entries and the arbitrary `P,Q` are genuine cross data, not diagonal samples.
The retained local-energy positivity concerns the source band `B`; the matrix
and fair identity use that same `B`, its common finite-component witness, and
its translated representative `C`. -/
theorem symmetricBand_zero_nonzero_energy_matrix_and_crossDatum
    (σ : Phase) (hν : 0 < (1 : ℝ)) (a : Axis) (i j : Fin 2) (P Q : Datum2) :
    let B := symmetricBand 0
    let C := transposedSaturatedData B (symmetricBand_isSeedSaturated 0)
      measurePreserving_transpose_symmetricModel σ
    let U := squareRect 2 (by norm_num)
    let R := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    B.IsSeedSaturated ∧
    0 < localGradientMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν R +
      localResidualMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν R ∧
    0 < normalizedMeanCellMatrix symmetricModel.π B σ
        (show (0 : ℕ) < 2 by norm_num) 1 hν (Sum.inr 0) (Sum.inr 0) ∧
    1 ≤ normalizedMeanCellMatrix symmetricModel.π B σ
        (show (0 : ℕ) < 2 by norm_num) 1 hν (Sum.inl 0) (Sum.inl 0) *
      normalizedMeanCellMatrix symmetricModel.π B σ
        (show (0 : ℕ) < 2 by norm_num) 1 hν (Sum.inr 0) (Sum.inr 0) ∧
    normalizedMeanCellMatrix symmetricModel.π B σ
        (show (0 : ℕ) < 2 by norm_num) 1 hν (Sum.inl i) (Sum.inr j) = 0 ∧
    normalizedMeanCellMatrix symmetricModel.π B σ
        (show (0 : ℕ) < 2 by norm_num) 1 hν (Sum.inr i) (Sum.inl j) = 0 ∧
    ((∫ τ, centreResponse symmetricModel.π (phaseObservable C τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q)
        ∂phaseLaw) =
      ∫ τ, centreResponse symmetricModel.π (phaseObservable B τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P Q ∂phaseLaw) := by
  dsimp only
  have hclient := symmetricBand_zero_twoByTwo_localEnergy_and_transposedDefect σ hν a
  dsimp only at hclient
  have hmatrix := symmetricBand_fixed_normalizedMeanCell_evidence σ
    (show (0 : ℕ) < 2 by norm_num) 1 hν i j
  have hfair := symmetricBand_zero_fixedPhase_crossDatum σ hν P Q
  dsimp only at hfair
  exact ⟨symmetricBand_isSeedSaturated 0, hclient.1, hmatrix.1, hmatrix.2.1,
    hmatrix.2.2.1, hmatrix.2.2.2.1, hfair⟩

/-- On the actual augmented band, full native-axis `pp/qq` scalarity is
 equivalent to the displayed same-marked datum covariance.  This theorem does
 not assert either side; it identifies exactly what fairness between different
 marked representatives leaves open. -/
theorem symmetricBand_diagonalScalar_iff_sameMarked_axisCovariance
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    (normalizedMeanCellPPBlock symmetricModel.π (symmetricBand 0) σ hN ν hν =
        normalizedMeanCellPPBlock symmetricModel.π (symmetricBand 0) σ hN ν hν 0 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      normalizedMeanCellQQBlock symmetricModel.π (symmetricBand 0) σ hN ν hν =
        normalizedMeanCellQQBlock symmetricModel.π (symmetricBand 0) σ hN ν hν 0 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ↔
    (potentialDatumImage symmetricModel.π (symmetricBand 0) σ hN ν hν
        GridReflection.reflectDatumAxis =
        normalizedMeanCellPPBlock symmetricModel.π (symmetricBand 0) σ hN ν hν ∧
      potentialDatumImage symmetricModel.π (symmetricBand 0) σ hN ν hν
        transposeDatumAxis =
        normalizedMeanCellPPBlock symmetricModel.π (symmetricBand 0) σ hN ν hν ∧
      fluxDatumImage symmetricModel.π (symmetricBand 0) σ hN ν hν
        GridReflection.reflectDatumAxis =
        normalizedMeanCellQQBlock symmetricModel.π (symmetricBand 0) σ hN ν hν ∧
      fluxDatumImage symmetricModel.π (symmetricBand 0) σ hN ν hν
        transposeDatumAxis =
        normalizedMeanCellQQBlock symmetricModel.π (symmetricBand 0) σ hN ν hν) := by
  exact normalizedMeanCell_diagonalScalar_iff_sameMarked_axisCovariance
    symmetricModel.π (symmetricBand 0) σ hN ν hν

end
end SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand.Client
