import SquareIce.Analysis.O3WideCorrectorNativeCellPairing

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Paired-cell clients

The explicit diagonal example has nonzero discrepancy and is an algebraic
witness, not an assertion about a realized stationary model. The native client
keeps the actual cumulative matrices and separate datum controls as inputs.
-/

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory
open SquareIce Components InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.CumulativeFairResidual.FairPhaseScaleArithmetic
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AESaturatedSameField
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

namespace SquareIce.Analysis.O3WideCorrectorNativeCellPairing.Client

noncomputable section

/-- The manuscript's two-scalar block is symmetric, so the paired polarization
identity applies without any additional matrix-symmetry premise. -/
lemma fixedBandCelisoDiagonal_isSymm (s d : ℝ) :
    (fixedBandCelisoDiagonal s d).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [fixedBandCelisoDiagonal, eq_comm]
  · simp [fixedBandCelisoDiagonal]
  · simp [fixedBandCelisoDiagonal]
  · fin_cases i <;> fin_cases j <;>
      simp [fixedBandCelisoDiagonal, eq_comm]

@[simp] lemma meanCellQuadratic_fixedBand_potential_basis (s d : ℝ) (i : Fin 2) :
    meanCellQuadratic (fixedBandCelisoDiagonal s d) (datum2Basis (Sum.inl i)) =
      s * (1 + d / 2) := by
  rw [meanCellQuadratic_fixedBandCelisoDiagonal]
  simp [PiLp.norm_single]

@[simp] lemma meanCellQuadratic_fixedBand_flux_basis (s d : ℝ) (i : Fin 2) :
    meanCellQuadratic (fixedBandCelisoDiagonal s d) (datum2Basis (Sum.inr i)) =
      s⁻¹ := by
  rw [meanCellQuadratic_fixedBandCelisoDiagonal]
  simp [PiLp.norm_single]

/-- A literal nondegenerate paired four-dimensional block. The two input
matrices are the manuscript diagonal matrices at scales one and two, and the
two data are unit potential and unit flux basis vectors. The discrepancy is
exactly `-3/4`; it is not hidden behind a norm upper bound. -/
theorem fixedBand_one_two_paired_discrepancy :
    meanCellQuadratic (fixedBandCelisoDiagonal 1 0) (datum2Basis (Sum.inl 0)) +
      meanCellQuadratic (fixedBandCelisoDiagonal 2 0) (datum2Basis (Sum.inr 0)) -
      (meanCellQuadratic
        ((2 : ℝ)⁻¹ • (fixedBandCelisoDiagonal 1 0 + fixedBandCelisoDiagonal 2 0))
        (datum2Basis (Sum.inl 0)) +
       meanCellQuadratic
        ((2 : ℝ)⁻¹ • (fixedBandCelisoDiagonal 1 0 + fixedBandCelisoDiagonal 2 0))
        (datum2Basis (Sum.inr 0))) = -3 / 4 := by
  rw [paired_meanCellQuadratic_discrepancy
    (fixedBandCelisoDiagonal_isSymm 1 0) (fixedBandCelisoDiagonal_isSymm 2 0)]
  simp only [meanCellQuadratic_smul, meanCellQuadratic_sub,
    meanCellQuadratic_fixedBand_potential_basis, meanCellQuadratic_fixedBand_flux_basis]
  norm_num

/-- The preceding paired block has nonzero absolute discrepancy `3/4`. -/
theorem fixedBand_one_two_paired_discrepancy_abs :
    |meanCellQuadratic (fixedBandCelisoDiagonal 1 0) (datum2Basis (Sum.inl 0)) +
      meanCellQuadratic (fixedBandCelisoDiagonal 2 0) (datum2Basis (Sum.inr 0)) -
      (meanCellQuadratic
        ((2 : ℝ)⁻¹ • (fixedBandCelisoDiagonal 1 0 + fixedBandCelisoDiagonal 2 0))
        (datum2Basis (Sum.inl 0)) +
       meanCellQuadratic
        ((2 : ℝ)⁻¹ • (fixedBandCelisoDiagonal 1 0 + fixedBandCelisoDiagonal 2 0))
        (datum2Basis (Sum.inr 0)))| = 3 / 4 := by
  rw [fixedBand_one_two_paired_discrepancy]
  norm_num

/-- Actual native cumulative consumer with separate datum-difference and
norm-sum controls. The conclusion uses only the exact fair adjacent average;
no `hscale`, incident-edge allocation, equal-phase scale or energy comparison
is inserted. -/
theorem native_cumulativeNormalized_paired_meanCellQuadratic_sum_le_of_controls
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (Z₀ Z₁ : Datum2)
    {δ B : ℝ} (hδ : 0 ≤ δ)
    (hz : ‖Z₀ - Z₁‖ ≤ δ) (hzsum : ‖Z₀‖ + ‖Z₁‖ ≤ B) :
    let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    let Mσ₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν
    let M := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
      hNcell ν hν
    meanCellQuadratic Mσ Z₀ + meanCellQuadratic Mσ₁ Z₁ ≤
      meanCellQuadratic M Z₀ + meanCellQuadratic M Z₁ +
        (1 / 2 : ℝ) * ‖Mσ - Mσ₁‖ * δ * B := by
  dsimp only
  have habs := native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy_norm
    D hfinite Ncut σ hNcell ν hν Z₀ Z₁
  dsimp only at habs
  have hbound : (1 / 2 : ℝ) *
      ‖cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν -
        cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν‖ *
      ‖Z₀ - Z₁‖ * (‖Z₀‖ + ‖Z₁‖) ≤
    (1 / 2 : ℝ) *
      ‖cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν -
        cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν‖ * δ * B := by
    have hcoef : 0 ≤ (1 / 2 : ℝ) *
        ‖cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν -
          cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν‖ := by
      positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz hcoef) hzsum
      (add_nonneg (norm_nonneg Z₀) (norm_nonneg Z₁)) (mul_nonneg hcoef hδ)
  have hu := (le_abs_self
    (meanCellQuadratic (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν) Z₀ +
      meanCellQuadratic (cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν) Z₁ -
      (meanCellQuadratic (fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
        hNcell ν hν) Z₀ +
       meanCellQuadratic (fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
        hNcell ν hν) Z₁))).trans habs
  linarith

end
end SquareIce.Analysis.O3WideCorrectorNativeCellPairing.Client
