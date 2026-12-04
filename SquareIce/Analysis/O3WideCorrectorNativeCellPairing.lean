import SquareIce.Analysis.O3ContiguousCellCanonicalMean
import SquareIce.Analysis.WideInterval
import SquareIce.Components.CumulativeFairPhaseScaleArithmetic

set_option warningAsError true
set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Paired mean-cell quadratic discrepancies

This module converts the accepted paired-phase polarization and norm estimate
to the literal four-dimensional mean-cell matrices and `Datum2`. It proves the
adjacent-phase average for the actual cumulative normalized matrix and its
exact discrepancy against the canonical fair matrix. It does not prove a bound
on the adjacent matrix difference, a datum-oscillation scale, an incident-edge
allocation, or any summed energy comparison.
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
open SquareIce.CelisoDuality
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

namespace SquareIce.Analysis.O3WideCorrectorNativeCellPairing

noncomputable section

abbrev CellIndex := Fin 2 ⊕ Fin 2

noncomputable def datumCoordinates (Z : Datum2) : EuclideanSpace ℝ CellIndex :=
  datum2Basis.repr Z

@[simp] lemma datumCoordinates_ofLp (Z : Datum2) :
    (datumCoordinates Z).ofLp = (datum2Basis.repr Z).ofLp := rfl

lemma datumCoordinates_apply (Z : Datum2) (i : CellIndex) :
    datumCoordinates Z i = (datum2Basis.repr Z) i := rfl

@[simp] lemma norm_datumCoordinates (Z : Datum2) :
    ‖datumCoordinates Z‖ = ‖Z‖ := by
  exact datum2Basis.repr.norm_map Z

lemma meanCellQuadratic_add (M N : Matrix CellIndex CellIndex ℝ) (Z : Datum2) :
    meanCellQuadratic (M + N) Z = meanCellQuadratic M Z + meanCellQuadratic N Z := by
  simp only [meanCellQuadratic, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

lemma meanCellQuadratic_sub (M N : Matrix CellIndex CellIndex ℝ) (Z : Datum2) :
    meanCellQuadratic (M - N) Z = meanCellQuadratic M Z - meanCellQuadratic N Z := by
  simp only [meanCellQuadratic, Matrix.sub_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

lemma meanCellQuadratic_smul (c : ℝ) (M : Matrix CellIndex CellIndex ℝ) (Z : Datum2) :
    meanCellQuadratic (c • M) Z = c * meanCellQuadratic M Z := by
  simp only [meanCellQuadratic, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring

lemma quadraticAction_toEuclideanCLM (M : Matrix CellIndex CellIndex ℝ) (Z : Datum2) :
    SquareIce.WideInterval.quadraticAction
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M)
        (datumCoordinates Z) = meanCellQuadratic M Z := by
  rw [SquareIce.WideInterval.quadraticAction, Matrix.inner_toEuclideanCLM]
  simp only [meanCellQuadratic, datumCoordinates, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring

lemma isSymmetricC_toEuclideanCLM {M : Matrix CellIndex CellIndex ℝ}
    (hM : M.IsSymm) :
    SquareIce.WideInterval.IsSymmetricC
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M) := by
  intro x y
  rw [real_inner_comm]
  simp only [Matrix.inner_toEuclideanCLM]
  have h := Matrix.dotProduct_transpose_mulVec M x y
  simpa only [hM.eq] using h.symm

@[simp] lemma datumCoordinates_sub (Z₀ Z₁ : Datum2) :
    datumCoordinates (Z₀ - Z₁) = datumCoordinates Z₀ - datumCoordinates Z₁ := by
  change datum2Basis.repr (Z₀ - Z₁) = datum2Basis.repr Z₀ - datum2Basis.repr Z₁
  exact map_sub datum2Basis.repr Z₀ Z₁

@[simp] lemma toEuclideanCLM_phaseAverage (M₀ M₁ : Matrix CellIndex CellIndex ℝ) :
    SquareIce.WideInterval.phaseAverage
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₀)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₁) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex))
        ((2 : ℝ)⁻¹ • (M₀ + M₁)) := by
  simp [SquareIce.WideInterval.phaseAverage]

@[simp] lemma toEuclideanCLM_phaseHalfDifference
    (M₀ M₁ : Matrix CellIndex CellIndex ℝ) :
    SquareIce.WideInterval.phaseHalfDifference
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₀)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₁) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex))
        ((2 : ℝ)⁻¹ • (M₀ - M₁)) := by
  simp [SquareIce.WideInterval.phaseHalfDifference]

/-- Exact paired-cell discrepancy in the native datum basis. The half-difference
of coefficient matrices acts once on each of the two cell data; symmetry is
inherited from the accepted polarization argument. -/
lemma paired_meanCellQuadratic_discrepancy
    {M₀ M₁ : Matrix CellIndex CellIndex ℝ}
    (hM₀ : M₀.IsSymm) (hM₁ : M₁.IsSymm) (Z₀ Z₁ : Datum2) :
    meanCellQuadratic M₀ Z₀ + meanCellQuadratic M₁ Z₁ -
        (meanCellQuadratic ((2 : ℝ)⁻¹ • (M₀ + M₁)) Z₀ +
          meanCellQuadratic ((2 : ℝ)⁻¹ • (M₀ + M₁)) Z₁) =
      meanCellQuadratic ((2 : ℝ)⁻¹ • (M₀ - M₁)) Z₀ -
        meanCellQuadratic ((2 : ℝ)⁻¹ • (M₀ - M₁)) Z₁ := by
  have h := SquareIce.WideInterval.paired_phase_discrepancy
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₀)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₁)
    (isSymmetricC_toEuclideanCLM hM₀) (isSymmetricC_toEuclideanCLM hM₁)
    (datumCoordinates Z₀) (datumCoordinates Z₁)
  have hp := SquareIce.WideInterval.phaseHalfDifference_pair
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₀)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₁)
    (isSymmetricC_toEuclideanCLM hM₀) (isSymmetricC_toEuclideanCLM hM₁)
    (datumCoordinates Z₀) (datumCoordinates Z₁)
  rw [hp] at h
  simpa only [quadraticAction_toEuclideanCLM, toEuclideanCLM_phaseAverage,
    toEuclideanCLM_phaseHalfDifference] using h

lemma paired_meanCellQuadratic_discrepancy_norm
    {M₀ M₁ : Matrix CellIndex CellIndex ℝ}
    (hM₀ : M₀.IsSymm) (hM₁ : M₁.IsSymm) (Z₀ Z₁ : Datum2) :
    |meanCellQuadratic M₀ Z₀ + meanCellQuadratic M₁ Z₁ -
        (meanCellQuadratic ((2 : ℝ)⁻¹ • (M₀ + M₁)) Z₀ +
          meanCellQuadratic ((2 : ℝ)⁻¹ • (M₀ + M₁)) Z₁)| ≤
      (1 / 2 : ℝ) * ‖M₀ - M₁‖ * ‖Z₀ - Z₁‖ * (‖Z₀‖ + ‖Z₁‖) := by
  have h := SquareIce.WideInterval.paired_phase_discrepancy_norm
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₀)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := CellIndex)) M₁)
    (isSymmetricC_toEuclideanCLM hM₀) (isSymmetricC_toEuclideanCLM hM₁)
    (datumCoordinates Z₀) (datumCoordinates Z₁)
  simpa only [quadraticAction_toEuclideanCLM, toEuclideanCLM_phaseAverage,
    map_sub, Matrix.cstar_norm_def, ← map_sub, ← datumCoordinates_sub,
    norm_datumCoordinates] using h

end
end SquareIce.Analysis.O3WideCorrectorNativeCellPairing

namespace SquareIce.Analysis.O3WideCorrectorNativeCellPairing

open SquareIce.ComponentBandBridge.CumulativeFairResidual.FairPhaseScaleArithmetic

noncomputable section

lemma fixedPhaseMeanCellMatrix_adjacent_average
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (σ : Phase) :
    (2 : ℝ)⁻¹ •
        (fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν +
          fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G (σ + 1)) hN ν hν) =
      fairPhaseMeanCellMatrix D G hN ν hν := by
  rw [fairPhaseMeanCellMatrix_eq_two_phase_average]
  have hphase (τ : Phase) : τ = 0 ∨ τ = 1 := by
    fin_cases τ <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hphase σ with rfl | rfl
  · rw [show (0 : Phase) + 1 = 1 by decide]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  · rw [show (1 : Phase) + 1 = 0 by decide]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

lemma cumulativeNormalizedMeanCellMatrix_isSymm
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact centreResponse_symm D.π (cumulativeNormalizedPhaseObservable D hfinite Ncut σ)
    hNcell ν hν _ _

lemma cumulativeNormalizedMeanCellMatrix_adjacent_average
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    (2 : ℝ)⁻¹ •
        (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν +
          cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν) =
      fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
        hNcell ν hν := by
  exact fixedPhaseMeanCellMatrix_adjacent_average D
    (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν σ

/-- Exact native cumulative pair discrepancy against the canonical fair matrix.
Only the actual adjacent-phase average is used; no equal-phase scale is assumed. -/
theorem native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (Z₀ Z₁ : Datum2) :
    let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    let Mσ₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν
    let M := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
      hNcell ν hν
    meanCellQuadratic Mσ Z₀ + meanCellQuadratic Mσ₁ Z₁ -
        (meanCellQuadratic M Z₀ + meanCellQuadratic M Z₁) =
      meanCellQuadratic ((2 : ℝ)⁻¹ • (Mσ - Mσ₁)) Z₀ -
        meanCellQuadratic ((2 : ℝ)⁻¹ • (Mσ - Mσ₁)) Z₁ := by
  dsimp only
  rw [← cumulativeNormalizedMeanCellMatrix_adjacent_average
    D hfinite Ncut σ hNcell ν hν]
  exact paired_meanCellQuadratic_discrepancy
    (cumulativeNormalizedMeanCellMatrix_isSymm D hfinite Ncut σ hNcell ν hν)
    (cumulativeNormalizedMeanCellMatrix_isSymm D hfinite Ncut (σ + 1) hNcell ν hν)
    Z₀ Z₁

/-- Exact native mean-cell pair discrepancy, with the fair matrix as reference
and the matrix `L²` operator norm. No common fixed-phase inverse-flux scale is
introduced. -/
theorem native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy_norm
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (Z₀ Z₁ : Datum2) :
    let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    let Mσ₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν
    let M := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
      hNcell ν hν
    |meanCellQuadratic Mσ Z₀ + meanCellQuadratic Mσ₁ Z₁ -
        (meanCellQuadratic M Z₀ + meanCellQuadratic M Z₁)| ≤
      (1 / 2 : ℝ) * ‖Mσ - Mσ₁‖ * ‖Z₀ - Z₁‖ * (‖Z₀‖ + ‖Z₁‖) := by
  dsimp only
  rw [← cumulativeNormalizedMeanCellMatrix_adjacent_average
    D hfinite Ncut σ hNcell ν hν]
  exact paired_meanCellQuadratic_discrepancy_norm
    (cumulativeNormalizedMeanCellMatrix_isSymm D hfinite Ncut σ hNcell ν hν)
    (cumulativeNormalizedMeanCellMatrix_isSymm D hfinite Ncut (σ + 1) hNcell ν hν)
    Z₀ Z₁

end
end SquareIce.Analysis.O3WideCorrectorNativeCellPairing
