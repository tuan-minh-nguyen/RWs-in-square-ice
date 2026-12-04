import SquareIce.Analysis.O3WideCorrectorNativeCellPairing
import SquareIce.Components.CumulativeSameField
import SquareIce.Analysis.O3ContiguousCellChangedL2Moments

set_option warningAsError true
set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Native paired cells with exact `celiso` matrix differences

This module computes the adjacent fixed-phase matrix difference supplied by
native dihedral and reversal invariance.  The matrix factor in the accepted
paired-cell discrepancy is therefore the exact maximum of the potential and
flux diagonal errors, rather than an unproved smallness assumption.  No datum
oscillation rate, scale decay, incident-edge estimate or energy comparison is
claimed.
-/

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory
open SquareIce Components InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Moments
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.CelisoTranspose SquareIce.CelisoReflection.GridTranspose
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

namespace SquareIce.Analysis.O3WideCorrectorCelisoCellPairing

open SquareIce.Analysis.O3WideCorrectorNativeCellPairing

noncomputable section

/-- The two scalar diagonal discrepancies of a pair of mean-cell matrices. -/
def adjacentMeanCellDiagonalError
    (M₀ M₁ : Matrix CellIndex CellIndex ℝ) : ℝ :=
  max
    |M₀ (Sum.inl 0) (Sum.inl 0) - M₁ (Sum.inl 0) (Sum.inl 0)|
    |M₀ (Sum.inr 0) (Sum.inr 0) - M₁ (Sum.inr 0) (Sum.inr 0)|

/-- The vector of diagonal entries in the difference of two native `celiso`
matrices. -/
def fixedBandCelisoDiagonalDifferenceVector (s₀ d₀ s₁ d₁ : ℝ) : CellIndex → ℝ
  | Sum.inl _ => s₀ * (1 + d₀ / 2) - s₁ * (1 + d₁ / 2)
  | Sum.inr _ => s₀⁻¹ - s₁⁻¹

lemma fixedBandCelisoDiagonal_sub_eq_diagonal (s₀ d₀ s₁ d₁ : ℝ) :
    fixedBandCelisoDiagonal s₀ d₀ - fixedBandCelisoDiagonal s₁ d₁ =
      Matrix.diagonal (fixedBandCelisoDiagonalDifferenceVector s₀ d₀ s₁ d₁) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases h : i = j <;>
    simp [fixedBandCelisoDiagonal, fixedBandCelisoDiagonalDifferenceVector,
      Matrix.diagonal, h, eq_comm]

/-- Exact matrix `L²` operator norm of the adjacent `celiso` difference. -/
theorem fixedBandCelisoDiagonal_sub_norm (s₀ d₀ s₁ d₁ : ℝ) :
    ‖fixedBandCelisoDiagonal s₀ d₀ - fixedBandCelisoDiagonal s₁ d₁‖ =
      max
        |s₀ * (1 + d₀ / 2) - s₁ * (1 + d₁ / 2)|
        |s₀⁻¹ - s₁⁻¹| := by
  rw [fixedBandCelisoDiagonal_sub_eq_diagonal, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg
      (le_trans (abs_nonneg (s₀ * (1 + d₀ / 2) - s₁ * (1 + d₁ / 2)))
        (le_max_left _ _))).2
    intro i
    rcases i with i | i
    · simpa only [fixedBandCelisoDiagonalDifferenceVector, Real.norm_eq_abs] using
        le_max_left
        |s₀ * (1 + d₀ / 2) - s₁ * (1 + d₁ / 2)| |s₀⁻¹ - s₁⁻¹|
    · simpa only [fixedBandCelisoDiagonalDifferenceVector, Real.norm_eq_abs] using
        le_max_right
        |s₀ * (1 + d₀ / 2) - s₁ * (1 + d₁ / 2)| |s₀⁻¹ - s₁⁻¹|
  · apply max_le
    · simpa only [fixedBandCelisoDiagonalDifferenceVector, Real.norm_eq_abs] using
        norm_le_pi_norm (fixedBandCelisoDiagonalDifferenceVector s₀ d₀ s₁ d₁)
          (Sum.inl (0 : Fin 2))
    · simpa only [fixedBandCelisoDiagonalDifferenceVector, Real.norm_eq_abs] using
        norm_le_pi_norm (fixedBandCelisoDiagonalDifferenceVector s₀ d₀ s₁ d₁)
          (Sum.inr (0 : Fin 2))

@[simp] lemma adjacentMeanCellDiagonalError_fixedBand (s₀ d₀ s₁ d₁ : ℝ) :
    adjacentMeanCellDiagonalError
      (fixedBandCelisoDiagonal s₀ d₀) (fixedBandCelisoDiagonal s₁ d₁) =
    max
      |s₀ * (1 + d₀ / 2) - s₁ * (1 + d₁ / 2)|
      |s₀⁻¹ - s₁⁻¹| := by
  simp [adjacentMeanCellDiagonalError, fixedBandCelisoDiagonal]

/-- On the actual native cumulative field, dihedral and reversal invariance
compute the adjacent matrix norm exactly. -/
theorem cumulativeNormalizedMeanCellMatrix_sub_norm_celiso
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    let Mσ₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν
    ‖Mσ - Mσ₁‖ = adjacentMeanCellDiagonalError Mσ Mσ₁ := by
  dsimp only
  let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
  let Mσ₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν
  obtain ⟨_, _, _, hMσ⟩ := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev Ncut σ hNcell ν hν
  obtain ⟨_, _, _, hMσ₁⟩ := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev Ncut (σ + 1) hNcell ν hν
  rw [hMσ, hMσ₁, adjacentMeanCellDiagonalError_fixedBand]
  exact fixedBandCelisoDiagonal_sub_norm _ _ _ _

/-- The exact native paired discrepancy bound with its adjacent matrix factor
computed from the two `celiso` diagonal entries. -/
theorem native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy_norm_celiso
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (Z₀ Z₁ : Datum2) :
    let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    let Mσ₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν
    let M := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
      hNcell ν hν
    |meanCellQuadratic Mσ Z₀ + meanCellQuadratic Mσ₁ Z₁ -
        (meanCellQuadratic M Z₀ + meanCellQuadratic M Z₁)| ≤
      (1 / 2 : ℝ) * adjacentMeanCellDiagonalError Mσ Mσ₁ *
        ‖Z₀ - Z₁‖ * (‖Z₀‖ + ‖Z₁‖) := by
  dsimp only
  have h := native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy_norm
    D hfinite Ncut σ hNcell ν hν Z₀ Z₁
  dsimp only at h
  rw [cumulativeNormalizedMeanCellMatrix_sub_norm_celiso
    D hfinite hreflect htrans hrev Ncut σ hNcell ν hν] at h
  exact h

/-- Expected native pair discrepancy: finite range discharges every
integrability side condition, and Cauchy--Schwarz allocates the product into
the actual datum oscillation and boundedness second moments. -/
theorem integral_native_cumulativeNormalized_pair_discrepancy_norm_celiso
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν)
    {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (A : FiniteRangeMap Environment β) (P₀ P₁ : β → Datum2) :
    let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    let Mσ₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν
    let M := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
      hNcell ν hν
    |∫ ω, (meanCellQuadratic Mσ (P₀ (A.toFun ω)) +
        meanCellQuadratic Mσ₁ (P₁ (A.toFun ω)) -
        (meanCellQuadratic M (P₀ (A.toFun ω)) +
          meanCellQuadratic M (P₁ (A.toFun ω)))) ∂D.π| ≤
      (1 / 2 : ℝ) * adjacentMeanCellDiagonalError Mσ Mσ₁ *
        Real.sqrt (∫ ω, ‖P₀ (A.toFun ω) - P₁ (A.toFun ω)‖ ^ 2 ∂D.π) *
        Real.sqrt (∫ ω, (‖P₀ (A.toFun ω)‖ + ‖P₁ (A.toFun ω)‖) ^ 2 ∂D.π) := by
  dsimp only
  let Mσ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
  let Mσ₁ := cumulativeNormalizedMeanCellMatrix D hfinite Ncut (σ + 1) hNcell ν hν
  let M := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut)
    hNcell ν hν
  let e := adjacentMeanCellDiagonalError Mσ Mσ₁
  let c : ℝ := (1 / 2 : ℝ) * e
  let f : Environment → ℝ := fun ω => ‖P₀ (A.toFun ω) - P₁ (A.toFun ω)‖
  let g : Environment → ℝ := fun ω => ‖P₀ (A.toFun ω)‖ + ‖P₁ (A.toFun ω)‖
  let d : Environment → ℝ := fun ω =>
    meanCellQuadratic Mσ (P₀ (A.toFun ω)) +
      meanCellQuadratic Mσ₁ (P₁ (A.toFun ω)) -
      (meanCellQuadratic M (P₀ (A.toFun ω)) +
        meanCellQuadratic M (P₁ (A.toFun ω)))
  have hpoint (ω : Environment) : |d ω| ≤ c * f ω * g ω := by
    dsimp only [d, c, e, f, g, Mσ, Mσ₁, M]
    exact native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy_norm_celiso
      D hfinite hreflect htrans hrev Ncut σ hNcell ν hν _ _
  have hd : Integrable d D.π := A.integrable_comp (fun b =>
    meanCellQuadratic Mσ (P₀ b) + meanCellQuadratic Mσ₁ (P₁ b) -
      (meanCellQuadratic M (P₀ b) + meanCellQuadratic M (P₁ b)))
  have hmajor : Integrable (fun ω => c * f ω * g ω) D.π :=
    A.integrable_comp (fun b => c * ‖P₀ b - P₁ b‖ * (‖P₀ b‖ + ‖P₁ b‖))
  have hf : Integrable (fun ω => f ω ^ 2) D.π :=
    A.integrable_comp (fun b => ‖P₀ b - P₁ b‖ ^ 2)
  have hg : Integrable (fun ω => g ω ^ 2) D.π :=
    A.integrable_comp (fun b => (‖P₀ b‖ + ‖P₁ b‖) ^ 2)
  have hc : 0 ≤ c := by
    dsimp only [c, e, adjacentMeanCellDiagonalError]
    exact mul_nonneg (by norm_num)
      (le_trans (abs_nonneg _) (le_max_left _ _))
  have hcs : (∫ ω, f ω * g ω ∂D.π) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂D.π) * Real.sqrt (∫ ω, g ω ^ 2 ∂D.π) :=
    integral_mul_le_sqrt_sq f g (fun ω => norm_nonneg _)
      (fun ω => add_nonneg (norm_nonneg _) (norm_nonneg _)) hf hg
  calc
    |∫ ω, (meanCellQuadratic Mσ (P₀ (A.toFun ω)) +
        meanCellQuadratic Mσ₁ (P₁ (A.toFun ω)) -
        (meanCellQuadratic M (P₀ (A.toFun ω)) +
          meanCellQuadratic M (P₁ (A.toFun ω)))) ∂D.π| = |∫ ω, d ω ∂D.π| := rfl
    _ ≤ ∫ ω, |d ω| ∂D.π := abs_integral_le_integral_abs
    _ ≤ ∫ ω, c * f ω * g ω ∂D.π := integral_mono hd.abs hmajor hpoint
    _ = c * ∫ ω, f ω * g ω ∂D.π := by
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    _ ≤ c * (Real.sqrt (∫ ω, f ω ^ 2 ∂D.π) *
        Real.sqrt (∫ ω, g ω ^ 2 ∂D.π)) := mul_le_mul_of_nonneg_left hcs hc
    _ = (1 / 2 : ℝ) * adjacentMeanCellDiagonalError Mσ Mσ₁ *
        Real.sqrt (∫ ω, ‖P₀ (A.toFun ω) - P₁ (A.toFun ω)‖ ^ 2 ∂D.π) *
        Real.sqrt (∫ ω, (‖P₀ (A.toFun ω)‖ + ‖P₁ (A.toFun ω)‖) ^ 2 ∂D.π) := by
      dsimp only [c, e, f, g]
      ring

end
end SquareIce.Analysis.O3WideCorrectorCelisoCellPairing
