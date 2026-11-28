/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairResidual
import SquareIce.InfiniteVolume.NativeSuccessorCellCorrector

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Massive-primal comparison between two cumulative cells

The two fields below are the actual one-copy normalized cumulative fields at
independent old and new cutoffs. Their square cells also have independent
side lengths and independent uniform grid offsets. Each aligned datum uses
the inverse flux of the fair-phase mean cell at that cutoff and that square.

The estimate compares the change of massive-primal response with `s₁ - s₀`.
Both defect square roots and both literal rectangle-width Poincare terms
remain visible. Fixed-cutoff `celener` then supplies the exact explicit factor
`4 * lambda / ν` multiplying `N₀²s₀ + N₁²s₁`. No intermediate matrix is
identified across the different offset spaces; only the two scalar responses
are subtracted. This is not a contraction, a changing-cell limit, or a proof
that either defect is small.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairResidual

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral
open CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid

noncomputable section

/-- Compare actual normalized cumulative responses at independent old/new
cutoffs and independent square side lengths. The two physical samples live
on their original phase-augmented law times their respective offset law, and
all aligned data, masses and square-cell boundary weights are retained. -/
theorem cumulativeNormalized_abs_cellMassivePrimalIntegral_increment_le_twoCell
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (N₀ N₁ : ℕ) {Ncell₀ Ncell₁ : ℕ}
    (hNcell₀ : 0 < Ncell₀) (hNcell₁ : 0 < Ncell₁)
    (ν : ℝ) (hν : 0 < ν)
    (hdle₀ : meanCellDefect (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite N₀) hNcell₀ ν hν) ≤ 1)
    (hdle₁ : meanCellDefect (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite N₁) hNcell₁ ν hν) ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    let G₀ := cumulativeAugmentedFaceField D hfinite N₀
    let G₁ := cumulativeAugmentedFaceField D hfinite N₁
    let M₀ := fairPhaseMeanCellMatrix D G₀ hNcell₀ ν hν
    let M₁ := fairPhaseMeanCellMatrix D G₁ hNcell₁ ν hν
    let s₀ := meanCellInverseFlux M₀
    let s₁ := meanCellInverseFlux M₁
    let d₀ := meanCellDefect M₀
    let d₁ := meanCellDefect M₁
    let U₀ := squareRect Ncell₀ hNcell₀
    let U₁ := squareRect Ncell₁ hNcell₁
    let A₀ := augmentedJointCellDataMapOfFiniteRange G₀
      (cumulativeNormalized_finiteRange D hfinite N₀) U₀ 0
    let A₁ := augmentedJointCellDataMapOfFiniteRange G₁
      (cumulativeNormalized_finiteRange D hfinite N₁) U₁ 0
    let μ₀ := (law D).prod (offsetLaw U₀)
    let μ₁ := (law D).prod (offsetLaw U₁)
    |(cellMassivePrimalIntegral U₁ A₁.toFun μ₁ ν hν
        (FiniteCell.pair p (s₁ • p)) lambda -
      cellMassivePrimalIntegral U₀ A₀.toFun μ₀ ν hν
        (FiniteCell.pair p (s₀ • p)) lambda) - (s₁ - s₀)| ≤
      4 * lambda * ν⁻¹ * ((Ncell₀ : ℝ) ^ 2 * s₀ + (Ncell₁ : ℝ) ^ 2 * s₁) +
        s₀ * Real.sqrt d₀ + s₁ * Real.sqrt d₁ := by
  dsimp only
  let G₀ := cumulativeAugmentedFaceField D hfinite N₀
  let G₁ := cumulativeAugmentedFaceField D hfinite N₁
  let M₀ := fairPhaseMeanCellMatrix D G₀ hNcell₀ ν hν
  let M₁ := fairPhaseMeanCellMatrix D G₁ hNcell₁ ν hν
  let s₀ := meanCellInverseFlux M₀
  let s₁ := meanCellInverseFlux M₁
  let d₀ := meanCellDefect M₀
  let d₁ := meanCellDefect M₁
  let U₀ := squareRect Ncell₀ hNcell₀
  let U₁ := squareRect Ncell₁ hNcell₁
  let A₀ := augmentedJointCellDataMapOfFiniteRange G₀
    (cumulativeNormalized_finiteRange D hfinite N₀) U₀ 0
  let A₁ := augmentedJointCellDataMapOfFiniteRange G₁
    (cumulativeNormalized_finiteRange D hfinite N₁) U₁ 0
  let μ₀ := (law D).prod (offsetLaw U₀)
  let μ₁ := (law D).prod (offsetLaw U₁)
  let P₀ := FiniteCell.pair p (s₀ • p)
  let P₁ := FiniteCell.pair p (s₁ • p)
  let _ : IsProbabilityMeasure (offsetLaw U₀) := by
    unfold offsetLaw
    infer_instance
  let _ : IsProbabilityMeasure (offsetLaw U₁) := by
    unfold offsetLaw
    infer_instance
  let _ : IsProbabilityMeasure μ₀ := by
    dsimp only [μ₀]
    infer_instance
  let _ : IsProbabilityMeasure μ₁ := by
    dsimp only [μ₁]
    infer_instance
  have hrange₀ : ∀ σ x, (Set.range (fun ω => G₀.toFun (ω, σ) x)).Finite := by
    exact cumulativeNormalized_finiteRange D hfinite N₀
  have hrange₁ : ∀ σ x, (Set.range (fun ω => G₁.toFun (ω, σ) x)).Finite := by
    exact cumulativeNormalized_finiteRange D hfinite N₁
  obtain ⟨hd₀, hq₀, hνs₀, hM₀⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev N₀ hNcell₀ ν hν
  obtain ⟨hd₁, hq₁, hνs₁, hM₁⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev N₁ hNcell₁ ν hν
  have hs₀ : 0 < s₀ := hν.trans_le hνs₀
  have hs₁ : 0 < s₁ := hν.trans_le hνs₁
  have hceliso₀ : (∫ a, inner ℝ P₀
      (CelisoDuality.cellCoarse U₀ (A₀.toFun a) ν hν P₀) ∂μ₀) =
      2 * s₀ + s₀ * d₀ / 2 := by
    exact integral_augmentedCellCoarse_pair_of_fairMatrix
      D G₀ hrange₀ hNcell₀ ν hν hs₀ hM₀ p hp
  have hceliso₁ : (∫ a, inner ℝ P₁
      (CelisoDuality.cellCoarse U₁ (A₁.toFun a) ν hν P₁) ∂μ₁) =
      2 * s₁ + s₁ * d₁ / 2 := by
    exact integral_augmentedCellCoarse_pair_of_fairMatrix
      D G₁ hrange₁ hNcell₁ ν hν hs₁ hM₁ p hp
  have hgrad₀ : cellGradientMoment U₀ A₀ μ₀ ν hν P₀ ≤ (2 * ν⁻¹) * s₀ :=
    cellGradientMoment_le_two_inv_nu_mul_of_celiso
      U₀ A₀ μ₀ ν hν hνs₀ hd₀ hdle₀ p hp hceliso₀
  have hgrad₁ : cellGradientMoment U₁ A₁ μ₁ ν hν P₁ ≤ (2 * ν⁻¹) * s₁ :=
    cellGradientMoment_le_two_inv_nu_mul_of_celiso
      U₁ A₁ μ₁ ν hν hνs₁ hd₁ hdle₁ p hp hceliso₁
  have hmass₀ : |cellMassivePrimalIntegral U₀ A₀.toFun μ₀ ν hν P₀ lambda -
      (s₀ - ν)| ≤ 2 * lambda * (U₀.m : ℝ) ^ 2 *
        cellGradientMoment U₀ A₀ μ₀ ν hν P₀ + s₀ * Real.sqrt d₀ := by
    rw [cellMassivePrimalIntegral_eq_cellMassivePrimalMoment]
    exact abs_cellMassivePrimalMoment_sub_celiso_le
      U₀ A₀ μ₀ ν hν hνs₀ hd₀ hdle₀ p hp hlambda hceliso₀
  have hmass₁ : |cellMassivePrimalIntegral U₁ A₁.toFun μ₁ ν hν P₁ lambda -
      (s₁ - ν)| ≤ 2 * lambda * (U₁.m : ℝ) ^ 2 *
        cellGradientMoment U₁ A₁ μ₁ ν hν P₁ + s₁ * Real.sqrt d₁ := by
    rw [cellMassivePrimalIntegral_eq_cellMassivePrimalMoment]
    exact abs_cellMassivePrimalMoment_sub_celiso_le
      U₁ A₁ μ₁ ν hν hνs₁ hd₁ hdle₁ p hp hlambda hceliso₁
  change |(cellMassivePrimalIntegral U₁ A₁.toFun μ₁ ν hν P₁ lambda -
      cellMassivePrimalIntegral U₀ A₀.toFun μ₀ ν hν P₀ lambda) - (s₁ - s₀)| ≤ _
  calc
    |(cellMassivePrimalIntegral U₁ A₁.toFun μ₁ ν hν P₁ lambda -
        cellMassivePrimalIntegral U₀ A₀.toFun μ₀ ν hν P₀ lambda) - (s₁ - s₀)| =
        |(cellMassivePrimalIntegral U₁ A₁.toFun μ₁ ν hν P₁ lambda - (s₁ - ν)) -
          (cellMassivePrimalIntegral U₀ A₀.toFun μ₀ ν hν P₀ lambda - (s₀ - ν))| := by
            congr 1
            ring
    _ ≤ |cellMassivePrimalIntegral U₁ A₁.toFun μ₁ ν hν P₁ lambda - (s₁ - ν)| +
        |cellMassivePrimalIntegral U₀ A₀.toFun μ₀ ν hν P₀ lambda - (s₀ - ν)| :=
      abs_sub _ _
    _ ≤ (2 * lambda * (U₁.m : ℝ) ^ 2 * cellGradientMoment U₁ A₁ μ₁ ν hν P₁ +
          s₁ * Real.sqrt d₁) +
        (2 * lambda * (U₀.m : ℝ) ^ 2 * cellGradientMoment U₀ A₀ μ₀ ν hν P₀ +
          s₀ * Real.sqrt d₀) := add_le_add hmass₁ hmass₀
    _ ≤ (2 * lambda * (U₁.m : ℝ) ^ 2 * ((2 * ν⁻¹) * s₁) +
          s₁ * Real.sqrt d₁) +
        (2 * lambda * (U₀.m : ℝ) ^ 2 * ((2 * ν⁻¹) * s₀) +
          s₀ * Real.sqrt d₀) := by
      have hcoef₀ : 0 ≤ 2 * lambda * (U₀.m : ℝ) ^ 2 := by positivity
      have hcoef₁ : 0 ≤ 2 * lambda * (U₁.m : ℝ) ^ 2 := by positivity
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hgrad₁ hcoef₁) (le_refl _))
        (add_le_add (mul_le_mul_of_nonneg_left hgrad₀ hcoef₀) (le_refl _))
    _ = 4 * lambda * ν⁻¹ * ((Ncell₀ : ℝ) ^ 2 * s₀ + (Ncell₁ : ℝ) ^ 2 * s₁) +
          s₀ * Real.sqrt d₀ + s₁ * Real.sqrt d₁ := by
      change (2 * lambda * (Ncell₁ : ℝ) ^ 2 * ((2 * ν⁻¹) * s₁) +
          s₁ * Real.sqrt d₁) +
        (2 * lambda * (Ncell₀ : ℝ) ^ 2 * ((2 * ν⁻¹) * s₀) +
          s₀ * Real.sqrt d₀) = _
      ring

end
end SquareIce.ComponentBandBridge.CumulativeFairResidual
