/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.SaturatedBands.SameField

/-!
# Fixed-band `celiso` normalization of a saturated actual AE band

The same-field dihedral covariance proved in `AESaturatedSameField` supplies
scalar diagonal blocks.  One-phase duality and the zero trial then determine
`d = 2*(a*b-1)` and `sbar = b⁻¹`, with `d ≥ 0`, `b > 0` and `sbar ≥ ν`.
Height reversal supplies the two mixed blocks.  The final equality is the
literal native `normalizedMeanCellMatrix`, not a four-observable orbit mean.

This is a fixed-band normalized-cell theorem.  It is not a changing-cutoff
limit, a physical-response evaluation, `MainMomentStatement`, or `qip`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedSameField

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open TorusLimit

noncomputable section

/-- The inverse flux coefficient `sbar = b⁻¹` on one actual fixed band. -/
noncomputable def fixedBandSbar {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : ℝ :=
  (normalizedMeanCellQQBlock μ B σ hN ν hν 0 0)⁻¹

/-- The duality defect `d = 2*(a*b-1)` on the same actual fixed band. -/
noncomputable def fixedBandDefect {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : ℝ :=
  2 * (normalizedMeanCellPPBlock μ B σ hN ν hν 0 0 *
    normalizedMeanCellQQBlock μ B σ hN ν hν 0 0 - 1)

/-- The manuscript diagonal shape on the native `(p,q)` sum coordinates. -/
noncomputable def fixedBandCelisoDiagonal (s d : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks ((s * (1 + d / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
    (s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Duality makes the fixed-band defect nonnegative. -/
theorem fixedBandDefect_nonneg {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (B : AEActualBandData D ι) (σ : Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : 0 ≤ fixedBandDefect μ B σ hN ν hν := by
  have h := one_le_normalizedMeanCellMatrix_pp00_mul_qq00 μ B σ hN ν hν
  change 1 ≤ normalizedMeanCellPPBlock μ B σ hN ν hν 0 0 *
    normalizedMeanCellQQBlock μ B σ hN ν hν 0 0 at h
  unfold fixedBandDefect
  linarith

/-- The actual flux coefficient is strictly positive. -/
theorem normalizedMeanCellQQBlock_zero_zero_pos {D : StationaryModel}
    {ι : Type*} (μ : Measure Environment) [IsProbabilityMeasure μ]
    (B : AEActualBandData D ι) (σ : Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    0 < normalizedMeanCellQQBlock μ B σ hN ν hν 0 0 := by
  exact normalizedMeanCellMatrix_qq00_pos μ B σ hN ν hν

/-- The zero trial gives the manuscript lower bound `ν ≤ sbar`. -/
theorem nu_le_fixedBandSbar {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (B : AEActualBandData D ι) (σ : Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : ν ≤ fixedBandSbar μ B σ hN ν hν := by
  unfold fixedBandSbar normalizedMeanCellQQBlock normalizedMeanCellMatrix
  exact nu_le_phaseCentreResponse_qq00_inv μ B σ hN ν hν

/-- Algebraically, `a = sbar*(1+d/2)` for the definitions above. -/
theorem normalizedMeanCellPPBlock_zero_zero_eq_sbar_defect
    {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (B : AEActualBandData D ι) (σ : Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    normalizedMeanCellPPBlock μ B σ hN ν hν 0 0 =
      fixedBandSbar μ B σ hN ν hν * (1 + fixedBandDefect μ B σ hN ν hν / 2) := by
  have hb : normalizedMeanCellQQBlock μ B σ hN ν hν 0 0 ≠ 0 :=
    ne_of_gt (normalizedMeanCellQQBlock_zero_zero_pos μ B σ hN ν hν)
  unfold fixedBandSbar fixedBandDefect
  field_simp [hb]
  ring

/-- Full fixed-band normalized-cell evaluation on a saturated physical band.
All coefficients and all matrix entries refer to one band, phase, cell and
weight.  The only law inputs are reflection, transpose and reversal. -/
theorem normalizedMeanCellMatrix_celiso_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 ≤ fixedBandDefect D.π B σ hN ν hν ∧
    0 < normalizedMeanCellQQBlock D.π B σ hN ν hν 0 0 ∧
    ν ≤ fixedBandSbar D.π B σ hN ν hν ∧
    normalizedMeanCellMatrix D.π B σ hN ν hν =
      fixedBandCelisoDiagonal (fixedBandSbar D.π B σ hN ν hν)
        (fixedBandDefect D.π B σ hN ν hν) := by
  let _ := D.probability
  have hd := fixedBandDefect_nonneg D.π B σ hN ν hν
  have hb := normalizedMeanCellQQBlock_zero_zero_pos D.π B σ hN ν hν
  have hsbar := nu_le_fixedBandSbar D.π B σ hN ν hν
  have hscalar := normalizedMeanCell_diagonalScalar_of_isSeedSaturated
    B hs hreflect htrans σ hN ν hν
  have ha := normalizedMeanCellPPBlock_zero_zero_eq_sbar_defect
    D.π B σ hN ν hν
  have hpp : normalizedMeanCellPPBlock D.π B σ hN ν hν =
      (fixedBandSbar D.π B σ hN ν hν *
        (1 + fixedBandDefect D.π B σ hN ν hν / 2)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hscalar.1, ha]
  have hqq : normalizedMeanCellQQBlock D.π B σ hN ν hν =
      (fixedBandSbar D.π B σ hN ν hν)⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hscalar.2]
    unfold fixedBandSbar
    rw [inv_inv]
  refine ⟨hd, hb, hsbar, ?_⟩
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · have h := congrFun (congrFun hpp i) j
    simpa [fixedBandCelisoDiagonal, normalizedMeanCellPPBlock] using h
  · simpa [fixedBandCelisoDiagonal] using
      normalizedMeanCellMatrix_potentialRow_fluxColumn_reverse_eq_zero
        B hrev σ hN ν hν i j
  · simpa [fixedBandCelisoDiagonal] using
      normalizedMeanCellMatrix_fluxRow_potentialColumn_reverse_eq_zero
        B hrev σ hN ν hν i j
  · have h := congrFun (congrFun hqq i) j
    simpa [fixedBandCelisoDiagonal, normalizedMeanCellQQBlock] using h

end
end SquareIce.CelisoDuality.AESaturatedSameField
