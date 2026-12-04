/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewNestedNativeOldMatrix

/-!
# Residual absorption with the native H16 premise discharged

The changed-cell residual scale theorem is applied to the exact native H16
cap.  Only the two genuinely open oscillation rates and the old-matrix fourth
moment remain as statistical inputs.  No old-average rate, oscillation rate or
unconditional good-event statement is asserted here.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewNestedNativeH16.Client

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3CelnewResidualScaleAbsorption
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeH16
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeOldMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The exact nested residual estimate after native evaluation of H16.  The
constant `CH` is chosen once, before all cutoff and nested-cell data. -/
theorem exists_actualNestedAnchoredChangedCell_residualError_sq_le_const_inv_pow_198_of_oscillation_and_oldMatrix_caps
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (CI CV : ℝ) (hCI : 1 ≤ CI) (hCV : 1 ≤ CV) :
    ∃ CH : ℝ, 0 ≤ CH ∧ ∀ (sbar : ℝ), Real.exp 1 ≤ sbar →
      ∀ (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
        (ha : 0 < a) (hr : 0 < r),
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (I.card : ℝ) ≤ CI * (1 + Real.log sbar) →
      Real.logb 2 (2 + ((anchoredLatticeSquare (N * (M * (a * r)))).card : ℝ)) ≤
        CV * (1 + Real.log sbar) →
      ∀ {ν C8 C16 CB : ℝ} (hν : 1 ≤ ν) (hC8 : 0 ≤ C8) (hC16 : 0 ≤ C16)
        (hCB : 0 ≤ CB),
      (Real.log sbar) ^ 8 ≤ sbar ^ 4 → ∀ (t : ℝ),
      (∀ q : Fin a × Fin a,
        Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
          D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 8
            ∂law D)) ≤ C8 * sbar⁻¹ ^ 200) →
      (∀ q : Fin a × Fin a,
        Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
          D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 16
            ∂law D)) ≤ C16 * sbar⁻¹ ^ 200) →
      (∀ q : Fin a × Fin a,
        Real.sqrt (∫ aω, ‖(actualNestedAnchoredChangedCellFamily
          D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oldMatrix
            ν (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t q‖ ^ 4
              ∂law D) ≤ CB) →
      (∫ aω, ((actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).residualError
          (s := sbar) (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t) ^ 2
            ∂law D) ≤
        (2304 * CB * (C8 + C16) * (1 + CH)) * sbar⁻¹ ^ 198 := by
  obtain ⟨CH, hCH, hHcap⟩ :=
    exists_actualNestedAnchored_cutoffHeight_root16_log8_bound
      D S E hcross hfinite CI CV hCI hCV
  refine ⟨CH, hCH, ?_⟩
  intro sbar hs oldCut newCut N M a r hN hM ha hr I hI s η hIj hη hsum qj
    hcardI hcardV ν C8 C16 CB hν hC8 hC16 hCB hlogscale t hD8 hD16 hB
  have hs1 : 1 ≤ sbar := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hs
  exact integral_actualNestedAnchoredChangedCell_residualError_sq_le_const_inv_pow_198
    D hfinite I s η oldCut newCut N M a r hN hM ha hr qj hν hs1
    hC8 hC16 hCH hCB hlogscale t hD8 hD16
    (hHcap sbar hs oldCut newCut N M a r hN hM ha hr I hI s η
      hIj hη hsum qj hcardI hcardV) hB


/-- On the native finite-component realization, both H16 and the old-matrix
cap are now supplied by native theorems.  Only the two actual oscillation
rates remain.  The factor `CB * sbar ^ 2` is deliberately visible in the
conclusion: no scale-dependent factor is hidden in an allegedly uniform
constant, and this is not an unconditional `sbar⁻¹ ^ 198` rate. -/
theorem exists_actualNestedAnchoredChangedCell_residualError_sq_le_of_oscillation_caps
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    (CI CV : ℝ) (hCI : 1 ≤ CI) (hCV : 1 ≤ CV)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) {ν sbar : ℝ}
    (hs : Real.exp 1 ≤ sbar) (hν : 1 ≤ ν) (hνs : ν ≤ sbar)
    (t : ℝ) (hts : t ^ 2 = sbar⁻¹)
    (hscale : (oldCut + 1 : ℝ) ≤ L * sbar ^ 2) :
    ∃ CH CB : ℝ, 0 ≤ CH ∧ 0 ≤ CB ∧
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (I.card : ℝ) ≤ CI * (1 + Real.log sbar) →
      Real.logb 2 (2 + ((anchoredLatticeSquare (N * (M * (a * r)))).card : ℝ)) ≤
        CV * (1 + Real.log sbar) →
      ∀ {C8 C16 : ℝ} (hC8 : 0 ≤ C8) (hC16 : 0 ≤ C16),
      (Real.log sbar) ^ 8 ≤ sbar ^ 4 →
      (∀ q : Fin a × Fin a,
        Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily D
          (actualOddFiniteField D E hradius) I s η oldCut newCut N M a r
            hN hM ha hr qj aω).oscillation q ^ 8 ∂law D)) ≤ C8 * sbar⁻¹ ^ 200) →
      (∀ q : Fin a × Fin a,
        Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily D
          (actualOddFiniteField D E hradius) I s η oldCut newCut N M a r
            hN hM ha hr qj aω).oscillation q ^ 16 ∂law D)) ≤ C16 * sbar⁻¹ ^ 200) →
      (∫ aω, ((actualNestedAnchoredChangedCellFamily D
        (actualOddFiniteField D E hradius) I s η oldCut newCut N M a r
          hN hM ha hr qj aω).residualError
            (s := sbar) (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t) ^ 2
              ∂law D) ≤
        (2304 * (CB * sbar ^ 2) * (C8 + C16) * (1 + CH)) * sbar⁻¹ ^ 198 := by
  obtain ⟨CH, hCH, hres⟩ :=
    exists_actualNestedAnchoredChangedCell_residualError_sq_le_const_inv_pow_198_of_oscillation_and_oldMatrix_caps
      D S E hcross (actualOddFiniteField D E hradius) CI CV hCI hCV
  obtain ⟨CB, hCB, hBcap⟩ := exists_actualNestedAnchored_oldMatrix_sqrt_fourth_scale_bound
    D E hradius hcross S L hL oldCut newCut N M a r hN hM ha hr hν hνs t hts hscale
  refine ⟨CH, CB, hCH, hCB, ?_⟩
  intro I hI s η hIj hη hsum qj hcardI hcardV C8 C16 hC8 hC16 hlogscale hD8 hD16
  refine hres sbar hs oldCut newCut N M a r hN hM ha hr I hI s η hIj hη hsum qj
    hcardI hcardV hν hC8 hC16 (mul_nonneg hCB (sq_nonneg sbar)) hlogscale t hD8 hD16 ?_
  intro q
  exact hBcap I s η qj q

end
end SquareIce.ComponentBandBridge.O3CelnewNestedNativeH16.Client
