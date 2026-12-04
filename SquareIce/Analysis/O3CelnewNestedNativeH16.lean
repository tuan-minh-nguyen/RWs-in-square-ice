/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewResidualScaleAbsorption

/-!
# A native sixteenth-height logarithmic cap on nested changed cells

The native fair-phase maximum moment at order eight is instantiated directly.
It gives a fourth-root sixteenth-moment bound of logarithmic order six; the
weaker order-eight cap consumed by residual scale absorption follows without
using the height tail or treating a finite-moment assumption as a decay rate.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewNestedNativeH16

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewResidualMoments
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.Client
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A fourth-root comparison written with the two iterated square roots used
by the changed-cell residual interface. -/
private lemma sqrt_sqrt_le_of_le_pow_four_nestedH16 {x y : ℝ}
    (hy : 0 ≤ y) (hxy : x ≤ y ^ 4) :
    Real.sqrt (Real.sqrt x) ≤ y := by
  have h := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxy)
  have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
  rw [hy4, Real.sqrt_sq (sq_nonneg y), Real.sqrt_sq hy] at h
  exact h

/-- Exact native logarithmic cap for the fourth root of every nested
sixteenth cutoff-height moment.  The constant is uniform in the cutoffs,
nested cell, phase sample and admissible regularization data.  The two scale
controls are the same band-count and region-log controls used by the native
regularized-maximum theorem. -/
theorem exists_actualNestedAnchored_cutoffHeight_root16_log8_bound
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
      Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ 16
          ∂law D)) ≤ CH * (Real.log sbar) ^ 8 := by
  obtain ⟨A, B, hA, hB, hmom⟩ :=
    exists_phaseRegularizedHeight_pow_two_mul_bound D S E hcross hfinite
  let C : ℝ := (1 + 2 * A) * (B * CI) ^ 2 * (9 + CV) ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨64 * C, by positivity, ?_⟩
  intro sbar hs oldCut newCut N M a r hN hM ha hr I hI s η hIj hη hsum qj hcardI hcardV
  have hs0 : 0 < sbar := (Real.exp_pos 1).trans_le hs
  have hL : 1 ≤ Real.log sbar := (Real.le_log_iff_exp_le hs0).2 hs
  let u : ℝ := 1 + Real.log sbar
  let Q : ℝ := (8 : ℝ) + 1 + Real.logb 2
    (2 + ((anchoredLatticeSquare (N * (M * (a * r)))).card : ℝ))
  let V := anchoredLatticeSquare (N * (M * (a * r)))
  have hV : V.Nonempty := anchoredLatticeSquare_nonempty
    (Nat.mul_pos hN (Nat.mul_pos hM (Nat.mul_pos ha hr)))
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have huL : u ≤ 2 * Real.log sbar := by dsimp [u]; linarith
  have hlogb0 : 0 ≤ Real.logb 2 (2 + (V.card : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    have hc : 1 ≤ V.card := Finset.card_pos.mpr hV
    exact_mod_cast (by omega : 1 ≤ 2 + V.card)
  have hQ0 : 0 ≤ Q := by dsimp [Q, V]; positivity
  have hQ : Q ≤ (9 + CV) * u := by
    have h9 : (9 : ℝ) ≤ 9 * u := by nlinarith
    have hcv : 0 ≤ CV * u := by positivity
    dsimp [Q, V]
    change 8 + 1 + Real.logb 2 (2 + ((anchoredLatticeSquare
      (N * (M * (a * r)))).card : ℝ)) ≤ (9 + CV) * u
    have hv := hcardV
    change Real.logb 2 (2 + ((anchoredLatticeSquare
      (N * (M * (a * r)))).card : ℝ)) ≤ CV * u at hv
    nlinarith
  have hcard : B * (I.card : ℝ) ≤ B * (CI * u) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith : (0 : ℝ) ≤ B)
    exact hcardI
  have hcardpow : (B * (I.card : ℝ)) ^ 8 ≤ (B * (CI * u)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hcard 8
  have hQpow : Q ^ 16 ≤ ((9 + CV) * u) ^ 16 :=
    pow_le_pow_left₀ hQ0 hQ 16
  have hdom : (∫ aω, (actualNestedAnchoredChangedCellFamily D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ 16 ∂law D) ≤
      ∫ aω, anchoredPhaseRegularizedHeight D hfinite I s η N M a r
        hN hM ha hr aω ^ 16 ∂law D := by
    apply integral_mono
    · exact integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj (fun Z => Z.cutoffHeight ^ (2 * 8))
    · exact (integrable_phaseRegularizedHeight_pow D hfinite I s η V hV
        (2 * 8)).comp_fst phaseLaw
    · intro aω
      exact actualNestedAnchored_cutoffHeight_pow_le D hfinite I s η
        oldCut newCut N M a r hN hM ha hr (2 * 8) aω qj
  have hm := hmom 8 (by norm_num) I hI s η hIj hη hsum V hV
  have hraw := hdom.trans hm
  have hfactor : 2 * A ≤ (1 + 2 * A) ^ 4 := by
    have hbase : (1 : ℝ) ≤ 1 + 2 * A := by linarith
    have hp := pow_le_pow_right₀ hbase (by norm_num : 1 ≤ 4)
    have hp' : 1 + 2 * A ≤ (1 + 2 * A) ^ 4 := by simpa only [pow_one] using hp
    exact (by linarith : 2 * A ≤ 1 + 2 * A).trans hp'
  have hCfactor : 2 * A * (B * CI) ^ 8 * (9 + CV) ^ 16 ≤ C ^ 4 := by
    calc
      _ ≤ (1 + 2 * A) ^ 4 * (B * CI) ^ 8 * (9 + CV) ^ 16 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfactor (by positivity : (0 : ℝ) ≤ (B * CI) ^ 8))
          (by positivity)
      _ = C ^ 4 := by dsimp [C]; ring
  have hfour : (∫ aω, (actualNestedAnchoredChangedCellFamily D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ 16 ∂law D) ≤
      ((64 * C) * (Real.log sbar) ^ 8) ^ 4 := by
    calc
      _ ≤ 2 * A * (B * (I.card : ℝ)) ^ 8 * Q ^ 16 := hraw
      _ ≤ 2 * A * (B * (CI * u)) ^ 8 * ((9 + CV) * u) ^ 16 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hcardpow (by positivity)) hQpow
          (by positivity) (by positivity)
      _ = 2 * A * (B * CI) ^ 8 * (9 + CV) ^ 16 * u ^ 24 := by ring
      _ ≤ C ^ 4 * u ^ 24 := mul_le_mul_of_nonneg_right hCfactor (by positivity)
      _ ≤ C ^ 4 * (2 * Real.log sbar) ^ 24 := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC 4)
        exact pow_le_pow_left₀ (by linarith) huL 24
      _ = C ^ 4 * 2 ^ 24 * (Real.log sbar) ^ 24 := by ring
      _ ≤ C ^ 4 * 2 ^ 24 * (Real.log sbar) ^ 32 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_right₀ hL (by norm_num : 24 ≤ 32)
      _ = ((64 * C) * (Real.log sbar) ^ 8) ^ 4 := by ring
  exact sqrt_sqrt_le_of_le_pow_four_nestedH16 (by positivity) hfour

end
end SquareIce.ComponentBandBridge.O3CelnewNestedNativeH16
