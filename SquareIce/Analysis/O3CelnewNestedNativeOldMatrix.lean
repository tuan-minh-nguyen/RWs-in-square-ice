/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewNestedNativeH16
import SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewNestedNativeOldMatrix

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open CumulativeFairResidual
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.NativeNormalizedCoarseFourth
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

private lemma oldMatrix_norm_four_le_sixtyfour_sum_diag
    {a r : ℕ} {ha : 0 < a} {hr : 0 < r}
    (Z : ChangedCellTileData a r ha hr) (q : Fin a × Fin a)
    {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    ‖Z.oldMatrix ν hν t q‖ ^ 4 ≤
      64 * ∑ i : Fin 4, (Z.oldMatrix ν hν t q i i) ^ 4 := by
  let B := Z.oldMatrix ν hν t q
  have hB : B.PosSemidef := Z.oldMatrix_posSemidef ν hν t q
  have hdiag (i : Fin 4) : 0 ≤ B i i := hB.diag_nonneg
  have hpow := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 4)))
    (f := fun i => B i i) (fun i _hi => hdiag i) 3
  norm_num at hpow
  calc
    ‖B‖ ^ 4 ≤ B.trace ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (posSemidef_l2_norm_le_trace hB) 4
    _ = (∑ i : Fin 4, B i i) ^ 4 := by rfl
    _ ≤ 64 * ∑ i : Fin 4, (B i i) ^ 4 := by
      simpa using hpow

/-!
# Native old-matrix fourth moments on nested changed cells

Positive-semidefinite trace control and three measure-preserving nested tile
transports identify the actual old matrix with four normalized unit responses.
The corrected-coherent fourth moment is then averaged over both phases.
-/

/-- The exact nested old-matrix fourth moment is bounded by the native
corrected-coherent normalized unit-response moment. -/
theorem exists_actualNestedAnchored_oldMatrix_norm_four_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) {ν sbar : ℝ}
    (hν : 1 ≤ ν) (hνs : ν ≤ sbar) (t : ℝ) (hts : t ^ 2 = sbar⁻¹)
    (hscale : (oldCut + 1 : ℝ) ≤ L * sbar ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ) (qj : (Fin N × Fin N) × (Fin M × Fin M))
      (q : Fin a × Fin a),
      (∫ aω, ‖(actualNestedAnchoredChangedCellFamily D
        (actualOddFiniteField D E hradius) I s η oldCut newCut N M a r
          hN hM ha hr qj aω).oldMatrix ν (by linarith) t q‖ ^ 4 ∂law D) ≤
        256 * ((648 + 32768 * C * L ^ 4) * sbar ^ 4) := by
  let hfinite := actualOddFiniteField D E hradius
  let hν0 : 0 < ν := by linarith
  let U := smallSquare r hr
  let G := cumulativeAugmentedFaceField D hfinite oldCut
  obtain ⟨C0, hC0, h0⟩ := coherent_native_normalizedCellQuadratic_fourth_uniform_unit_bound
    D E hradius hcross S L hL oldCut 0 U 0 0 ν sbar hν hνs t hts hscale
  obtain ⟨C1, hC1, h1⟩ := coherent_native_normalizedCellQuadratic_fourth_uniform_unit_bound
    D E hradius hcross S L hL oldCut 1 U 0 0 ν sbar hν hνs t hts hscale
  let C := max C0 C1
  have hC : 0 < C := hC0.trans_le (le_max_left _ _)
  have hcoef0 : (648 + 32768 * C0 * L ^ 4) * sbar ^ 4 ≤
      (648 + 32768 * C * L ^ 4) * sbar ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ sbar ^ 4)
    have hle : C0 ≤ C := le_max_left _ _
    have hΔ : 0 ≤ 32768 * (C - C0) * L ^ 4 := by positivity
    nlinarith
  have hcoef1 : (648 + 32768 * C1 * L ^ 4) * sbar ^ 4 ≤
      (648 + 32768 * C * L ^ 4) * sbar ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ sbar ^ 4)
    have hle : C1 ≤ C := le_max_right _ _
    have hΔ : 0 ≤ 32768 * (C - C1) * L ^ 4 := by positivity
    nlinarith
  let K : ℝ := (648 + 32768 * C * L ^ 4) * sbar ^ 4
  have hQ (σ : Phase) (Q : Datum2) (hQ : ‖Q‖ = 1) :
      (∫ ω, cumulativeCellObservable D hfinite oldCut σ U 0
        (normalizedUnitCellQuadratic U ν hν0 t Q) 0 ω ^ 4 ∂D.π) ≤ K := by
    have hphase : ∀ τ : Phase, τ = 0 ∨ τ = 1 := by decide
    rcases hphase σ with hσ | hσ
    · rw [hσ]
      exact (h0 Q hQ).trans hcoef0
    · rw [hσ]
      exact (h1 Q hQ).trans hcoef1
  have hfixed (σ : Phase) (i : Fin 4) :
      (∫ ω, (normalizedCellMatrix4 U
        (anchoredAugmentedCellFaceData G U (ω, σ)) ν hν0 t i i) ^ 4 ∂D.π) ≤ K := by
    have hb := hQ σ (datum2Basis (finSumFinEquiv.symm i)) (datum2Basis.norm_eq_one _)
    simpa only [cumulativeCellObservable, normalizedUnitCellQuadratic,
      normalizedCellMatrix4, datum2OperatorMatrix4, anchoredAugmentedCellFaceData,
      K, hfinite, G] using hb
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite oldCut
  have hanch (i : Fin 4) :
      (∫ aω, (normalizedCellMatrix4 U
        (anchoredAugmentedCellFaceData G U aω) ν hν0 t i i) ^ 4 ∂law D) ≤ K := by
    let Φ : (Rect.Face U → ℝ) → ℝ := fun g =>
      (normalizedCellMatrix4 U g ν hν0 t i i) ^ 4
    have hi : Integrable (fun aω => Φ (anchoredAugmentedCellFaceData G U aω)) (law D) :=
      integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U Φ
    change (∫ aω, Φ (anchoredAugmentedCellFaceData G U aω) ∂law D) ≤ K
    rw [integral_prod_symm _ hi]
    calc
      _ ≤ ∫ _σ : Phase, K ∂phaseLaw := by
        exact integral_mono hi.integral_prod_right (integrable_const K) (hfixed · i)
      _ = K := by simp
  refine ⟨C, hC, ?_⟩
  intro I s η qj q
  have htransport (Φ : (Rect.Face U → ℝ) → ℝ) :
      (∫ aω, Φ ((actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).oldTile q) ∂law D) =
      ∫ aω, Φ (anchoredAugmentedCellFaceData G U aω) ∂law D := by
    change (∫ aω, Φ (restrictTileFace a r ha hr q
      (restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) qj.2
        (restrictTileFace N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) qj.1
          (anchoredAugmentedCellFaceData G
            (largeSquare N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr))) aω))))
      ∂law D) = _
    rw [integral_restrictTileFace_anchoredAugmentedCellFaceData
      D N (M * (a * r)) hN (Nat.mul_pos hM (Nat.mul_pos ha hr)) G
      (fun g => Φ (restrictTileFace a r ha hr q
        (restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) qj.2 g))) qj.1]
    rw [integral_restrictTileFace_anchoredAugmentedCellFaceData
      D M (a * r) hM (Nat.mul_pos ha hr) G
      (fun g => Φ (restrictTileFace a r ha hr q g)) qj.2]
    exact integral_restrictTileFace_anchoredAugmentedCellFaceData
      D a r ha hr G Φ q
  have hdiag (i : Fin 4) :
      (∫ aω, ((actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).oldMatrix ν hν0 t q i i) ^ 4
          ∂law D) ≤ K := by
    change (∫ aω, (normalizedCellMatrix4 U
      ((actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).oldTile q) ν hν0 t i i) ^ 4
          ∂law D) ≤ K
    rw [htransport (fun g => (normalizedCellMatrix4 U g ν hν0 t i i) ^ 4)]
    exact hanch i
  let Z := fun aω => actualNestedAnchoredChangedCellFamily D hfinite I s η
    oldCut newCut N M a r hN hM ha hr qj aω
  have hInt (Φ : ChangedCellTileData a r ha hr → ℝ) :
      Integrable (fun aω => Φ (Z aω)) (law D) :=
    integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj Φ
  have hpoint (aω : Ω) : ‖(Z aω).oldMatrix ν hν0 t q‖ ^ 4 ≤
      64 * ∑ i : Fin 4, ((Z aω).oldMatrix ν hν0 t q i i) ^ 4 :=
    oldMatrix_norm_four_le_sixtyfour_sum_diag (Z aω) q hν0 t
  calc
    (∫ aω, ‖(Z aω).oldMatrix ν hν0 t q‖ ^ 4 ∂law D) ≤
        ∫ aω, 64 * ∑ i : Fin 4, ((Z aω).oldMatrix ν hν0 t q i i) ^ 4 ∂law D := by
      apply integral_mono (hInt (fun A => ‖A.oldMatrix ν hν0 t q‖ ^ 4))
        (hInt (fun A => 64 * ∑ i : Fin 4, (A.oldMatrix ν hν0 t q i i) ^ 4)) hpoint
    _ = 64 * ∑ i : Fin 4, ∫ aω, ((Z aω).oldMatrix ν hν0 t q i i) ^ 4 ∂law D := by
      rw [integral_const_mul, integral_finsetSum Finset.univ]
      intro i _hi
      exact hInt (fun A => (A.oldMatrix ν hν0 t q i i) ^ 4)
    _ ≤ 64 * ∑ _i : Fin 4, K := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 64)
      exact Finset.sum_le_sum fun i _hi => hdiag i
    _ = 256 * K := by dsimp [K]; simp; ring


/-- Square-root old-matrix cap in the exact form consumed by residual scale
absorption.  The `sbar ^ 2` normalization remains explicit in the right side;
it is not silently included in a scale-free constant. -/
theorem exists_actualNestedAnchored_oldMatrix_sqrt_fourth_scale_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) {ν sbar : ℝ}
    (hν : 1 ≤ ν) (hνs : ν ≤ sbar) (t : ℝ) (hts : t ^ 2 = sbar⁻¹)
    (hscale : (oldCut + 1 : ℝ) ≤ L * sbar ^ 2) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ) (qj : (Fin N × Fin N) × (Fin M × Fin M))
      (q : Fin a × Fin a),
      Real.sqrt (∫ aω, ‖(actualNestedAnchoredChangedCellFamily D
        (actualOddFiniteField D E hradius) I s η oldCut newCut N M a r
          hN hM ha hr qj aω).oldMatrix ν (by linarith) t q‖ ^ 4 ∂law D) ≤
        CB * sbar ^ 2 := by
  obtain ⟨C, hC, hraw⟩ := exists_actualNestedAnchored_oldMatrix_norm_four_bound
    D E hradius hcross S L hL oldCut newCut N M a r hN hM ha hr hν hνs t hts hscale
  let K : ℝ := 648 + 32768 * C * L ^ 4
  let CB : ℝ := 16 * Real.sqrt K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCB : 0 ≤ CB := by dsimp [CB]; positivity
  refine ⟨CB, hCB, ?_⟩
  intro I s η qj q
  have hr := hraw I s η qj q
  have hid : 256 * (K * sbar ^ 4) = (CB * sbar ^ 2) ^ 2 := by
    dsimp [CB]
    rw [mul_pow, mul_pow, Real.sq_sqrt hK]
    dsimp [K]
    ring
  have hs := Real.sqrt_le_sqrt hr
  rw [show 256 * ((648 + 32768 * C * L ^ 4) * sbar ^ 4) =
      256 * (K * sbar ^ 4) by rfl, hid,
    Real.sqrt_sq (mul_nonneg hCB (sq_nonneg sbar))] at hs
  exact hs

end
end SquareIce.ComponentBandBridge.O3CelnewNestedNativeOldMatrix
