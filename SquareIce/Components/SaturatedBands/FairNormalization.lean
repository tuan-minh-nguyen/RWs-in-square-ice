/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.SaturatedBands.FairMeanCell
import SquareIce.Components.SaturatedBands.FixedBandNormalization

set_option maxHeartbeats 800000

/-!
# Fair-phase normalized-cell duality and diagonalization

The four-observable orbit is not used as an additional averaging operation.
Complete saturated-band field covariance evaluates the native one-phase blocks
before the genuine two-phase average. Young's inequality is averaged first;
only afterwards do complete-band scalarity and the scalar Young argument give
`ab ≥ 1`. Thus no product of per-phase lower bounds is used.

All coefficients below retain the actual `squareRect` cell, uniform offsets,
joint-cell anchors, environment law and weight. This is a finite normalized
cell theorem, not a changing-scale estimate or a physical-response theorem.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedFairMeanCell

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoReversal.AEPhaseResponse
open TorusLimit

noncomputable section

private lemma fair_e0_norm : ‖(e0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [AEObservableResponse.e0, Fin.sum_univ_two]

private lemma fairPhase_integral_eq_two_sector_average (f : Phase → ℝ) :
    (∫ σ, f σ ∂phaseLaw) = (f 0 + f 1) / 2 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

/-- Nonnegativity of the actual fair-phase quadratic response. -/
theorem fairCentreResponse_quadratic_nonneg {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ fairCentreResponse B hN ν hν P P := by
  have h0 := AEMeanCell.phaseCentreResponse_quadratic_nonneg D.π B 0 hN ν hν P
  have h1 := AEMeanCell.phaseCentreResponse_quadratic_nonneg D.π B 1 hN ν hν P
  simp only [fairCentreResponse, fairPhase_integral_eq_two_sector_average]
  change 0 ≤ (phaseCentreResponse D.π B 0 hN ν hν P P +
    phaseCentreResponse D.π B 1 hN ν hν P P) / 2
  linarith

/-- The literal zero trial bounds the fair pure-flux response. -/
theorem fairCentreResponse_zeroTrial_qq_le {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q : EuclideanSpace ℝ (Fin 2)) :
    fairCentreResponse B hN ν hν (pair 0 q) (pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  let _ := D.probability
  have h0 := AEMeanCell.phaseCentreResponse_zeroTrial_qq_le D.π B 0 hN ν hν q
  have h1 := AEMeanCell.phaseCentreResponse_zeroTrial_qq_le D.π B 1 hN ν hν q
  simp only [fairCentreResponse, fairPhase_integral_eq_two_sector_average]
  change (phaseCentreResponse D.π B 0 hN ν hν (pair 0 q) (pair 0 q) +
    phaseCentreResponse D.π B 1 hN ν hν (pair 0 q) (pair 0 q)) / 2 ≤ _
  linarith

/-- Genuine Young duality after averaging the two physical phases. -/
theorem fairCentreResponse_young {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      fairCentreResponse B hN ν hν P P + fairCentreResponse B hN ν hν Q Q := by
  let _ := D.probability
  have h0 := AEMeanCell.phaseCentreResponse_young D.π B 0 hN ν hν P Q
  have h1 := AEMeanCell.phaseCentreResponse_young D.π B 1 hN ν hν P Q
  simp only [fairCentreResponse, fairPhase_integral_eq_two_sector_average]
  change 2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
    (phaseCentreResponse D.π B 0 hN ν hν P P +
      phaseCentreResponse D.π B 1 hN ν hν P P) / 2 +
    (phaseCentreResponse D.π B 0 hN ν hν Q Q +
      phaseCentreResponse D.π B 1 hN ν hν Q Q) / 2
  linarith

/-- Young duality for the aligned one-axis fair coefficients. -/
theorem one_le_fairCentreResponse_pp00_mul_qq00 {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    1 ≤ fairCentreResponse B hN ν hν (pair e0 0) (pair e0 0) *
      fairCentreResponse B hN ν hν (pair 0 e0) (pair 0 e0) := by
  let P : Datum2 := pair e0 0
  let Q : Datum2 := pair 0 e0
  let a := fairCentreResponse B hN ν hν P P
  let b := fairCentreResponse B hN ν hν Q Q
  have ha : 0 ≤ a := fairCentreResponse_quadratic_nonneg B hN ν hν P
  have hb : 0 ≤ b := fairCentreResponse_quadratic_nonneg B hN ν hν Q
  have hyoung (t : ℝ) : 2 * t ≤ a + t ^ 2 * b := by
    have hy := fairCentreResponse_young B hN ν hν P (t • Q)
    have hleft : 2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) (t • Q)) =
        2 * t := by
      dsimp only [P, Q]
      rw [map_smul, real_inner_smul_right]
      simp [fair_e0_norm]
    have hscale : fairCentreResponse B hN ν hν (t • Q) (t • Q) = t ^ 2 * b := by
      have hlinear_left (R S : Datum2) :
          fairCentreResponse B hN ν hν (t • R) S =
            t * fairCentreResponse B hN ν hν R S := by
        unfold fairCentreResponse centreResponse
        simp_rw [real_inner_smul_left, integral_const_mul]
      have hlinear_right (R S : Datum2) :
          fairCentreResponse B hN ν hν R (t • S) =
            t * fairCentreResponse B hN ν hν R S := by
        unfold fairCentreResponse centreResponse
        simp_rw [map_smul, real_inner_smul_right, integral_const_mul]
      dsimp only [Q, b]
      rw [hlinear_left, hlinear_right]
      ring
    rw [hleft, hscale] at hy
    exact hy
  exact CelisoDuality.one_le_mul_of_nonneg_of_young_family ha hb hyoung

private lemma phase_pp00_eq_phase_pp11 {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    centreResponse D.π (phaseObservable B σ) hN ν hν (pair e0 0) (pair e0 0) =
      centreResponse D.π (phaseObservable B σ) hN ν hν (pair e1 0) (pair e1 0) := by
  have h := congrFun (congrFun
    (normalizedMeanCell_diagonalScalar_of_isSeedSaturated
      B hs hreflect htrans σ hN ν hν).1 1) 1
  simpa [normalizedMeanCellPPBlock, normalizedMeanCellMatrix,
    nativeMeanCellBasis, AEObservableResponse.e0, AEObservableResponse.e1,
    CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] using h.symm

private lemma phase_qq00_eq_phase_qq11 {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    centreResponse D.π (phaseObservable B σ) hN ν hν (pair 0 e0) (pair 0 e0) =
      centreResponse D.π (phaseObservable B σ) hN ν hν (pair 0 e1) (pair 0 e1) := by
  have h := congrFun (congrFun
    (normalizedMeanCell_diagonalScalar_of_isSeedSaturated
      B hs hreflect htrans σ hN ν hν).2 1) 1
  simpa [normalizedMeanCellQQBlock, normalizedMeanCellMatrix,
    nativeMeanCellBasis, AEObservableResponse.e0, AEObservableResponse.e1,
    CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] using h.symm

/-- Complete-band pointwise scalarity removes the extra two-axis average for
`pp`: the fair scalar is the actual fair `00` response. -/
theorem fairCentreResponse_pp00_eq_ppFairScalar {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairCentreResponse B hN ν hν (pair e0 0) (pair e0 0) =
      ppFairScalar B hN ν hν := by
  have h0 := phase_pp00_eq_phase_pp11 B hs hreflect htrans 0 hN ν hν
  have h1 := phase_pp00_eq_phase_pp11 B hs hreflect htrans 1 hN ν hν
  simp only [fairCentreResponse, ppFairScalar, fairPhase_integral_eq_two_sector_average]
  rw [h0, h1]
  ring

/-- Complete-band pointwise scalarity likewise identifies the actual fair `qq`
coefficient with its two-axis trace formula. -/
theorem fairCentreResponse_qq00_eq_qqFairScalar {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairCentreResponse B hN ν hν (pair 0 e0) (pair 0 e0) =
      qqFairScalar B hN ν hν := by
  have h0 := phase_qq00_eq_phase_qq11 B hs hreflect htrans 1 hN ν hν
  have h1 := phase_qq00_eq_phase_qq11 B hs hreflect htrans 0 hN ν hν
  simp only [fairCentreResponse, qqFairScalar, fairPhase_integral_eq_two_sector_average]
  rw [h0, h1]
  ring

/-- The fair product bound is obtained from integrated Young duality, not by
multiplying the two separate per-phase product inequalities. -/
theorem one_le_ppFairScalar_mul_qqFairScalar {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    1 ≤ ppFairScalar B hN ν hν * qqFairScalar B hN ν hν := by
  rw [← fairCentreResponse_pp00_eq_ppFairScalar B hs hreflect htrans hN ν hν,
    ← fairCentreResponse_qq00_eq_qqFairScalar B hs hreflect htrans hN ν hν]
  exact one_le_fairCentreResponse_pp00_mul_qq00 B hN ν hν

/-- The fair pure-potential scalar is strictly positive as well. -/
theorem ppFairScalar_pos {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 < ppFairScalar B hN ν hν := by
  have hp := one_le_ppFairScalar_mul_qqFairScalar B hs hreflect htrans hN ν hν
  have ha := fairCentreResponse_quadratic_nonneg B hN ν hν (pair e0 0)
  rw [fairCentreResponse_pp00_eq_ppFairScalar B hs hreflect htrans hN ν hν] at ha
  by_contra hnot
  have hz : ppFairScalar B hN ν hν = 0 := le_antisymm (not_lt.mp hnot) ha
  rw [hz, zero_mul] at hp
  linarith

/-- The fair inverse pure-flux coefficient. -/
noncomputable def fairSbar {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : ℝ := (qqFairScalar B hN ν hν)⁻¹

/-- The fair duality defect `d = 2*(a*b-1)`. -/
noncomputable def fairDefect {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : ℝ :=
  2 * (ppFairScalar B hN ν hν * qqFairScalar B hN ν hν - 1)

/-- Duality makes the fair defect nonnegative. -/
theorem fairDefect_nonneg {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 ≤ fairDefect B hN ν hν := by
  have h := one_le_ppFairScalar_mul_qqFairScalar B hs hreflect htrans hN ν hν
  unfold fairDefect
  linarith

/-- The fair inverse-flux coefficient is strictly positive. -/
theorem fairSbar_pos {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 < fairSbar B hN ν hν := by
  exact inv_pos.mpr (qqFairScalar_pos B hreflect htrans hN ν hν)

/-- The actual zero trial gives `ν ≤ fairSbar`. -/
theorem nu_le_fairSbar {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    ν ≤ fairSbar B hN ν hν := by
  have hbpos := qqFairScalar_pos B hreflect htrans hN ν hν
  have hb := fairCentreResponse_zeroTrial_qq_le B hN ν hν e0
  rw [fairCentreResponse_qq00_eq_qqFairScalar B hs hreflect htrans hN ν hν] at hb
  have hb' : qqFairScalar B hN ν hν ≤ ν⁻¹ := by simpa [fair_e0_norm] using hb
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb'
  simpa [fairSbar] using hi

/-- The fair potential coefficient has exactly the manuscript's
`sbar*(1+d/2)` normalization. -/
theorem ppFairScalar_eq_fairSbar_mul {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    ppFairScalar B hN ν hν = fairSbar B hN ν hν *
      (1 + fairDefect B hN ν hν / 2) := by
  have hb : qqFairScalar B hN ν hν ≠ 0 :=
    ne_of_gt (qqFairScalar_pos B hreflect htrans hN ν hν)
  unfold fairSbar fairDefect
  field_simp [hb]
  ring

/-- The actual fair-phase matrix in the native potential/flux basis.  There is
no spatial-orbit average in this definition. -/
noncomputable def fairNormalizedMeanCellMatrix {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fun i j => fairCentreResponse B hN ν hν
    (nativeMeanCellBasis i) (nativeMeanCellBasis j)

/-- The native potential block of the actual fair-phase matrix. -/
noncomputable def fairNormalizedMeanCellPPBlock {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fairNormalizedMeanCellMatrix B hN ν hν (Sum.inl i) (Sum.inl j)

/-- The native flux block of the actual fair-phase matrix. -/
noncomputable def fairNormalizedMeanCellQQBlock {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fairNormalizedMeanCellMatrix B hN ν hν (Sum.inr i) (Sum.inr j)

private lemma phase_native_ppEntry {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    centreResponse D.π (phaseObservable B σ) hN ν hν
        (nativeMeanCellBasis (Sum.inl i)) (nativeMeanCellBasis (Sum.inl j)) =
      centreResponse D.π (phaseObservable B σ) hN ν hν
        (nativeMeanCellBasis (Sum.inl 0)) (nativeMeanCellBasis (Sum.inl 0)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  have h := congrFun (congrFun
    (normalizedMeanCell_diagonalScalar_of_isSeedSaturated
      B hs hreflect htrans σ hN ν hν).1 i) j
  simpa [normalizedMeanCellPPBlock, normalizedMeanCellMatrix] using h

private lemma phase_native_qqEntry {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    centreResponse D.π (phaseObservable B σ) hN ν hν
        (nativeMeanCellBasis (Sum.inr i)) (nativeMeanCellBasis (Sum.inr j)) =
      centreResponse D.π (phaseObservable B σ) hN ν hν
        (nativeMeanCellBasis (Sum.inr 0)) (nativeMeanCellBasis (Sum.inr 0)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  have h := congrFun (congrFun
    (normalizedMeanCell_diagonalScalar_of_isSeedSaturated
      B hs hreflect htrans σ hN ν hν).2 i) j
  simpa [normalizedMeanCellQQBlock, normalizedMeanCellMatrix] using h

private lemma fairPPBlock_eq_ppFairScalar {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairNormalizedMeanCellPPBlock B hN ν hν =
      ppFairScalar B hN ν hν • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h00 := fairCentreResponse_pp00_eq_ppFairScalar B hs hreflect htrans hN ν hν
  change fairCentreResponse B hN ν hν (nativeMeanCellBasis (Sum.inl 0))
    (nativeMeanCellBasis (Sum.inl 0)) = ppFairScalar B hN ν hν at h00
  ext i j
  rw [← h00]
  simp only [fairNormalizedMeanCellPPBlock, fairNormalizedMeanCellMatrix,
    fairCentreResponse, Matrix.smul_apply, smul_eq_mul,
    fairPhase_integral_eq_two_sector_average]
  rw [phase_native_ppEntry B hs hreflect htrans 0 hN ν hν i j,
    phase_native_ppEntry B hs hreflect htrans 1 hN ν hν i j]
  ring

private lemma fairQQBlock_eq_qqFairScalar {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairNormalizedMeanCellQQBlock B hN ν hν =
      qqFairScalar B hN ν hν • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h00 := fairCentreResponse_qq00_eq_qqFairScalar B hs hreflect htrans hN ν hν
  change fairCentreResponse B hN ν hν (nativeMeanCellBasis (Sum.inr 0))
    (nativeMeanCellBasis (Sum.inr 0)) = qqFairScalar B hN ν hν at h00
  ext i j
  rw [← h00]
  simp only [fairNormalizedMeanCellQQBlock, fairNormalizedMeanCellMatrix,
    fairCentreResponse, Matrix.smul_apply, smul_eq_mul,
    fairPhase_integral_eq_two_sector_average]
  rw [phase_native_qqEntry B hs hreflect htrans 0 hN ν hν i j,
    phase_native_qqEntry B hs hreflect htrans 1 hN ν hν i j]
  ring

private lemma fairMatrix_pq_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    fairNormalizedMeanCellMatrix B hN ν hν (Sum.inl i) (Sum.inr j) = 0 := by
  have h0 := normalizedMeanCellMatrix_potentialRow_fluxColumn_reverse_eq_zero
    B hrev 0 hN ν hν i j
  have h1 := normalizedMeanCellMatrix_potentialRow_fluxColumn_reverse_eq_zero
    B hrev 1 hN ν hν i j
  simp only [normalizedMeanCellMatrix_apply] at h0 h1
  change centreResponse D.π (phaseObservable B 0) hN ν hν
    (nativeMeanCellBasis (Sum.inl i)) (nativeMeanCellBasis (Sum.inr j)) = 0 at h0
  change centreResponse D.π (phaseObservable B 1) hN ν hν
    (nativeMeanCellBasis (Sum.inl i)) (nativeMeanCellBasis (Sum.inr j)) = 0 at h1
  simp only [fairNormalizedMeanCellMatrix, fairCentreResponse,
    fairPhase_integral_eq_two_sector_average]
  rw [h0, h1]
  ring

private lemma fairMatrix_qp_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    fairNormalizedMeanCellMatrix B hN ν hν (Sum.inr i) (Sum.inl j) = 0 := by
  have h0 := normalizedMeanCellMatrix_fluxRow_potentialColumn_reverse_eq_zero
    B hrev 0 hN ν hν i j
  have h1 := normalizedMeanCellMatrix_fluxRow_potentialColumn_reverse_eq_zero
    B hrev 1 hN ν hν i j
  simp only [normalizedMeanCellMatrix_apply] at h0 h1
  change centreResponse D.π (phaseObservable B 0) hN ν hν
    (nativeMeanCellBasis (Sum.inr i)) (nativeMeanCellBasis (Sum.inl j)) = 0 at h0
  change centreResponse D.π (phaseObservable B 1) hN ν hν
    (nativeMeanCellBasis (Sum.inr i)) (nativeMeanCellBasis (Sum.inl j)) = 0 at h1
  simp only [fairNormalizedMeanCellMatrix, fairCentreResponse,
    fairPhase_integral_eq_two_sector_average]
  rw [h0, h1]
  ring

/-- The actual fair native matrix is exactly the matrix assembled from the
existing fair four-block.  Thus the four-observable orbit is eliminated by the
complete saturated-band evaluation, not renamed or separately postulated. -/
theorem fairNormalizedMeanCellMatrix_eq_fairFourBlock {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairNormalizedMeanCellMatrix B hN ν hν =
      Matrix.fromBlocks (fairFourBlock B hN ν hν).pp (fairFourBlock B hN ν hν).pq
        (fairFourBlock B hN ν hν).qp (fairFourBlock B hN ν hν).qq := by
  rw [fairFourBlock_eq_evaluated B hreflect htrans hrev hN ν hν]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact congrFun (congrFun (fairPPBlock_eq_ppFairScalar
      B hs hreflect htrans hN ν hν) i) j
  · simpa [evaluatedFourBlock] using fairMatrix_pq_zero B hrev hN ν hν i j
  · simpa [evaluatedFourBlock] using fairMatrix_qp_zero B hrev hN ν hν i j
  · exact congrFun (congrFun (fairQQBlock_eq_qqFairScalar
      B hs hreflect htrans hN ν hν) i) j

/-- Full fair normalized-cell evaluation on a genuinely all-odd saturated band.
Every coefficient is an average of the actual one-phase joint-cell responses. -/
theorem fairNormalizedMeanCellMatrix_celiso_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 ≤ fairDefect B hN ν hν ∧
    0 < qqFairScalar B hN ν hν ∧
    ν ≤ fairSbar B hN ν hν ∧
    fairNormalizedMeanCellMatrix B hN ν hν =
      fixedBandCelisoDiagonal (fairSbar B hN ν hν) (fairDefect B hN ν hν) := by
  have hd := fairDefect_nonneg B hs hreflect htrans hN ν hν
  have hb := qqFairScalar_pos B hreflect htrans hN ν hν
  have hsbar := nu_le_fairSbar B hs hreflect htrans hN ν hν
  have ha := ppFairScalar_eq_fairSbar_mul B hreflect htrans hN ν hν
  have hpp : fairNormalizedMeanCellPPBlock B hN ν hν =
      (fairSbar B hN ν hν * (1 + fairDefect B hN ν hν / 2)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [fairPPBlock_eq_ppFairScalar B hs hreflect htrans hN ν hν, ha]
  have hqq : fairNormalizedMeanCellQQBlock B hN ν hν =
      (fairSbar B hN ν hν)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [fairQQBlock_eq_qqFairScalar B hs hreflect htrans hN ν hν]
    unfold fairSbar
    rw [inv_inv]
  refine ⟨hd, hb, hsbar, ?_⟩
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · have h := congrFun (congrFun hpp i) j
    simpa [fixedBandCelisoDiagonal, fairNormalizedMeanCellPPBlock] using h
  · simpa [fixedBandCelisoDiagonal] using fairMatrix_pq_zero B hrev hN ν hν i j
  · simpa [fixedBandCelisoDiagonal] using fairMatrix_qp_zero B hrev hN ν hν i j
  · have h := congrFun (congrFun hqq i) j
    simpa [fixedBandCelisoDiagonal, fairNormalizedMeanCellQQBlock] using h

end
end SquareIce.CelisoDuality.AESaturatedFairMeanCell
