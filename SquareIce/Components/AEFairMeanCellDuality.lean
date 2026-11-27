/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairMeanCell
import SquareIce.Components.AEMeanCellDuality

/-!
# Fair-phase and two-axis mean-cell duality

The one-phase mean Young inequality is averaged over the two checkerboard
phases before its dual datum is scaled.  Thus the product bounds below are
proved for the actual fair response, rather than inferred by multiplying a
collection of phase-wise product bounds.  A second application, summed over
the two native axes, gives the product bound for the two-axis half-trace
coefficients `ppFairScalar` and `qqFairScalar`.

All response quantities retain the original square cells, origin anchors,
uniform offsets, joint-cell data, physical weight, and phase law.  No spatial
symmetry, four-observable orbit, or scalarity premise is used.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEFairMeanCellDuality

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose
open SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoReversal.AEPhaseResponse
open TorusLimit

noncomputable section

private lemma phase_integral_eq_two_sector_average (f : Phase → ℝ) :
    (∫ σ, f σ ∂phaseLaw) = (f 0 + f 1) / 2 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

private lemma observable_e0_norm :
    ‖(AEObservableResponse.e0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [AEObservableResponse.e0]

private lemma observable_e1_norm :
    ‖(AEObservableResponse.e1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [AEObservableResponse.e1]

private lemma fairCentreResponse_phase_average {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    fairCentreResponse B hN ν hν P Q =
      (phaseCentreResponse D.π B 0 hN ν hν P Q +
        phaseCentreResponse D.π B 1 hN ν hν P Q) / 2 := by
  unfold fairCentreResponse
  exact phase_integral_eq_two_sector_average _

/-- Nonnegativity of the actual fair-phase quadratic response. -/
theorem fairCentreResponse_quadratic_nonneg {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ fairCentreResponse B hN ν hν P P := by
  have h0 := AEMeanCell.phaseCentreResponse_quadratic_nonneg D.π B 0 hN ν hν P
  have h1 := AEMeanCell.phaseCentreResponse_quadratic_nonneg D.π B 1 hN ν hν P
  simp only [fairCentreResponse_phase_average]
  linarith

/-- The mean inverse Young inequality after fair checkerboard-phase
integration.  The proof averages Young before any scaling or multiplication. -/
theorem fairCentreResponse_young {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      fairCentreResponse B hN ν hν P P +
        fairCentreResponse B hN ν hν Q Q := by
  let _ := D.probability
  have h0 := AEMeanCell.phaseCentreResponse_young D.π B 0 hN ν hν P Q
  have h1 := AEMeanCell.phaseCentreResponse_young D.π B 1 hN ν hν P Q
  simp only [fairCentreResponse_phase_average]
  linarith

/-- Left scalar linearity of the actual fair response. -/
theorem fairCentreResponse_smul_left {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (R S : Datum2) :
    fairCentreResponse B hN ν hν (t • R) S =
      t * fairCentreResponse B hN ν hν R S := by
  unfold fairCentreResponse centreResponse
  simp_rw [real_inner_smul_left, integral_const_mul]

/-- Right scalar linearity of the actual fair response. -/
theorem fairCentreResponse_smul_right {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (R S : Datum2) :
    fairCentreResponse B hN ν hν R (t • S) =
      t * fairCentreResponse B hN ν hν R S := by
  unfold fairCentreResponse centreResponse
  simp_rw [map_smul, real_inner_smul_right, integral_const_mul]

/-- Scaling the flux datum in the fair Young family gives the aligned native
`00` product bound. -/
theorem one_le_fairCentreResponse_pp00_mul_qq00
    {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    1 ≤ fairCentreResponse B hN ν hν
        (pair CelisoTranspose.SquareOrbit.e0 0)
        (pair CelisoTranspose.SquareOrbit.e0 0) *
      fairCentreResponse B hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0)
        (pair 0 CelisoTranspose.SquareOrbit.e0) := by
  let P : Datum2 := pair CelisoTranspose.SquareOrbit.e0 0
  let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
  let a := fairCentreResponse B hN ν hν P P
  let b := fairCentreResponse B hN ν hν Q Q
  have ha : 0 ≤ a := fairCentreResponse_quadratic_nonneg B hN ν hν P
  have hb : 0 ≤ b := fairCentreResponse_quadratic_nonneg B hN ν hν Q
  have hyoung (t : ℝ) : 2 * t ≤ a + t ^ 2 * b := by
    have hy := fairCentreResponse_young B hN ν hν P (t • Q)
    have hleft : 2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) (t • Q)) =
        2 * t := by
      change 2 * inner ℝ (pair CelisoTranspose.SquareOrbit.e0
        (0 : EuclideanSpace ℝ (Fin 2)))
        (exchange (EuclideanSpace ℝ (Fin 2))
          (t • pair 0 CelisoTranspose.SquareOrbit.e0)) = 2 * t
      rw [map_smul, real_inner_smul_right]
      simp
    have hscale : fairCentreResponse B hN ν hν (t • Q) (t • Q) = t ^ 2 * b := by
      dsimp only [b]
      rw [fairCentreResponse_smul_left, fairCentreResponse_smul_right]
      ring
    rw [hleft, hscale] at hy
    exact hy
  exact CelisoDuality.one_le_mul_of_nonneg_of_young_family ha hb hyoung

/-- Strict positivity of the fair aligned pure-flux response, obtained from
fair duality without spatial symmetry assumptions. -/
theorem fairCentreResponse_qq00_pos {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    0 < fairCentreResponse B hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0)
      (pair 0 CelisoTranspose.SquareOrbit.e0) := by
  let P : Datum2 := pair CelisoTranspose.SquareOrbit.e0 0
  let Q : Datum2 := pair 0 CelisoTranspose.SquareOrbit.e0
  have hp := one_le_fairCentreResponse_pp00_mul_qq00 B hN ν hν
  have hb := fairCentreResponse_quadratic_nonneg B hN ν hν Q
  change 1 ≤ fairCentreResponse B hN ν hν P P *
    fairCentreResponse B hN ν hν Q Q at hp
  change 0 ≤ fairCentreResponse B hN ν hν Q Q at hb
  by_contra hnot
  have hz : fairCentreResponse B hN ν hν Q Q = 0 :=
    le_antisymm (not_lt.mp hnot) hb
  rw [hz, mul_zero] at hp
  linarith

/-- The literal zero trial survives fair-phase integration. -/
theorem fairCentreResponse_zeroTrial_qq_le {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q : EuclideanSpace ℝ (Fin 2)) :
    fairCentreResponse B hN ν hν (pair 0 q) (pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  let _ := D.probability
  have h0 := AEMeanCell.phaseCentreResponse_zeroTrial_qq_le D.π B 0 hN ν hν q
  have h1 := AEMeanCell.phaseCentreResponse_zeroTrial_qq_le D.π B 1 hN ν hν q
  simp only [fairCentreResponse_phase_average]
  have hc : 0 ≤ ν⁻¹ * ‖q‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _)
  linarith

/-- Fair zero-trial/duality normalization for the aligned inverse flux. -/
theorem nu_le_fairCentreResponse_qq00_inv {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    ν ≤ (fairCentreResponse B hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0)
      (pair 0 CelisoTranspose.SquareOrbit.e0))⁻¹ := by
  have hbpos := fairCentreResponse_qq00_pos B hN ν hν
  have hb := fairCentreResponse_zeroTrial_qq_le B hN ν hν
    CelisoTranspose.SquareOrbit.e0
  have hb' : fairCentreResponse B hN ν hν
      (pair 0 CelisoTranspose.SquareOrbit.e0)
      (pair 0 CelisoTranspose.SquareOrbit.e0) ≤ ν⁻¹ := by
    simpa using hb
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb'
  simpa using hi

/-- Summing two scaled fair Young inequalities, one for each native axis,
proves the product bound for the actual two-axis half-trace coefficients. -/
theorem one_le_ppFairScalar_mul_qqFairScalar {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    1 ≤ ppFairScalar B hN ν hν * qqFairScalar B hN ν hν := by
  let a0 := fairCentreResponse B hN ν hν (pair e0 0) (pair e0 0)
  let a1 := fairCentreResponse B hN ν hν (pair e1 0) (pair e1 0)
  let b0 := fairCentreResponse B hN ν hν (pair 0 e0) (pair 0 e0)
  let b1 := fairCentreResponse B hN ν hν (pair 0 e1) (pair 0 e1)
  have ha0 : 0 ≤ a0 := fairCentreResponse_quadratic_nonneg B hN ν hν _
  have ha1 : 0 ≤ a1 := fairCentreResponse_quadratic_nonneg B hN ν hν _
  have hb0 : 0 ≤ b0 := fairCentreResponse_quadratic_nonneg B hN ν hν _
  have hb1 : 0 ≤ b1 := fairCentreResponse_quadratic_nonneg B hN ν hν _
  have ha : 0 ≤ ppFairScalar B hN ν hν := by
    dsimp only [ppFairScalar]
    change 0 ≤ (a0 + a1) / 2
    linarith
  have hb : 0 ≤ qqFairScalar B hN ν hν := by
    dsimp only [qqFairScalar]
    change 0 ≤ (b0 + b1) / 2
    linarith
  have hyoung (t : ℝ) : 2 * t ≤
      ppFairScalar B hN ν hν + t ^ 2 * qqFairScalar B hN ν hν := by
    have hy0 := fairCentreResponse_young B hN ν hν
      (pair e0 0) (t • pair 0 e0)
    have hy1 := fairCentreResponse_young B hN ν hν
      (pair e1 0) (t • pair 0 e1)
    have hscale0 : fairCentreResponse B hN ν hν
        (t • pair 0 e0) (t • pair 0 e0) = t ^ 2 * b0 := by
      dsimp only [b0]
      rw [fairCentreResponse_smul_left, fairCentreResponse_smul_right]
      ring
    have hscale1 : fairCentreResponse B hN ν hν
        (t • pair 0 e1) (t • pair 0 e1) = t ^ 2 * b1 := by
      dsimp only [b1]
      rw [fairCentreResponse_smul_left, fairCentreResponse_smul_right]
      ring
    have hleft0 : 2 * inner ℝ (pair e0 (0 : EuclideanSpace ℝ (Fin 2)))
        (exchange (EuclideanSpace ℝ (Fin 2)) (t • pair 0 e0)) = 2 * t := by
      rw [map_smul, real_inner_smul_right]
      simp [observable_e0_norm]
    have hleft1 : 2 * inner ℝ (pair e1 (0 : EuclideanSpace ℝ (Fin 2)))
        (exchange (EuclideanSpace ℝ (Fin 2)) (t • pair 0 e1)) = 2 * t := by
      rw [map_smul, real_inner_smul_right]
      simp [observable_e1_norm]
    rw [hleft0, hscale0] at hy0
    rw [hleft1, hscale1] at hy1
    change 2 * t ≤ (a0 + a1) / 2 + t ^ 2 * ((b0 + b1) / 2)
    change 2 * t ≤ a0 + t ^ 2 * b0 at hy0
    change 2 * t ≤ a1 + t ^ 2 * b1 at hy1
    nlinarith
  exact CelisoDuality.one_le_mul_of_nonneg_of_young_family ha hb hyoung

/-- Both two-axis half-trace coefficients are strictly positive, without any
reflection, transposition, reversal, or orbit-scalarity input. -/
theorem ppFairScalar_pos_of_duality {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : 0 < ppFairScalar B hN ν hν := by
  have hp := one_le_ppFairScalar_mul_qqFairScalar B hN ν hν
  by_contra hnot
  have ha : 0 ≤ ppFairScalar B hN ν hν := by
    unfold ppFairScalar
    have h0 := fairCentreResponse_quadratic_nonneg B hN ν hν (pair e0 0)
    have h1 := fairCentreResponse_quadratic_nonneg B hN ν hν (pair e1 0)
    linarith
  have hz : ppFairScalar B hN ν hν = 0 := le_antisymm (not_lt.mp hnot) ha
  rw [hz, zero_mul] at hp
  linarith

/-- The fair two-axis pure-flux half trace is strictly positive by duality. -/
theorem qqFairScalar_pos_of_duality {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : 0 < qqFairScalar B hN ν hν := by
  have hp := one_le_ppFairScalar_mul_qqFairScalar B hN ν hν
  have hb : 0 ≤ qqFairScalar B hN ν hν := by
    unfold qqFairScalar
    have h0 := fairCentreResponse_quadratic_nonneg B hN ν hν (pair 0 e0)
    have h1 := fairCentreResponse_quadratic_nonneg B hN ν hν (pair 0 e1)
    linarith
  by_contra hnot
  have hz : qqFairScalar B hN ν hν = 0 := le_antisymm (not_lt.mp hnot) hb
  rw [hz, mul_zero] at hp
  linarith

/-- The zero trial bounds the fair pure-flux two-axis half trace by `ν⁻¹`. -/
theorem qqFairScalar_zeroTrial_le {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    qqFairScalar B hN ν hν ≤ ν⁻¹ := by
  have h0 := fairCentreResponse_zeroTrial_qq_le B hN ν hν e0
  have h1 := fairCentreResponse_zeroTrial_qq_le B hN ν hν e1
  have h0' : fairCentreResponse B hN ν hν (pair 0 e0) (pair 0 e0) ≤ ν⁻¹ := by
    simpa [observable_e0_norm] using h0
  have h1' : fairCentreResponse B hN ν hν (pair 0 e1) (pair 0 e1) ≤ ν⁻¹ := by
    simpa [observable_e1_norm] using h1
  unfold qqFairScalar
  linarith

/-- The manuscript's `ν ≤ sbar` bound for the fair two-axis inverse-flux
coefficient, directly from the actual zero trial. -/
theorem nu_le_qqFairScalar_inv {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : ν ≤ (qqFairScalar B hN ν hν)⁻¹ := by
  have hbpos := qqFairScalar_pos_of_duality B hN ν hν
  have hb := qqFairScalar_zeroTrial_le B hN ν hν
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb
  simpa using hi

end
end SquareIce.CelisoDuality.AEFairMeanCellDuality
