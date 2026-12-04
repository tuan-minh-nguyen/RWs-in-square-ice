/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellChangedL2Moments
import SquareIce.Analysis.O3CelnewNestedNativeMomentsClient

/-!
# Scale absorption for the exact changed-cell residual moment

The accepted joint-moment majorant retains the products of oscillation,
cutoff-height and old-matrix moments.  This file gives its exact numerical
`CE * s⁻¹ ^ 198` absorption under explicit root-moment caps, and then applies
it to the literal nested native cells.  The caps are hypotheses on actual
statistics, not assertions of `celsmall` or of a good-event probability.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewResidualScaleAbsorption

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.Client
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Moments
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2
open SquareIce.ComponentBandBridge.O3CelnewResidualMoments
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- The joint residual cap is below the exact second-moment input of the
simultaneous good-event theorem when the fourth roots of the oscillation
moments decay at order `s⁻¹ ^ 200`.  The old-matrix factor remains a product:
it is not replaced by a standalone rough fourth-moment cap. -/
theorem changedCellTileMomentBound_le_const_inv_pow_198
    {ν s C8 C16 CH CB ID8 ID16 IH16 IB4 : ℝ}
    (hν : 1 ≤ ν) (hs : 1 ≤ s)
    (hC8 : 0 ≤ C8) (hC16 : 0 ≤ C16) (hCH : 0 ≤ CH) (hCB : 0 ≤ CB)
    (hlogscale : (Real.log s) ^ 8 ≤ s ^ 4)
    (hD8 : Real.sqrt (Real.sqrt ID8) ≤ C8 * s⁻¹ ^ 200)
    (hD16 : Real.sqrt (Real.sqrt ID16) ≤ C16 * s⁻¹ ^ 200)
    (hH : Real.sqrt (Real.sqrt IH16) ≤ CH * (Real.log s) ^ 8)
    (hB : Real.sqrt IB4 ≤ CB) :
    changedCellTileMomentBound ν s ID8 ID16 IH16 IB4 ≤
      (2304 * CB * (C8 + C16) * (1 + CH)) * s⁻¹ ^ 198 := by
  let D8 := Real.sqrt (Real.sqrt ID8)
  let D16 := Real.sqrt (Real.sqrt ID16)
  let J := Real.sqrt (Real.sqrt IH16)
  let K := Real.sqrt IB4
  have hs0 : 0 < s := by linarith
  have hν0 : 0 < ν := by linarith
  have hν2 : 1 ≤ ν ^ 2 := one_le_pow₀ hν
  have hν4 : 1 ≤ ν ^ 4 := one_le_pow₀ hν
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs
  have hsmall : s⁻¹ ^ 200 ≤ s⁻¹ ^ 198 := by
    apply pow_le_pow_of_le_one (inv_nonneg.mpr hs0.le) ((inv_le_one₀ hs0).mpr hs)
    omega
  have hJscale : J / s ^ 4 ≤ CH := by
    calc
      J / s ^ 4 ≤ (CH * (Real.log s) ^ 8) / s ^ 4 :=
        div_le_div_of_nonneg_right hH (by positivity)
      _ = CH * ((Real.log s) ^ 8 / s ^ 4) := by ring
      _ ≤ CH * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).mpr hlogscale) hCH
      _ = CH := mul_one CH
  have h1 : D8 * K / ν ^ 2 ≤ C8 * CB * s⁻¹ ^ 200 := by
    have hprod : D8 * K ≤ (C8 * s⁻¹ ^ 200) * CB := by
      exact mul_le_mul hD8 hB (Real.sqrt_nonneg _)
        (mul_nonneg hC8 (pow_nonneg (inv_nonneg.mpr hs0.le) _))
    calc
      D8 * K / ν ^ 2 ≤ ((C8 * s⁻¹ ^ 200) * CB) / ν ^ 2 :=
        div_le_div_of_nonneg_right hprod (sq_nonneg ν)
      _ ≤ (C8 * s⁻¹ ^ 200) * CB := by
        apply div_le_self (mul_nonneg (mul_nonneg hC8
          (pow_nonneg (inv_nonneg.mpr hs0.le) _)) hCB) hν2
      _ = C8 * CB * s⁻¹ ^ 200 := by ring
  have h2 : D8 * J * K / (ν ^ 2 * s ^ 4) ≤ C8 * CH * CB * s⁻¹ ^ 200 := by
    have hprod : D8 * (J / s ^ 4) * K ≤
        (C8 * s⁻¹ ^ 200) * CH * CB := by
      apply mul_le_mul _ hB (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg hC8
          (pow_nonneg (inv_nonneg.mpr hs0.le) _)) hCH)
      exact mul_le_mul hD8 hJscale (div_nonneg (Real.sqrt_nonneg _) (by positivity))
        (mul_nonneg hC8 (pow_nonneg (inv_nonneg.mpr hs0.le) _))
    calc
      D8 * J * K / (ν ^ 2 * s ^ 4) = (D8 * (J / s ^ 4) * K) / ν ^ 2 := by ring
      _ ≤ ((C8 * s⁻¹ ^ 200) * CH * CB) / ν ^ 2 :=
        div_le_div_of_nonneg_right hprod (sq_nonneg ν)
      _ ≤ (C8 * s⁻¹ ^ 200) * CH * CB := by
        apply div_le_self (mul_nonneg (mul_nonneg (mul_nonneg hC8
          (pow_nonneg (inv_nonneg.mpr hs0.le) _)) hCH) hCB) hν2
      _ = C8 * CH * CB * s⁻¹ ^ 200 := by ring
  have h3 : D16 * K / ν ^ 4 ≤ C16 * CB * s⁻¹ ^ 200 := by
    have hprod : D16 * K ≤ (C16 * s⁻¹ ^ 200) * CB := by
      exact mul_le_mul hD16 hB (Real.sqrt_nonneg _)
        (mul_nonneg hC16 (pow_nonneg (inv_nonneg.mpr hs0.le) _))
    calc
      D16 * K / ν ^ 4 ≤ ((C16 * s⁻¹ ^ 200) * CB) / ν ^ 4 :=
        div_le_div_of_nonneg_right hprod (by positivity)
      _ ≤ (C16 * s⁻¹ ^ 200) * CB := by
        apply div_le_self (mul_nonneg (mul_nonneg hC16
          (pow_nonneg (inv_nonneg.mpr hs0.le) _)) hCB) hν4
      _ = C16 * CB * s⁻¹ ^ 200 := by ring
  have h4 : D16 * J * K / (ν ^ 4 * s ^ 4) ≤ C16 * CH * CB * s⁻¹ ^ 200 := by
    have hprod : D16 * (J / s ^ 4) * K ≤
        (C16 * s⁻¹ ^ 200) * CH * CB := by
      apply mul_le_mul _ hB (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg hC16
          (pow_nonneg (inv_nonneg.mpr hs0.le) _)) hCH)
      exact mul_le_mul hD16 hJscale (div_nonneg (Real.sqrt_nonneg _) (by positivity))
        (mul_nonneg hC16 (pow_nonneg (inv_nonneg.mpr hs0.le) _))
    calc
      D16 * J * K / (ν ^ 4 * s ^ 4) = (D16 * (J / s ^ 4) * K) / ν ^ 4 := by ring
      _ ≤ ((C16 * s⁻¹ ^ 200) * CH * CB) / ν ^ 4 :=
        div_le_div_of_nonneg_right hprod (by positivity)
      _ ≤ (C16 * s⁻¹ ^ 200) * CH * CB := by
        apply div_le_self (mul_nonneg (mul_nonneg (mul_nonneg hC16
          (pow_nonneg (inv_nonneg.mpr hs0.le) _)) hCH) hCB) hν4
      _ = C16 * CH * CB * s⁻¹ ^ 200 := by ring
  change 2304 * (D8 * K / ν ^ 2 + D8 * J * K / (ν ^ 2 * s ^ 4) +
    D16 * K / ν ^ 4 + D16 * J * K / (ν ^ 4 * s ^ 4)) ≤ _
  have hsum := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  calc
    _ ≤ 2304 * ((C8 * CB * s⁻¹ ^ 200 + C8 * CH * CB * s⁻¹ ^ 200) +
      C16 * CB * s⁻¹ ^ 200 + C16 * CH * CB * s⁻¹ ^ 200) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (2304 * CB * (C8 + C16) * (1 + CH)) * s⁻¹ ^ 200 := by ring
    _ ≤ (2304 * CB * (C8 + C16) * (1 + CH)) * s⁻¹ ^ 198 := by
      exact mul_le_mul_of_nonneg_left hsmall
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCB)
          (add_nonneg hC8 hC16)) (add_nonneg (by norm_num) hCH))

/-- Generic finite-range form of the accepted joint Hölder estimate.  The
integrability premise is supplied by the actual native finite-range map below. -/
theorem integral_changedCell_tileResidual_sq_le_moments
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (Z : α → ChangedCellTileData N r hN hr)
    (hIntegrable : ∀ Φ : ChangedCellTileData N r hN hr → ℝ,
      Integrable (fun a => Φ (Z a)) μ)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) (q : Fin N × Fin N) :
    (∫ a, (24 * ((Z a).oscillation q / ν + (Z a).oscillation q ^ 2 / ν ^ 2) *
      (1 + (Z a).cutoffHeight ^ 2 / s ^ 2) * ‖(Z a).oldMatrix ν hν t q‖) ^ 2 ∂μ) ≤
      changedCellTileMomentBound ν s
        (∫ a, (Z a).oscillation q ^ 8 ∂μ)
        (∫ a, (Z a).oscillation q ^ 16 ∂μ)
        (∫ a, (Z a).cutoffHeight ^ 16 ∂μ)
        (∫ a, ‖(Z a).oldMatrix ν hν t q‖ ^ 4 ∂μ) := by
  let δ := fun a => (Z a).oscillation q
  let H := fun a => (Z a).cutoffHeight
  let B := fun a => ‖(Z a).oldMatrix ν hν t q‖
  let F := fun a => (24 * (δ a / ν + δ a ^ 2 / ν ^ 2) *
    (1 + H a ^ 2 / s ^ 2) * B a) ^ 2
  let R := fun a => 2304 * (δ a ^ 2 * B a ^ 2 / ν ^ 2 +
    (δ a * H a ^ 2) ^ 2 * B a ^ 2 / (ν ^ 2 * s ^ 4) +
    (δ a ^ 2) ^ 2 * B a ^ 2 / ν ^ 4 +
    (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 / (ν ^ 4 * s ^ 4))
  let D8 := Real.sqrt (Real.sqrt (∫ a, δ a ^ 8 ∂μ))
  let D16 := Real.sqrt (Real.sqrt (∫ a, δ a ^ 16 ∂μ))
  let J := Real.sqrt (Real.sqrt (∫ a, H a ^ 16 ∂μ))
  let K := Real.sqrt (∫ a, B a ^ 4 ∂μ)
  have hInt (Φ : ChangedCellTileData N r hN hr → ℝ) :
      Integrable (fun a => Φ (Z a)) μ :=
    hIntegrable Φ
  have hIntδ (k : ℕ) : Integrable (fun a => δ a ^ k) μ :=
    hInt (fun A => A.oscillation q ^ k)
  have hIntH (k : ℕ) : Integrable (fun a => H a ^ k) μ :=
    hInt (fun A => A.cutoffHeight ^ k)
  have hIntB (k : ℕ) : Integrable (fun a => B a ^ k) μ :=
    hInt (fun A => ‖A.oldMatrix ν hν t q‖ ^ k)
  have hF : Integrable F μ :=
    hInt (fun A => (24 * (A.oscillation q / ν + A.oscillation q ^ 2 / ν ^ 2) *
      (1 + A.cutoffHeight ^ 2 / s ^ 2) * ‖A.oldMatrix ν hν t q‖) ^ 2)
  have hR : Integrable R μ :=
    hInt (fun A => 2304 * (A.oscillation q ^ 2 * ‖A.oldMatrix ν hν t q‖ ^ 2 / ν ^ 2 +
      (A.oscillation q * A.cutoffHeight ^ 2) ^ 2 * ‖A.oldMatrix ν hν t q‖ ^ 2 /
        (ν ^ 2 * s ^ 4) +
      (A.oscillation q ^ 2) ^ 2 * ‖A.oldMatrix ν hν t q‖ ^ 2 / ν ^ 4 +
      (A.oscillation q ^ 2 * A.cutoffHeight ^ 2) ^ 2 * ‖A.oldMatrix ν hν t q‖ ^ 2 /
        (ν ^ 4 * s ^ 4)))
  have hpoint (a) : F a ≤ R a := by
    have hδ0 : 0 ≤ δ a := ChangedCellTileData.oscillation_nonneg (Z a) q
    have hH0 : 0 ≤ H a := ChangedCellTileData.cutoffHeight_nonneg (Z a)
    have hcoef : (δ a / ν + δ a ^ 2 / ν ^ 2) ^ 2 ≤
        2 * (δ a ^ 2 / ν ^ 2 + (δ a ^ 2) ^ 2 / ν ^ 4) := by
      have h : (δ a / ν + δ a ^ 2 / ν ^ 2) ^ 2 ≤
          2 * ((δ a / ν) ^ 2 + (δ a ^ 2 / ν ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (δ a / ν - δ a ^ 2 / ν ^ 2)]
      convert h using 1
      all_goals ring
    have hheight : (1 + H a ^ 2 / s ^ 2) ^ 2 ≤
        2 * (1 + (H a ^ 2) ^ 2 / s ^ 4) := by
      have h : (1 + H a ^ 2 / s ^ 2) ^ 2 ≤
          2 * (1 ^ 2 + (H a ^ 2 / s ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (1 - H a ^ 2 / s ^ 2)]
      convert h using 1
      all_goals ring
    have hmul := mul_le_mul hcoef hheight (sq_nonneg _)
      (by positivity : 0 ≤ 2 * (δ a ^ 2 / ν ^ 2 + (δ a ^ 2) ^ 2 / ν ^ 4))
    have hmulB := mul_le_mul_of_nonneg_right hmul (sq_nonneg (B a))
    change (24 * (δ a / ν + δ a ^ 2 / ν ^ 2) * (1 + H a ^ 2 / s ^ 2) * B a) ^ 2 ≤ _
    calc
      _ = 576 * ((δ a / ν + δ a ^ 2 / ν ^ 2) ^ 2 * (1 + H a ^ 2 / s ^ 2) ^ 2) *
          B a ^ 2 := by ring
      _ ≤ 576 * (2 * (δ a ^ 2 / ν ^ 2 + (δ a ^ 2) ^ 2 / ν ^ 4) *
          (2 * (1 + (H a ^ 2) ^ 2 / s ^ 4))) * B a ^ 2 := by
        nlinarith only [hmulB]
      _ = R a := by dsimp only [R]; ring
  have htotal : (∫ a, F a ∂μ) ≤ ∫ a, R a ∂μ := integral_mono hF hR hpoint
  have hD80 : 0 ≤ D8 := Real.sqrt_nonneg _
  have hD160 : 0 ≤ D16 := Real.sqrt_nonneg _
  have hJ0 : 0 ≤ J := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hD8sq : D8 ^ 2 = Real.sqrt (∫ a, δ a ^ 8 ∂μ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hD16sq : D16 ^ 2 = Real.sqrt (∫ a, δ a ^ 16 ∂μ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hJsq : J ^ 2 = Real.sqrt (∫ a, H a ^ 16 ∂μ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hδ4 : (∫ a, δ a ^ 4 ∂μ) ≤ D8 ^ 2 := by
    rw [hD8sq]
    exact integral_fourth_le_sqrt_eighth μ δ (hIntδ 8)
  have hrootδ4 : Real.sqrt (∫ a, δ a ^ 4 ∂μ) ≤ D8 := by
    have h := Real.sqrt_le_sqrt hδ4
    rwa [Real.sqrt_sq hD80] at h
  have hδ8 : (∫ a, δ a ^ 8 ∂μ) ≤ D16 ^ 2 := by
    have h := integral_sq_le_sqrt_fourth μ (fun a => δ a ^ 4)
      (hInt (fun A => (A.oscillation q ^ 4) ^ 4))
    have hp (a) : (δ a ^ 4) ^ 2 = δ a ^ 8 := by ring
    have hp4 (a) : (δ a ^ 4) ^ 4 = δ a ^ 16 := by ring
    rw [hD16sq]
    simpa only [hp, hp4] using h
  have hrootδ8 : Real.sqrt (∫ a, δ a ^ 8 ∂μ) ≤ D16 := by
    have h := Real.sqrt_le_sqrt hδ8
    rwa [Real.sqrt_sq hD160] at h
  have hδpow2 (a) : (δ a ^ 2) ^ 4 = δ a ^ 8 := by ring
  have hδpow4 (a) : (δ a ^ 4) ^ 4 = δ a ^ 16 := by ring
  have hHpow4 (a) : (H a ^ 4) ^ 4 = H a ^ 16 := by ring
  have h1 : (∫ a, δ a ^ 2 * B a ^ 2 ∂μ) ≤ D8 * K := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := μ) δ B (hIntδ 4) (hIntB 4)
    exact h.trans (mul_le_mul_of_nonneg_right hrootδ4 hK0)
  have hprod2 (a) : (δ a ^ 2) ^ 2 * (H a ^ 4) ^ 2 = (δ a * H a ^ 2) ^ 4 := by ring
  have hM2 : (∫ a, (δ a * H a ^ 2) ^ 4 ∂μ) ≤ (D8 * J) ^ 2 := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := μ)
      (fun a => δ a ^ 2) (fun a => H a ^ 4)
      (hInt (fun A => (A.oscillation q ^ 2) ^ 4))
      (hInt (fun A => (A.cutoffHeight ^ 4) ^ 4))
    have h' : (∫ a, (δ a * H a ^ 2) ^ 4 ∂μ) ≤
        Real.sqrt (∫ a, δ a ^ 8 ∂μ) * Real.sqrt (∫ a, H a ^ 16 ∂μ) := by
      simpa only [hprod2, hδpow2, hHpow4] using h
    calc
      _ ≤ Real.sqrt (∫ a, δ a ^ 8 ∂μ) * Real.sqrt (∫ a, H a ^ 16 ∂μ) := h'
      _ = (D8 * J) ^ 2 := by rw [← hD8sq, ← hJsq]; ring
  have hrootM2 : Real.sqrt (∫ a, (δ a * H a ^ 2) ^ 4 ∂μ) ≤ D8 * J := by
    have h := Real.sqrt_le_sqrt hM2
    rwa [Real.sqrt_sq (mul_nonneg hD80 hJ0)] at h
  have h2 : (∫ a, (δ a * H a ^ 2) ^ 2 * B a ^ 2 ∂μ) ≤ D8 * J * K := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := μ) (fun a => δ a * H a ^ 2) B
      (hInt (fun A => (A.oscillation q * A.cutoffHeight ^ 2) ^ 4)) (hIntB 4)
    exact h.trans (mul_le_mul_of_nonneg_right hrootM2 hK0)
  have h3 : (∫ a, (δ a ^ 2) ^ 2 * B a ^ 2 ∂μ) ≤ D16 * K := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := μ) (fun a => δ a ^ 2) B
      (hInt (fun A => (A.oscillation q ^ 2) ^ 4)) (hIntB 4)
    simp only [hδpow2] at h
    exact h.trans (mul_le_mul_of_nonneg_right hrootδ8 hK0)
  have hprod4 (a) : (δ a ^ 4) ^ 2 * (H a ^ 4) ^ 2 = (δ a ^ 2 * H a ^ 2) ^ 4 := by ring
  have hM4 : (∫ a, (δ a ^ 2 * H a ^ 2) ^ 4 ∂μ) ≤ (D16 * J) ^ 2 := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := μ)
      (fun a => δ a ^ 4) (fun a => H a ^ 4)
      (hInt (fun A => (A.oscillation q ^ 4) ^ 4))
      (hInt (fun A => (A.cutoffHeight ^ 4) ^ 4))
    have h' : (∫ a, (δ a ^ 2 * H a ^ 2) ^ 4 ∂μ) ≤
        Real.sqrt (∫ a, δ a ^ 16 ∂μ) * Real.sqrt (∫ a, H a ^ 16 ∂μ) := by
      simpa only [hprod4, hδpow4, hHpow4] using h
    calc
      _ ≤ Real.sqrt (∫ a, δ a ^ 16 ∂μ) * Real.sqrt (∫ a, H a ^ 16 ∂μ) := h'
      _ = (D16 * J) ^ 2 := by rw [← hD16sq, ← hJsq]; ring
  have hrootM4 : Real.sqrt (∫ a, (δ a ^ 2 * H a ^ 2) ^ 4 ∂μ) ≤ D16 * J := by
    have h := Real.sqrt_le_sqrt hM4
    rwa [Real.sqrt_sq (mul_nonneg hD160 hJ0)] at h
  have h4 : (∫ a, (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 ∂μ) ≤ D16 * J * K := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := μ) (fun a => δ a ^ 2 * H a ^ 2) B
      (hInt (fun A => (A.oscillation q ^ 2 * A.cutoffHeight ^ 2) ^ 4)) (hIntB 4)
    exact h.trans (mul_le_mul_of_nonneg_right hrootM4 hK0)
  have hi1 : Integrable (fun a => δ a ^ 2 * B a ^ 2 / ν ^ 2) μ :=
    (hInt (fun A => A.oscillation q ^ 2 * ‖A.oldMatrix ν hν t q‖ ^ 2)).div_const _
  have hi2 : Integrable (fun a => (δ a * H a ^ 2) ^ 2 * B a ^ 2 / (ν ^ 2 * s ^ 4)) μ :=
    (hInt (fun A => (A.oscillation q * A.cutoffHeight ^ 2) ^ 2 *
      ‖A.oldMatrix ν hν t q‖ ^ 2)).div_const _
  have hi3 : Integrable (fun a => (δ a ^ 2) ^ 2 * B a ^ 2 / ν ^ 4) μ :=
    (hInt (fun A => (A.oscillation q ^ 2) ^ 2 * ‖A.oldMatrix ν hν t q‖ ^ 2)).div_const _
  have hi4 : Integrable (fun a => (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 / (ν ^ 4 * s ^ 4))
      μ :=
    (hInt (fun A => (A.oscillation q ^ 2 * A.cutoffHeight ^ 2) ^ 2 *
      ‖A.oldMatrix ν hν t q‖ ^ 2)).div_const _
  have hRval : (∫ a, R a ∂μ) =
      2304 * ((∫ a, δ a ^ 2 * B a ^ 2 ∂μ) / ν ^ 2 +
        (∫ a, (δ a * H a ^ 2) ^ 2 * B a ^ 2 ∂μ) / (ν ^ 2 * s ^ 4) +
        (∫ a, (δ a ^ 2) ^ 2 * B a ^ 2 ∂μ) / ν ^ 4 +
        (∫ a, (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 ∂μ) / (ν ^ 4 * s ^ 4)) := by
    dsimp only [R]
    rw [integral_const_mul]
    erw [integral_add ((hi1.add hi2).add hi3) hi4,
      integral_add (hi1.add hi2) hi3, integral_add hi1 hi2]
    simp only [integral_div]
  have h1' : (∫ a, δ a ^ 2 * B a ^ 2 ∂μ) / ν ^ 2 ≤ D8 * K / ν ^ 2 := by gcongr
  have h2' : (∫ a, (δ a * H a ^ 2) ^ 2 * B a ^ 2 ∂μ) / (ν ^ 2 * s ^ 4) ≤
      D8 * J * K / (ν ^ 2 * s ^ 4) := by gcongr
  have h3' : (∫ a, (δ a ^ 2) ^ 2 * B a ^ 2 ∂μ) / ν ^ 4 ≤ D16 * K / ν ^ 4 := by gcongr
  have h4' : (∫ a, (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 ∂μ) / (ν ^ 4 * s ^ 4) ≤
      D16 * J * K / (ν ^ 4 * s ^ 4) := by gcongr
  change (∫ a, F a ∂μ) ≤ changedCellTileMomentBound ν s
    (∫ a, δ a ^ 8 ∂μ) (∫ a, δ a ^ 16 ∂μ)
    (∫ a, H a ^ 16 ∂μ) (∫ a, B a ^ 4 ∂μ)
  rw [hRval] at htotal
  exact htotal.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add h1' h2') h3') h4') (by norm_num))



/-- A uniform bound on every exact tile majorant passes to the residual with
its original area weights and no cardinality loss. -/
theorem integral_changedCell_residualError_sq_le_of_tileMomentBound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (Z : α → ChangedCellTileData N r hN hr)
    (hIntegrable : ∀ Φ : ChangedCellTileData N r hN hr → ℝ,
      Integrable (fun a => Φ (Z a)) μ)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t K : ℝ)
    (hTile : ∀ q : Fin N × Fin N,
      changedCellTileMomentBound ν s
        (∫ a, (Z a).oscillation q ^ 8 ∂μ)
        (∫ a, (Z a).oscillation q ^ 16 ∂μ)
        (∫ a, (Z a).cutoffHeight ^ 16 ∂μ)
        (∫ a, ‖(Z a).oldMatrix ν hν t q‖ ^ 4 ∂μ) ≤ K) :
    (∫ a, ((Z a).residualError (s := s) hν t) ^ 2 ∂μ) ≤ K := by
  let w : Fin N × Fin N → ℝ := fun _ => tileMass N r hN hr
  let F : (Fin N × Fin N) → ChangedCellTileData N r hN hr → ℝ := fun q A =>
    24 * (A.oscillation q / ν + A.oscillation q ^ 2 / ν ^ 2) *
      (1 + A.cutoffHeight ^ 2 / s ^ 2) * ‖A.oldMatrix ν hν t q‖
  have htile (q : Fin N × Fin N) : (∫ a, F q (Z a) ^ 2 ∂μ) ≤ K :=
    (integral_changedCell_tileResidual_sq_le_moments μ hN hr Z hIntegrable
      hν hs t q).trans (hTile q)
  have hL := hIntegrable (fun A => (A.residualError (s := s) hν t) ^ 2)
  have hR := hIntegrable (fun A => ∑ q, w q * F q A ^ 2)
  have hint (q : Fin N × Fin N) := hIntegrable (fun A => w q * F q A ^ 2)
  change Integrable (fun a => ((Z a).residualError (s := s) hν t) ^ 2) μ at hL
  change Integrable (fun a => ∑ q, w q * F q (Z a) ^ 2) μ at hR
  change ∀ q, Integrable (fun a => w q * F q (Z a) ^ 2) μ at hint
  have hpoint (a : α) : ((Z a).residualError (s := s) hν t) ^ 2 ≤
      ∑ q, w q * F q (Z a) ^ 2 :=
    changedCell_residualError_sq_le_weighted (Z a) hν t
  change (∫ a, ((Z a).residualError (s := s) hν t) ^ 2 ∂μ) ≤ K
  calc
    _ ≤ ∫ a, ∑ q, w q * F q (Z a) ^ 2 ∂μ := integral_mono hL hR hpoint
    _ = ∑ q, w q * ∫ a, F q (Z a) ^ 2 ∂μ := by
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro q _hq
        rw [integral_const_mul]
      · intro q _hq
        exact hint q
    _ ≤ ∑ _q : Fin N × Fin N, tileMass N r hN hr * K := by
      exact Finset.sum_le_sum fun q _hq =>
        mul_le_mul_of_nonneg_left (htile q) (tileMass_nonneg _ _ _ _)
    _ = K := by rw [← Finset.sum_mul, sum_tileMass, one_mul]

/-- The exact residual second moment on the literal nested native cells is
below `CE * sbar⁻¹ ^ 198` whenever their actual root moments satisfy the
transparent caps above.  These are statistical premises, not cap-as-rate
renaming: every displayed root is derived from the native integrals. -/
theorem integral_actualNestedAnchoredChangedCell_residualError_sq_le_const_inv_pow_198
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M))
    {ν sbar C8 C16 CH CB : ℝ}
    (hν : 1 ≤ ν) (hs : 1 ≤ sbar)
    (hC8 : 0 ≤ C8) (hC16 : 0 ≤ C16) (hCH : 0 ≤ CH) (hCB : 0 ≤ CB)
    (hlogscale : (Real.log sbar) ^ 8 ≤ sbar ^ 4) (t : ℝ)
    (hD8 : ∀ q : Fin a × Fin a,
      Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 8
          ∂law D)) ≤ C8 * sbar⁻¹ ^ 200)
    (hD16 : ∀ q : Fin a × Fin a,
      Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 16
          ∂law D)) ≤ C16 * sbar⁻¹ ^ 200)
    (hH : Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
      D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ 16
        ∂law D)) ≤ CH * (Real.log sbar) ^ 8)
    (hB : ∀ q : Fin a × Fin a,
      Real.sqrt (∫ aω, ‖(actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oldMatrix
          ν (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t q‖ ^ 4 ∂law D) ≤ CB) :
    (∫ aω, ((actualNestedAnchoredChangedCellFamily D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj aω).residualError
        (s := sbar) (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t) ^ 2
          ∂law D) ≤
      (2304 * CB * (C8 + C16) * (1 + CH)) * sbar⁻¹ ^ 198 := by
  let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν
  let Z := fun aω => actualNestedAnchoredChangedCellFamily D hfinite I s η
    oldCut newCut N M a r hN hM ha hr qj aω
  have hInt (Φ : ChangedCellTileData a r ha hr → ℝ) :
      Integrable (fun aω => Φ (Z aω)) (law D) :=
    integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj Φ
  apply integral_changedCell_residualError_sq_le_of_tileMomentBound
    (law D) ha hr Z hInt hν0 (lt_of_lt_of_le (by norm_num) hs) t
  intro q
  exact changedCellTileMomentBound_le_const_inv_pow_198 hν hs hC8 hC16 hCH hCB
    hlogscale (hD8 q) (hD16 q) hH (hB q)

end
end SquareIce.ComponentBandBridge.O3CelnewResidualScaleAbsorption
