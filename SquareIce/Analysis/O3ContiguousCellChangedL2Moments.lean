/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellChangedL2Client

/-!
# Joint moments for the changed-cell second-moment assembly

This module keeps the literal `H / s + H² / s²` gauge and the literal
oscillation/height/old-matrix tile residual.  Finite range supplies all
integrability facts on the actual phase-augmented law; the remaining inputs
are numerical bounds on the displayed moments.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Moments

open SquareIce SquareIce.Environment Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Client
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Cauchy--Schwarz for products of squares, stated directly with fourth-power
integrals so no separate `MemLp` premise is needed downstream. -/
theorem integral_sq_mul_sq_le_sqrt_fourth {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ)
    (hf : Integrable (fun a => f a ^ 4) μ)
    (hg : Integrable (fun a => g a ^ 4) μ) :
    (∫ a, f a ^ 2 * g a ^ 2 ∂μ) ≤
      Real.sqrt (∫ a, f a ^ 4 ∂μ) * Real.sqrt (∫ a, g a ^ 4 ∂μ) := by
  have hmajor : ∀ᵐ a ∂μ, |f a ^ 2 * g a ^ 2| ≤
      Real.sqrt (f a ^ 4) * Real.sqrt (g a ^ 4) := by
    filter_upwards [] with a
    have hf' : Real.sqrt (f a ^ 4) = f a ^ 2 := by
      rw [show f a ^ 4 = (f a ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    have hg' : Real.sqrt (g a ^ 4) = g a ^ 2 := by
      rw [show g a ^ 4 = (g a ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [hf', hg', abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    (e := fun a => f a ^ 2 * g a ^ 2) hf hg
    (ae_of_all _ fun a => by positivity) (ae_of_all _ fun a => by positivity) hmajor
  rw [abs_of_nonneg (integral_nonneg fun a => mul_nonneg (sq_nonneg _) (sq_nonneg _))] at h
  exact h

/-- Lyapunov's inequality at orders two and four on a probability measure. -/
theorem integral_sq_le_sqrt_fourth {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable (fun a => f a ^ 4) μ) :
    (∫ a, f a ^ 2 ∂μ) ≤ Real.sqrt (∫ a, f a ^ 4 ∂μ) := by
  have h := integral_sq_mul_sq_le_sqrt_fourth (μ := μ) f (fun _ => 1) hf
    (by simp)
  simpa using h

/-- Lyapunov's inequality at orders four and eight on a probability measure. -/
theorem integral_fourth_le_sqrt_eighth {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable (fun a => f a ^ 8) μ) :
    (∫ a, f a ^ 4 ∂μ) ≤ Real.sqrt (∫ a, f a ^ 8 ∂μ) := by
  have hf' : Integrable (fun a => (f a ^ 2) ^ 4) μ := by
    convert hf using 1
    funext a
    ring
  have h := integral_sq_le_sqrt_fourth μ (fun a => f a ^ 2) hf'
  have h22 : (fun a => (f a ^ 2) ^ 2) = (fun a => f a ^ 4) := by
    funext a
    ring
  have h24 : (fun a => (f a ^ 2) ^ 4) = (fun a => f a ^ 8) := by
    funext a
    ring
  simpa only [h22, h24] using h

/-- The exact joint-moment majorant for the squared changed-cell gauge.
Here `IH = ∫ H⁸` and `IX = ∫ X⁴`; the two height powers are not merged. -/
noncomputable def changedCellGaugeMomentBound (s IH IX : ℝ) : ℝ :=
  36864 * (Real.sqrt (Real.sqrt IH) / s ^ 2 +
    (Real.sqrt (Real.sqrt IH)) ^ 2 / s ^ 4 +
    Real.sqrt (Real.sqrt IH) * Real.sqrt IX / s ^ 2 +
    (Real.sqrt (Real.sqrt IH)) ^ 2 * Real.sqrt IX / s ^ 4)

/-- The literal gauge square on the actual two-phase law is controlled by the
old-average fourth moment and the eighth cutoff-height moment. -/
theorem integral_cumulativeChangedCell_gauge_sq_le_jointMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) :
    (∫ a, (24 * ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight / s +
        (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 / s ^ 2) *
      ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
        ν hν t).trace) ^ 2 ∂law D) ≤
      changedCellGaugeMomentBound s
        (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 8 ∂law D)
        (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
          ν hν t - 1‖ ^ 4 ∂law D) := by
  let Z := fun a => cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a
  let H := fun a => (Z a).cutoffHeight
  let X := fun a => ‖(Z a).oldAverage ν hν t - 1‖
  let G := fun a => (24 * (H a / s + H a ^ 2 / s ^ 2) *
    ((Z a).oldAverage ν hν t).trace) ^ 2
  let R := fun a => 36864 * (H a ^ 2 / s ^ 2 + (H a ^ 2) ^ 2 / s ^ 4 +
    H a ^ 2 * X a ^ 2 / s ^ 2 + (H a ^ 2) ^ 2 * X a ^ 2 / s ^ 4)
  let J := Real.sqrt (Real.sqrt (∫ a, H a ^ 8 ∂law D))
  let A := Real.sqrt (∫ a, X a ^ 4 ∂law D)
  have hInt (Φ : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ) :
      Integrable (fun a => Φ (Z a)) (law D) :=
    integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr Φ
  have hIntH (k : ℕ) : Integrable (fun a => H a ^ k) (law D) :=
    hInt (fun A => A.cutoffHeight ^ k)
  have hIntX (k : ℕ) : Integrable (fun a => X a ^ k) (law D) :=
    hInt (fun A => ‖A.oldAverage ν hν t - 1‖ ^ k)
  have hG : Integrable G (law D) :=
    hInt (fun A => (24 * (A.cutoffHeight / s + A.cutoffHeight ^ 2 / s ^ 2) *
      (A.oldAverage ν hν t).trace) ^ 2)
  have hR : Integrable R (law D) :=
    hInt (fun A => 36864 * (A.cutoffHeight ^ 2 / s ^ 2 +
      (A.cutoffHeight ^ 2) ^ 2 / s ^ 4 +
      A.cutoffHeight ^ 2 * ‖A.oldAverage ν hν t - 1‖ ^ 2 / s ^ 2 +
      (A.cutoffHeight ^ 2) ^ 2 * ‖A.oldAverage ν hν t - 1‖ ^ 2 / s ^ 4))
  have hpoint (a) : G a ≤ R a := by
    have hbase := changedCell_gauge_sq_le (Z a) hν hs t
    have hcoef : (H a / s + H a ^ 2 / s ^ 2) ^ 2 ≤
        2 * (H a ^ 2 / s ^ 2 + (H a ^ 2) ^ 2 / s ^ 4) := by
      have h : (H a / s + H a ^ 2 / s ^ 2) ^ 2 ≤
          2 * ((H a / s) ^ 2 + (H a ^ 2 / s ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (H a / s - H a ^ 2 / s ^ 2)]
      convert h using 1
      all_goals ring
    have hone : (1 + X a) ^ 2 ≤ 2 * (1 + X a ^ 2) := by
      nlinarith [sq_nonneg (X a - 1)]
    have hmul := mul_le_mul hcoef hone (sq_nonneg (1 + X a))
      (by positivity : 0 ≤ 2 * (H a ^ 2 / s ^ 2 + (H a ^ 2) ^ 2 / s ^ 4))
    change (24 * (H a / s + H a ^ 2 / s ^ 2) *
      ((Z a).oldAverage ν hν t).trace) ^ 2 ≤ _
    calc
      _ ≤ 9216 * (H a / s + H a ^ 2 / s ^ 2) ^ 2 * (1 + X a) ^ 2 := hbase
      _ ≤ 9216 * (2 * (H a ^ 2 / s ^ 2 + (H a ^ 2) ^ 2 / s ^ 4)) *
          (2 * (1 + X a ^ 2)) := by nlinarith only [hmul]
      _ = R a := by dsimp only [R]; ring
  have htotal : (∫ a, G a ∂law D) ≤ ∫ a, R a ∂law D := integral_mono hG hR hpoint
  have hJ0 : 0 ≤ J := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hJsq : J ^ 2 = Real.sqrt (∫ a, H a ^ 8 ∂law D) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsq (a) : (H a ^ 2) ^ 2 = H a ^ 4 := by ring
  have hsq4 (a) : (H a ^ 2) ^ 4 = H a ^ 8 := by ring
  have hH4 : (∫ a, (H a ^ 2) ^ 2 ∂law D) ≤ J ^ 2 := by
    rw [hJsq]
    simpa only [hsq] using integral_fourth_le_sqrt_eighth (law D) H (hIntH 8)
  have hH2 : (∫ a, H a ^ 2 ∂law D) ≤ J := by
    have hraw := integral_sq_le_sqrt_fourth (law D) H (hIntH 4)
    have hroot := Real.sqrt_le_sqrt hH4
    simp only [hsq, Real.sqrt_sq hJ0] at hroot
    exact hraw.trans hroot
  have hHX : (∫ a, H a ^ 2 * X a ^ 2 ∂law D) ≤ J * A := by
    have hraw := integral_sq_mul_sq_le_sqrt_fourth (μ := law D) H X (hIntH 4) (hIntX 4)
    have hroot := Real.sqrt_le_sqrt hH4
    simp only [hsq, Real.sqrt_sq hJ0] at hroot
    exact hraw.trans (mul_le_mul_of_nonneg_right hroot hA0)
  have hH4X : (∫ a, (H a ^ 2) ^ 2 * X a ^ 2 ∂law D) ≤ J ^ 2 * A := by
    have hraw := integral_sq_mul_sq_le_sqrt_fourth (μ := law D) (fun a => H a ^ 2) X
      (hInt (fun A => (A.cutoffHeight ^ 2) ^ 4)) (hIntX 4)
    simp only [hsq4] at hraw
    exact hraw.trans_eq (congrArg (fun y => y * A) hJsq).symm
  have h1 : (∫ a, H a ^ 2 ∂law D) / s ^ 2 ≤ J / s ^ 2 := by gcongr
  have h2 : (∫ a, (H a ^ 2) ^ 2 ∂law D) / s ^ 4 ≤ J ^ 2 / s ^ 4 := by gcongr
  have h3 : (∫ a, H a ^ 2 * X a ^ 2 ∂law D) / s ^ 2 ≤ J * A / s ^ 2 := by gcongr
  have h4 : (∫ a, (H a ^ 2) ^ 2 * X a ^ 2 ∂law D) / s ^ 4 ≤ J ^ 2 * A / s ^ 4 := by gcongr
  have hi1 : Integrable (fun a => H a ^ 2 / s ^ 2) (law D) :=
    (hIntH 2).div_const _
  have hi2 : Integrable (fun a => (H a ^ 2) ^ 2 / s ^ 4) (law D) :=
    (hInt (fun A => (A.cutoffHeight ^ 2) ^ 2)).div_const _
  have hi3 : Integrable (fun a => H a ^ 2 * X a ^ 2 / s ^ 2) (law D) :=
    (hInt (fun A => A.cutoffHeight ^ 2 * ‖A.oldAverage ν hν t - 1‖ ^ 2)).div_const _
  have hi4 : Integrable (fun a => (H a ^ 2) ^ 2 * X a ^ 2 / s ^ 4) (law D) :=
    (hInt (fun A => (A.cutoffHeight ^ 2) ^ 2 *
      ‖A.oldAverage ν hν t - 1‖ ^ 2)).div_const _
  have hRval : (∫ a, R a ∂law D) =
      36864 * ((∫ a, H a ^ 2 ∂law D) / s ^ 2 +
        (∫ a, (H a ^ 2) ^ 2 ∂law D) / s ^ 4 +
        (∫ a, H a ^ 2 * X a ^ 2 ∂law D) / s ^ 2 +
        (∫ a, (H a ^ 2) ^ 2 * X a ^ 2 ∂law D) / s ^ 4) := by
    dsimp only [R]
    rw [integral_const_mul]
    erw [integral_add ((hi1.add hi2).add hi3) hi4,
      integral_add (hi1.add hi2) hi3, integral_add hi1 hi2]
    simp only [integral_div]
  change (∫ a, G a ∂law D) ≤ changedCellGaugeMomentBound s
    (∫ a, H a ^ 8 ∂law D) (∫ a, X a ^ 4 ∂law D)
  rw [hRval] at htotal
  exact htotal.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) (by norm_num))

/-- The exact oscillation/height/old-matrix majorant for one squared tile
residual.  The arguments are `∫δ⁸`, `∫δ¹⁶`, `∫H¹⁶`, and `∫‖B‖⁴`. -/
noncomputable def changedCellTileMomentBound (ν s ID8 ID16 IH16 IB4 : ℝ) : ℝ :=
  2304 * (Real.sqrt (Real.sqrt ID8) * Real.sqrt IB4 / ν ^ 2 +
    Real.sqrt (Real.sqrt ID8) * Real.sqrt (Real.sqrt IH16) * Real.sqrt IB4 /
      (ν ^ 2 * s ^ 4) +
    Real.sqrt (Real.sqrt ID16) * Real.sqrt IB4 / ν ^ 4 +
    Real.sqrt (Real.sqrt ID16) * Real.sqrt (Real.sqrt IH16) * Real.sqrt IB4 /
      (ν ^ 4 * s ^ 4))

/-- Manuscript Hölder orders for each actual changed-cell tile residual. -/
theorem integral_cumulativeChangedCell_tileResidual_sq_le_moments
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) (q : Fin N × Fin N) :
    (∫ a, (24 * ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation q / ν +
        (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation q ^ 2 /
          ν ^ 2) *
      (1 + (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 2 /
        s ^ 2) *
      ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldMatrix
        ν hν t q‖) ^ 2 ∂law D) ≤
      changedCellTileMomentBound ν s
        (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation q ^ 8 ∂law D)
        (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation q ^ 16 ∂law D)
        (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 16 ∂law D)
        (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldMatrix
          ν hν t q‖ ^ 4 ∂law D) := by
  let Z := fun a => cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a
  let δ := fun a => (Z a).oscillation q
  let H := fun a => (Z a).cutoffHeight
  let B := fun a => ‖(Z a).oldMatrix ν hν t q‖
  let F := fun a => (24 * (δ a / ν + δ a ^ 2 / ν ^ 2) *
    (1 + H a ^ 2 / s ^ 2) * B a) ^ 2
  let R := fun a => 2304 * (δ a ^ 2 * B a ^ 2 / ν ^ 2 +
    (δ a * H a ^ 2) ^ 2 * B a ^ 2 / (ν ^ 2 * s ^ 4) +
    (δ a ^ 2) ^ 2 * B a ^ 2 / ν ^ 4 +
    (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 / (ν ^ 4 * s ^ 4))
  let D8 := Real.sqrt (Real.sqrt (∫ a, δ a ^ 8 ∂law D))
  let D16 := Real.sqrt (Real.sqrt (∫ a, δ a ^ 16 ∂law D))
  let J := Real.sqrt (Real.sqrt (∫ a, H a ^ 16 ∂law D))
  let K := Real.sqrt (∫ a, B a ^ 4 ∂law D)
  have hInt (Φ : ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) → ℝ) :
      Integrable (fun a => Φ (Z a)) (law D) :=
    integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr Φ
  have hIntδ (k : ℕ) : Integrable (fun a => δ a ^ k) (law D) :=
    hInt (fun A => A.oscillation q ^ k)
  have hIntH (k : ℕ) : Integrable (fun a => H a ^ k) (law D) :=
    hInt (fun A => A.cutoffHeight ^ k)
  have hIntB (k : ℕ) : Integrable (fun a => B a ^ k) (law D) :=
    hInt (fun A => ‖A.oldMatrix ν hν t q‖ ^ k)
  have hF : Integrable F (law D) :=
    hInt (fun A => (24 * (A.oscillation q / ν + A.oscillation q ^ 2 / ν ^ 2) *
      (1 + A.cutoffHeight ^ 2 / s ^ 2) * ‖A.oldMatrix ν hν t q‖) ^ 2)
  have hR : Integrable R (law D) :=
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
  have htotal : (∫ a, F a ∂law D) ≤ ∫ a, R a ∂law D := integral_mono hF hR hpoint
  have hD80 : 0 ≤ D8 := Real.sqrt_nonneg _
  have hD160 : 0 ≤ D16 := Real.sqrt_nonneg _
  have hJ0 : 0 ≤ J := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hD8sq : D8 ^ 2 = Real.sqrt (∫ a, δ a ^ 8 ∂law D) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hD16sq : D16 ^ 2 = Real.sqrt (∫ a, δ a ^ 16 ∂law D) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hJsq : J ^ 2 = Real.sqrt (∫ a, H a ^ 16 ∂law D) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hδ4 : (∫ a, δ a ^ 4 ∂law D) ≤ D8 ^ 2 := by
    rw [hD8sq]
    exact integral_fourth_le_sqrt_eighth (law D) δ (hIntδ 8)
  have hrootδ4 : Real.sqrt (∫ a, δ a ^ 4 ∂law D) ≤ D8 := by
    have h := Real.sqrt_le_sqrt hδ4
    rwa [Real.sqrt_sq hD80] at h
  have hδ8 : (∫ a, δ a ^ 8 ∂law D) ≤ D16 ^ 2 := by
    have h := integral_sq_le_sqrt_fourth (law D) (fun a => δ a ^ 4)
      (hInt (fun A => (A.oscillation q ^ 4) ^ 4))
    have hp (a) : (δ a ^ 4) ^ 2 = δ a ^ 8 := by ring
    have hp4 (a) : (δ a ^ 4) ^ 4 = δ a ^ 16 := by ring
    rw [hD16sq]
    simpa only [hp, hp4] using h
  have hrootδ8 : Real.sqrt (∫ a, δ a ^ 8 ∂law D) ≤ D16 := by
    have h := Real.sqrt_le_sqrt hδ8
    rwa [Real.sqrt_sq hD160] at h
  have hδpow2 (a) : (δ a ^ 2) ^ 4 = δ a ^ 8 := by ring
  have hδpow4 (a) : (δ a ^ 4) ^ 4 = δ a ^ 16 := by ring
  have hHpow4 (a) : (H a ^ 4) ^ 4 = H a ^ 16 := by ring
  have h1 : (∫ a, δ a ^ 2 * B a ^ 2 ∂law D) ≤ D8 * K := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := law D) δ B (hIntδ 4) (hIntB 4)
    exact h.trans (mul_le_mul_of_nonneg_right hrootδ4 hK0)
  have hprod2 (a) : (δ a ^ 2) ^ 2 * (H a ^ 4) ^ 2 = (δ a * H a ^ 2) ^ 4 := by ring
  have hM2 : (∫ a, (δ a * H a ^ 2) ^ 4 ∂law D) ≤ (D8 * J) ^ 2 := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := law D)
      (fun a => δ a ^ 2) (fun a => H a ^ 4)
      (hInt (fun A => (A.oscillation q ^ 2) ^ 4))
      (hInt (fun A => (A.cutoffHeight ^ 4) ^ 4))
    have h' : (∫ a, (δ a * H a ^ 2) ^ 4 ∂law D) ≤
        Real.sqrt (∫ a, δ a ^ 8 ∂law D) * Real.sqrt (∫ a, H a ^ 16 ∂law D) := by
      simpa only [hprod2, hδpow2, hHpow4] using h
    calc
      _ ≤ Real.sqrt (∫ a, δ a ^ 8 ∂law D) * Real.sqrt (∫ a, H a ^ 16 ∂law D) := h'
      _ = (D8 * J) ^ 2 := by rw [← hD8sq, ← hJsq]; ring
  have hrootM2 : Real.sqrt (∫ a, (δ a * H a ^ 2) ^ 4 ∂law D) ≤ D8 * J := by
    have h := Real.sqrt_le_sqrt hM2
    rwa [Real.sqrt_sq (mul_nonneg hD80 hJ0)] at h
  have h2 : (∫ a, (δ a * H a ^ 2) ^ 2 * B a ^ 2 ∂law D) ≤ D8 * J * K := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := law D) (fun a => δ a * H a ^ 2) B
      (hInt (fun A => (A.oscillation q * A.cutoffHeight ^ 2) ^ 4)) (hIntB 4)
    exact h.trans (mul_le_mul_of_nonneg_right hrootM2 hK0)
  have h3 : (∫ a, (δ a ^ 2) ^ 2 * B a ^ 2 ∂law D) ≤ D16 * K := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := law D) (fun a => δ a ^ 2) B
      (hInt (fun A => (A.oscillation q ^ 2) ^ 4)) (hIntB 4)
    simp only [hδpow2] at h
    exact h.trans (mul_le_mul_of_nonneg_right hrootδ8 hK0)
  have hprod4 (a) : (δ a ^ 4) ^ 2 * (H a ^ 4) ^ 2 = (δ a ^ 2 * H a ^ 2) ^ 4 := by ring
  have hM4 : (∫ a, (δ a ^ 2 * H a ^ 2) ^ 4 ∂law D) ≤ (D16 * J) ^ 2 := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := law D)
      (fun a => δ a ^ 4) (fun a => H a ^ 4)
      (hInt (fun A => (A.oscillation q ^ 4) ^ 4))
      (hInt (fun A => (A.cutoffHeight ^ 4) ^ 4))
    have h' : (∫ a, (δ a ^ 2 * H a ^ 2) ^ 4 ∂law D) ≤
        Real.sqrt (∫ a, δ a ^ 16 ∂law D) * Real.sqrt (∫ a, H a ^ 16 ∂law D) := by
      simpa only [hprod4, hδpow4, hHpow4] using h
    calc
      _ ≤ Real.sqrt (∫ a, δ a ^ 16 ∂law D) * Real.sqrt (∫ a, H a ^ 16 ∂law D) := h'
      _ = (D16 * J) ^ 2 := by rw [← hD16sq, ← hJsq]; ring
  have hrootM4 : Real.sqrt (∫ a, (δ a ^ 2 * H a ^ 2) ^ 4 ∂law D) ≤ D16 * J := by
    have h := Real.sqrt_le_sqrt hM4
    rwa [Real.sqrt_sq (mul_nonneg hD160 hJ0)] at h
  have h4 : (∫ a, (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 ∂law D) ≤ D16 * J * K := by
    have h := integral_sq_mul_sq_le_sqrt_fourth (μ := law D) (fun a => δ a ^ 2 * H a ^ 2) B
      (hInt (fun A => (A.oscillation q ^ 2 * A.cutoffHeight ^ 2) ^ 4)) (hIntB 4)
    exact h.trans (mul_le_mul_of_nonneg_right hrootM4 hK0)
  have hi1 : Integrable (fun a => δ a ^ 2 * B a ^ 2 / ν ^ 2) (law D) :=
    (hInt (fun A => A.oscillation q ^ 2 * ‖A.oldMatrix ν hν t q‖ ^ 2)).div_const _
  have hi2 : Integrable (fun a => (δ a * H a ^ 2) ^ 2 * B a ^ 2 / (ν ^ 2 * s ^ 4)) (law D) :=
    (hInt (fun A => (A.oscillation q * A.cutoffHeight ^ 2) ^ 2 *
      ‖A.oldMatrix ν hν t q‖ ^ 2)).div_const _
  have hi3 : Integrable (fun a => (δ a ^ 2) ^ 2 * B a ^ 2 / ν ^ 4) (law D) :=
    (hInt (fun A => (A.oscillation q ^ 2) ^ 2 * ‖A.oldMatrix ν hν t q‖ ^ 2)).div_const _
  have hi4 : Integrable (fun a => (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 / (ν ^ 4 * s ^ 4))
      (law D) :=
    (hInt (fun A => (A.oscillation q ^ 2 * A.cutoffHeight ^ 2) ^ 2 *
      ‖A.oldMatrix ν hν t q‖ ^ 2)).div_const _
  have hRval : (∫ a, R a ∂law D) =
      2304 * ((∫ a, δ a ^ 2 * B a ^ 2 ∂law D) / ν ^ 2 +
        (∫ a, (δ a * H a ^ 2) ^ 2 * B a ^ 2 ∂law D) / (ν ^ 2 * s ^ 4) +
        (∫ a, (δ a ^ 2) ^ 2 * B a ^ 2 ∂law D) / ν ^ 4 +
        (∫ a, (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 ∂law D) / (ν ^ 4 * s ^ 4)) := by
    dsimp only [R]
    rw [integral_const_mul]
    erw [integral_add ((hi1.add hi2).add hi3) hi4,
      integral_add (hi1.add hi2) hi3, integral_add hi1 hi2]
    simp only [integral_div]
  have h1' : (∫ a, δ a ^ 2 * B a ^ 2 ∂law D) / ν ^ 2 ≤ D8 * K / ν ^ 2 := by gcongr
  have h2' : (∫ a, (δ a * H a ^ 2) ^ 2 * B a ^ 2 ∂law D) / (ν ^ 2 * s ^ 4) ≤
      D8 * J * K / (ν ^ 2 * s ^ 4) := by gcongr
  have h3' : (∫ a, (δ a ^ 2) ^ 2 * B a ^ 2 ∂law D) / ν ^ 4 ≤ D16 * K / ν ^ 4 := by gcongr
  have h4' : (∫ a, (δ a ^ 2 * H a ^ 2) ^ 2 * B a ^ 2 ∂law D) / (ν ^ 4 * s ^ 4) ≤
      D16 * J * K / (ν ^ 4 * s ^ 4) := by gcongr
  change (∫ a, F a ∂law D) ≤ changedCellTileMomentBound ν s
    (∫ a, δ a ^ 8 ∂law D) (∫ a, δ a ^ 16 ∂law D)
    (∫ a, H a ^ 16 ∂law D) (∫ a, B a ^ 4 ∂law D)
  rw [hRval] at htotal
  exact htotal.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add h1' h2') h3') h4') (by norm_num))

/-- Ordinary Cauchy--Schwarz for a nonnegative product. -/
theorem integral_mul_le_sqrt_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a)
    (hf : Integrable (fun a => f a ^ 2) μ) (hg : Integrable (fun a => g a ^ 2) μ) :
    (∫ a, f a * g a ∂μ) ≤ Real.sqrt (∫ a, f a ^ 2 ∂μ) * Real.sqrt (∫ a, g a ^ 2 ∂μ) := by
  have hmajor : ∀ᵐ a ∂μ, |f a * g a| ≤ Real.sqrt (f a ^ 2) * Real.sqrt (g a ^ 2) := by
    filter_upwards [] with a
    rw [Real.sqrt_sq (hf0 a), Real.sqrt_sq (hg0 a), abs_of_nonneg (mul_nonneg (hf0 a) (hg0 a))]
  have h := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    (e := fun a => f a * g a) hf hg
    (ae_of_all _ fun a => sq_nonneg _) (ae_of_all _ fun a => sq_nonneg _) hmajor
  rw [abs_of_nonneg (integral_nonneg fun a => mul_nonneg (hf0 a) (hg0 a))] at h
  exact h

/-- The exact `L²`--`L⁸` interpolation at order four, in cubic form:
`(E X⁴)³ ≤ (E X²)² E X⁸`. -/
theorem integral_fourth_cubed_le_second_sq_eighth {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (X : α → ℝ) (hX0 : ∀ a, 0 ≤ X a)
    (hX2 : Integrable (fun a => X a ^ 2) μ)
    (hX4 : Integrable (fun a => X a ^ 4) μ)
    (hX6 : Integrable (fun a => X a ^ 6) μ)
    (hX8 : Integrable (fun a => X a ^ 8) μ) :
    (∫ a, X a ^ 4 ∂μ) ^ 3 ≤ (∫ a, X a ^ 2 ∂μ) ^ 2 * (∫ a, X a ^ 8 ∂μ) := by
  have h13 : Integrable (fun a => (X a ^ 3) ^ 2) μ := by
    convert hX6 using 1
    funext a
    ring
  have h24 : Integrable (fun a => (X a ^ 2) ^ 2) μ := by
    convert hX4 using 1
    funext a
    ring
  have h28 : Integrable (fun a => (X a ^ 4) ^ 2) μ := by
    convert hX8 using 1
    funext a
    ring
  have hfirst : (∫ a, X a ^ 4 ∂μ) ≤
      Real.sqrt (∫ a, X a ^ 2 ∂μ) * Real.sqrt (∫ a, X a ^ 6 ∂μ) := by
    have h := integral_mul_le_sqrt_sq (μ := μ) X (fun a => X a ^ 3) hX0
      (fun a => pow_nonneg (hX0 a) _) hX2 h13
    have hp (a) : X a * X a ^ 3 = X a ^ 4 := by ring
    have hp6 (a) : (X a ^ 3) ^ 2 = X a ^ 6 := by ring
    simpa only [hp, hp6] using h
  have hsecond : (∫ a, X a ^ 6 ∂μ) ≤
      Real.sqrt (∫ a, X a ^ 4 ∂μ) * Real.sqrt (∫ a, X a ^ 8 ∂μ) := by
    have h := integral_mul_le_sqrt_sq (μ := μ) (fun a => X a ^ 2) (fun a => X a ^ 4)
      (fun a => pow_nonneg (hX0 a) _) (fun a => pow_nonneg (hX0 a) _) h24 h28
    have hp (a) : X a ^ 2 * X a ^ 4 = X a ^ 6 := by ring
    have hp2 (a) : (X a ^ 2) ^ 2 = X a ^ 4 := by ring
    have hp4 (a) : (X a ^ 4) ^ 2 = X a ^ 8 := by ring
    simpa only [hp, hp2, hp4] using h
  have hI20 : 0 ≤ ∫ a, X a ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
  have hI40 : 0 ≤ ∫ a, X a ^ 4 ∂μ := integral_nonneg fun a => by positivity
  have hI60 : 0 ≤ ∫ a, X a ^ 6 ∂μ := integral_nonneg fun a => by positivity
  have hI80 : 0 ≤ ∫ a, X a ^ 8 ∂μ := integral_nonneg fun a => by positivity
  have hfirstsq : (∫ a, X a ^ 4 ∂μ) ^ 2 ≤ (∫ a, X a ^ 2 ∂μ) * (∫ a, X a ^ 6 ∂μ) := by
    have h := (sq_le_sq₀ hI40 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hfirst
    rw [mul_pow, Real.sq_sqrt hI20, Real.sq_sqrt hI60] at h
    exact h
  have hsecondsq : (∫ a, X a ^ 6 ∂μ) ^ 2 ≤ (∫ a, X a ^ 4 ∂μ) * (∫ a, X a ^ 8 ∂μ) := by
    have h := (sq_le_sq₀ hI60 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hsecond
    rw [mul_pow, Real.sq_sqrt hI40, Real.sq_sqrt hI80] at h
    exact h
  have hchain : (∫ a, X a ^ 4 ∂μ) ^ 4 ≤
      (∫ a, X a ^ 4 ∂μ) * ((∫ a, X a ^ 2 ∂μ) ^ 2 * (∫ a, X a ^ 8 ∂μ)) := by
    calc
      (∫ a, X a ^ 4 ∂μ) ^ 4 = ((∫ a, X a ^ 4 ∂μ) ^ 2) ^ 2 := by ring
      _ ≤ ((∫ a, X a ^ 2 ∂μ) * (∫ a, X a ^ 6 ∂μ)) ^ 2 :=
        (sq_le_sq₀ (sq_nonneg _) (mul_nonneg hI20 hI60)).mpr hfirstsq
      _ = (∫ a, X a ^ 2 ∂μ) ^ 2 * (∫ a, X a ^ 6 ∂μ) ^ 2 := by ring
      _ ≤ (∫ a, X a ^ 2 ∂μ) ^ 2 * ((∫ a, X a ^ 4 ∂μ) * (∫ a, X a ^ 8 ∂μ)) :=
        mul_le_mul_of_nonneg_left hsecondsq (sq_nonneg _)
      _ = (∫ a, X a ^ 4 ∂μ) * ((∫ a, X a ^ 2 ∂μ) ^ 2 * (∫ a, X a ^ 8 ∂μ)) := by ring
  by_cases hzero : (∫ a, X a ^ 4 ∂μ) = 0
  · rw [hzero]
    have hnon : 0 ≤ (∫ a, X a ^ 2 ∂μ) ^ 2 * (∫ a, X a ^ 8 ∂μ) :=
      mul_nonneg (sq_nonneg _) hI80
    norm_num [hnon]
  · have hpos : 0 < ∫ a, X a ^ 4 ∂μ := lt_of_le_of_ne hI40 (Ne.symm hzero)
    apply le_of_mul_le_mul_left (a := ∫ a, X a ^ 4 ∂μ) ?_ hpos
    nlinarith only [hchain]

/-- Actual old-average `L²`--`L⁸` interpolation on both checkerboard phases. -/
theorem integral_cumulativeChangedCell_oldAverage_fourth_cubed_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
      ν hν t - 1‖ ^ 4 ∂law D) ^ 3 ≤
    (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
      ν hν t - 1‖ ^ 2 ∂law D) ^ 2 *
    (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
      ν hν t - 1‖ ^ 8 ∂law D) := by
  let Z := fun a => cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a
  let X := fun a => ‖(Z a).oldAverage ν hν t - 1‖
  have hInt (k : ℕ) : Integrable (fun a => X a ^ k) (law D) :=
    integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
      (fun A => ‖A.oldAverage ν hν t - 1‖ ^ k)
  exact integral_fourth_cubed_le_second_sq_eighth X (fun a => norm_nonneg _)
    (hInt 2) (hInt 4) (hInt 6) (hInt 8)

/-- Numerical absorption of the exact joint gauge majorant.  This is a bound
on a squared second moment, not an unsupported square-root estimate. -/
theorem changedCellGaugeMomentBound_le_log
    (s K IH IX : ℝ) (hs : 1 ≤ s) (hlog : 1 ≤ Real.log s)
    (hlogscale : (Real.log s) ^ 4 ≤ s ^ 2) (hK : 1 ≤ K)
    (hH : Real.sqrt (Real.sqrt IH) ≤ K * (Real.log s) ^ 4)
    (hX : Real.sqrt IX ≤ 1) :
    changedCellGaugeMomentBound s IH IX ≤
      147456 * K ^ 2 * (Real.log s) ^ 4 / s ^ 2 := by
  let L := Real.log s
  let l := L ^ 4
  let J := Real.sqrt (Real.sqrt IH)
  let A := Real.sqrt IX
  have hs0 : 0 < s := by linarith
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hL1 : 1 ≤ L := hlog
  have hl1 : 1 ≤ l := by dsimp [l]; exact one_le_pow₀ hL1
  have hK0 : 0 ≤ K := by linarith
  have hJ0 : 0 ≤ J := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hKl : K * l ≤ K ^ 2 * l := by
    have := mul_le_mul_of_nonneg_right (show K ≤ K ^ 2 by nlinarith) hl0
    simpa only [pow_two] using this
  have hJ : J ≤ K ^ 2 * l := hH.trans hKl
  have hJ2 : J ^ 2 ≤ (K * l) ^ 2 :=
    (sq_le_sq₀ hJ0 (mul_nonneg hK0 hl0)).mpr hH
  have hls : l ^ 2 / s ^ 4 ≤ l / s ^ 2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < s ^ 4) (by positivity : 0 < s ^ 2)).2
    have hfactor : 0 ≤ l * s ^ 2 * (s ^ 2 - l) :=
      mul_nonneg (mul_nonneg hl0 (sq_nonneg s)) (sub_nonneg.mpr hlogscale)
    nlinarith only [hfactor]
  have hterm1 : J / s ^ 2 ≤ K ^ 2 * l / s ^ 2 := by gcongr
  have hterm2 : J ^ 2 / s ^ 4 ≤ K ^ 2 * l / s ^ 2 := by
    calc
      J ^ 2 / s ^ 4 ≤ (K * l) ^ 2 / s ^ 4 := by gcongr
      _ = K ^ 2 * (l ^ 2 / s ^ 4) := by ring
      _ ≤ K ^ 2 * (l / s ^ 2) := mul_le_mul_of_nonneg_left hls (sq_nonneg K)
      _ = K ^ 2 * l / s ^ 2 := by ring
  have hJA : J * A ≤ K ^ 2 * l := by
    calc
      J * A ≤ J * 1 := mul_le_mul_of_nonneg_left hX hJ0
      _ = J := mul_one _
      _ ≤ K ^ 2 * l := hJ
  have hterm3 : J * A / s ^ 2 ≤ K ^ 2 * l / s ^ 2 := by gcongr
  have hJ2A : J ^ 2 * A ≤ (K * l) ^ 2 := by
    calc
      J ^ 2 * A ≤ J ^ 2 * 1 := mul_le_mul_of_nonneg_left hX (sq_nonneg J)
      _ = J ^ 2 := mul_one _
      _ ≤ (K * l) ^ 2 := hJ2
  have hterm4 : J ^ 2 * A / s ^ 4 ≤ K ^ 2 * l / s ^ 2 := by
    calc
      J ^ 2 * A / s ^ 4 ≤ (K * l) ^ 2 / s ^ 4 := by gcongr
      _ = K ^ 2 * (l ^ 2 / s ^ 4) := by ring
      _ ≤ K ^ 2 * (l / s ^ 2) := mul_le_mul_of_nonneg_left hls (sq_nonneg K)
      _ = K ^ 2 * l / s ^ 2 := by ring
  change 36864 * (J / s ^ 2 + J ^ 2 / s ^ 4 + J * A / s ^ 2 + J ^ 2 * A / s ^ 4) ≤ _
  have hsum := add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
  calc
    _ ≤ 36864 * ((K ^ 2 * l / s ^ 2) + (K ^ 2 * l / s ^ 2) +
        (K ^ 2 * l / s ^ 2) + (K ^ 2 * l / s ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 147456 * K ^ 2 * l / s ^ 2 := by ring

/-- Numerical absorption of the accepted native old-average right-hand side.
The mixing and near-cell inequalities are kept separate; neither is relabelled
as a proof of coupling or of the `celavp` statistics. -/
theorem nativeContiguousOldAverageBound_le_squareScale
    (Cb Cm Cf L s Crate T N α d CM CN : ℝ)
    (hCM : 0 ≤ CM) (hCN : 0 ≤ CN)
    (hMix : 26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) +
      2 * Crate ^ (1 - 2 / (4 : ℝ)) *
        (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
      (T / N) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2)) ≤
        CM * ((Real.log s) ^ 4 / s ^ 2))
    (hNear : ((Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) / N ^ 2) ^ 2 ≤
      CN * ((Real.log s) ^ 4 / s ^ 2)) :
    nativeContiguousOldAverageBound Cb Cm Cf L s Crate T N α d ≤
      131072 * (1 + CM + CN) * (d ^ 2 + (Real.log s) ^ 4 / s ^ 2) := by
  let q := (Real.log s) ^ 4 / s ^ 2
  let Y := (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) / N ^ 2
  let M := 26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) +
    2 * Crate ^ (1 - 2 / (4 : ℝ)) *
      (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
    (T / N) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hM : M ≤ CM * q := hMix
  have hY : Y ^ 2 ≤ CN * q := hNear
  have hmean : (d / 2 + Y) ^ 2 ≤ d ^ 2 / 2 + 2 * Y ^ 2 := by
    nlinarith [sq_nonneg (d / 2 - Y)]
  have hadd : M + (d / 2 + Y) ^ 2 ≤ CM * q + (d ^ 2 / 2 + 2 * (CN * q)) := by
    apply add_le_add hM
    nlinarith only [hmean, hY]
  change 65536 * (M + (d / 2 + Y) ^ 2) ≤ _
  calc
    _ ≤ 65536 * (CM * q + (d ^ 2 / 2 + 2 * (CN * q))) :=
      mul_le_mul_of_nonneg_left hadd (by norm_num)
    _ ≤ 131072 * (1 + CM + CN) * (d ^ 2 + q) := by
      have hCMq : 0 ≤ CM * q := mul_nonneg hCM hq0
      have hCNq : 0 ≤ CN * q := mul_nonneg hCN hq0
      have hCMd : 0 ≤ CM * d ^ 2 := mul_nonneg hCM (sq_nonneg d)
      have hCNd : 0 ≤ CN * d ^ 2 := mul_nonneg hCN (sq_nonneg d)
      nlinarith

end
end SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Moments
