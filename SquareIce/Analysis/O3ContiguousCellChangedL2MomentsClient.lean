/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellChangedL2Moments

/-! Numerical clients of the actual changed-cell joint-moment estimates. -/

open scoped BigOperators InnerProductSpace ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2MomentsClient

open SquareIce SquareIce.Environment Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Moments
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- A uniform cap on the four exact tile-moment majorants gives the same cap
for the actual residual `e_V`, with no cardinality factor. -/
theorem integral_cumulativeChangedCell_residualError_sq_le_of_tileMomentBound
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t K : ℝ)
    (hTile : ∀ q : Fin N × Fin N,
      changedCellTileMomentBound ν s
        (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation q ^ 8 ∂law D)
        (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation q ^ 16 ∂law D)
        (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 16 ∂law D)
        (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldMatrix
          ν hν t q‖ ^ 4 ∂law D) ≤ K) :
    (∫ a, ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).residualError
      (s := s) hν t) ^ 2 ∂law D) ≤ K := by
  apply integral_cumulativeChangedCell_residualError_sq_le_of_tile_cap
    D hfinite oldCut newCut N r hN hr hν t K
  intro q
  exact (integral_cumulativeChangedCell_tileResidual_sq_le_moments
    D hfinite oldCut newCut N r hN hr hν hs t q).trans (hTile q)

/-- A unit-scale condition on the actual old-average second and eighth moments
discharges the fourth-moment square-root premise used by the gauge. -/
theorem sqrt_integral_cumulativeChangedCell_oldAverage_four_le_one
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν : ℝ} (hν : 0 < ν) (t : ℝ)
    (hSmall : (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
      ν hν t - 1‖ ^ 2 ∂law D) ^ 2 *
      (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
        ν hν t - 1‖ ^ 8 ∂law D) ≤ 1) :
    Real.sqrt (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
      ν hν t - 1‖ ^ 4 ∂law D) ≤ 1 := by
  let X4 := ∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
    ν hν t - 1‖ ^ 4 ∂law D
  have hinterp : X4 ^ 3 ≤ 1 :=
    (integral_cumulativeChangedCell_oldAverage_fourth_cubed_le
      D hfinite oldCut newCut N r hN hr hν t).trans hSmall
  have hX40 : 0 ≤ X4 := integral_nonneg fun a => by positivity
  have hX4le : X4 ≤ 1 := by
    by_contra hn
    have hgt : 1 < X4 := lt_of_not_ge hn
    have hpos : 0 < X4 := by linarith
    have hstep : X4 < X4 ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hgt (sq_pos_of_pos hpos)
    have hcube : 1 < X4 ^ 3 := by nlinarith
    exact (not_lt_of_ge hinterp) hcube
  have hroot := Real.sqrt_le_sqrt hX4le
  simpa only [Real.sqrt_one] using hroot

/-- Explicit constant in the final squared-moment/root absorption. -/
noncomputable def changedCellFinalConstant (CA CE K : ℝ) : ℝ :=
  3 * (1 + CA + 147456 * K ^ 2 + CE)

/-- Literal matrix second-moment root absorption.  The premises are precisely
its old-average second moment, old-average fourth moment, eighth height moment
and residual second moment on the actual two-phase law. -/
theorem sqrt_integral_cumulativeChangedCell_normalizedMatrix_sub_one_le_log
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (d CA CE K : ℝ)
    (hd : 0 ≤ d) (hs1 : 1 ≤ s) (hlog : 1 ≤ Real.log s)
    (hlogscale : (Real.log s) ^ 4 ≤ s ^ 2)
    (hCA : 0 ≤ CA) (hCE : 0 ≤ CE) (hK : 1 ≤ K)
    (hOld : (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
      ν hν t - 1‖ ^ 2 ∂law D) ≤ CA * (d ^ 2 + (Real.log s) ^ 4 / s ^ 2))
    (hH : Real.sqrt (Real.sqrt (∫ a,
      (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 8
        ∂law D)) ≤ K * (Real.log s) ^ 4)
    (hOld4 : Real.sqrt (∫ a,
      ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
        ν hν t - 1‖ ^ 4 ∂law D) ≤ 1)
    (hE : (∫ a, ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).residualError
      (s := s) hν t) ^ 2 ∂law D) ≤ CE * ((Real.log s) ^ 4 / s ^ 2)) :
    Real.sqrt (∫ a, ‖normalizedCellMatrix4
      (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
      (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).newField
      ν hν t - 1‖ ^ 2 ∂law D) ≤
        changedCellFinalConstant CA CE K * (d + (Real.log s) ^ 2 / s) := by
  let Z := fun a => cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a
  let V := largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)
  let I := ∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ∂law D
  let X2 := ∫ a, ‖(Z a).oldAverage ν hν t - 1‖ ^ 2 ∂law D
  let G2 := ∫ a, (24 * ((Z a).cutoffHeight / s + (Z a).cutoffHeight ^ 2 / s ^ 2) *
    ((Z a).oldAverage ν hν t).trace) ^ 2 ∂law D
  let E2 := ∫ a, ((Z a).residualError (s := s) hν t) ^ 2 ∂law D
  let q := (Real.log s) ^ 4 / s ^ 2
  let u := (Real.log s) ^ 2 / s
  let C := changedCellFinalConstant CA CE K
  have hbase : I ≤ 3 * (X2 + G2 + E2) := by
    exact integral_cumulativeChangedCell_normalizedMatrix_sub_one_sq_le
      D hfinite oldCut newCut N r hN hr hν hs ht hts
  have hg0 : G2 ≤ changedCellGaugeMomentBound s
      (∫ a, (Z a).cutoffHeight ^ 8 ∂law D)
      (∫ a, ‖(Z a).oldAverage ν hν t - 1‖ ^ 4 ∂law D) := by
    exact integral_cumulativeChangedCell_gauge_sq_le_jointMoment
      D hfinite oldCut newCut N r hN hr hν hs t
  have hg : G2 ≤ 147456 * K ^ 2 * q := by
    have h := hg0.trans (changedCellGaugeMomentBound_le_log s K _ _
      hs1 hlog hlogscale hK hH hOld4)
    simpa only [q, mul_div] using h
  have hOld' : X2 ≤ CA * (d ^ 2 + q) := hOld
  have hE' : E2 ≤ CE * q := hE
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have huSq : u ^ 2 = q := by dsimp [u, q]; ring
  have hC0 : 0 < C := by dsimp [C, changedCellFinalConstant]; positivity
  have hC1 : 1 ≤ C := by
    dsimp [C, changedCellFinalConstant]
    nlinarith [sq_nonneg K]
  have hCC : C ≤ C ^ 2 := by
    have := mul_nonneg hC0.le (sub_nonneg.mpr hC1)
    nlinarith
  have hCd : 3 * CA ≤ C ^ 2 := by
    have hle : 3 * CA ≤ C := by
      dsimp [C, changedCellFinalConstant]
      nlinarith [sq_nonneg K]
    exact hle.trans hCC
  have hCq : 3 * (CA + 147456 * K ^ 2 + CE) ≤ C ^ 2 := by
    have hle : 3 * (CA + 147456 * K ^ 2 + CE) ≤ C := by
      dsimp [C, changedCellFinalConstant]
      norm_num
    exact hle.trans hCC
  have hsum : X2 + G2 + E2 ≤ CA * (d ^ 2 + q) + 147456 * K ^ 2 * q + CE * q :=
    add_le_add (add_le_add hOld' hg) hE'
  have hsq : I ≤ (C * (d + u)) ^ 2 := by
    calc
      I ≤ 3 * (CA * (d ^ 2 + q) + 147456 * K ^ 2 * q + CE * q) :=
        hbase.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
      _ ≤ C ^ 2 * (d ^ 2 + q) := by
        have hd0 : 0 ≤ d ^ 2 := sq_nonneg d
        have hq0 : 0 ≤ q := by dsimp [q]; positivity
        have hleft := mul_le_mul_of_nonneg_right hCd hd0
        have hright := mul_le_mul_of_nonneg_right hCq hq0
        nlinarith only [hleft, hright]
      _ = C ^ 2 * (d ^ 2 + u ^ 2) := by rw [huSq]
      _ ≤ (C * (d + u)) ^ 2 := by
        have hdu : 0 ≤ d * u := mul_nonneg hd hu0
        nlinarith [sq_nonneg C]
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (mul_nonneg hC0.le (add_nonneg hd hu0))] at hroot
  exact hroot

/-- Operator-valued changed-cell `herror`, after the same literal numerical
absorption.  The factor `16` is the square root of the established `256`
matrix/operator comparison, not a new scale loss. -/
theorem integral_cumulativeChangedCell_normalizedCoarse_sub_one_sq_le_final_log
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (d CA CE K : ℝ)
    (hd : 0 ≤ d) (hs1 : 1 ≤ s) (hlog : 1 ≤ Real.log s)
    (hlogscale : (Real.log s) ^ 4 ≤ s ^ 2)
    (hCA : 0 ≤ CA) (hCE : 0 ≤ CE) (hK : 1 ≤ K)
    (hOld : (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
      ν hν t - 1‖ ^ 2 ∂law D) ≤ CA * (d ^ 2 + (Real.log s) ^ 4 / s ^ 2))
    (hH : Real.sqrt (Real.sqrt (∫ a,
      (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 8
        ∂law D)) ≤ K * (Real.log s) ^ 4)
    (hOld4 : Real.sqrt (∫ a,
      ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldAverage
        ν hν t - 1‖ ^ 4 ∂law D) ≤ 1)
    (hE : (∫ a, ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).residualError
      (s := s) hν t) ^ 2 ∂law D) ≤ CE * ((Real.log s) ^ 4 / s ^ 2)) :
    (∫ a, ‖normalizedCellCoarse
      (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr))
      (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).newField
      ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
      (16 * changedCellFinalConstant CA CE K * (d + (Real.log s) ^ 2 / s)) ^ 2 := by
  let Z := fun a => cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a
  let V := largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)
  let I := ∫ a, ‖normalizedCellMatrix4 V (Z a).newField ν hν t - 1‖ ^ 2 ∂law D
  let R := changedCellFinalConstant CA CE K * (d + (Real.log s) ^ 2 / s)
  have hroot : Real.sqrt I ≤ R := by
    exact sqrt_integral_cumulativeChangedCell_normalizedMatrix_sub_one_le_log
      D hfinite oldCut newCut N r hN hr hν hs ht hts d CA CE K
      hd hs1 hlog hlogscale hCA hCE hK hOld hH hOld4 hE
  have hC0 : 0 < changedCellFinalConstant CA CE K := by
    dsimp [changedCellFinalConstant]
    positivity
  have hu0 : 0 ≤ (Real.log s) ^ 2 / s := by positivity
  have hR0 : 0 ≤ R := mul_nonneg hC0.le (add_nonneg hd hu0)
  have hI0 : 0 ≤ I := integral_nonneg fun a => sq_nonneg _
  have hI : I ≤ R ^ 2 := by
    calc
      I = (Real.sqrt I) ^ 2 := (Real.sq_sqrt hI0).symm
      _ ≤ R ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hR0).mpr hroot
  have hop : (∫ a, ‖normalizedCellCoarse V (Z a).newField ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ 256 * I := by
    exact integral_cumulativeChangedCell_normalizedCoarse_sq_le_256_matrix
      D hfinite oldCut newCut N r hN hr ν hν t
  have hmain : (∫ a, ‖normalizedCellCoarse V (Z a).newField ν hν t -
      ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ (16 * R) ^ 2 := by
    calc
      _ ≤ 256 * I := hop
      _ ≤ 256 * R ^ 2 := mul_le_mul_of_nonneg_left hI (by norm_num)
      _ = (16 * R) ^ 2 := by ring
  simpa only [R, mul_assoc] using hmain

end
end SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2MomentsClient
