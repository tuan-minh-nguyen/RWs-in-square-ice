/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewCentreGeometry

/-!
# Downstream clients of the actual nested centre geometry

The first client removes the arbitrary centre/region premises from global
regularized-height domination.  The second is the existing literal `hAfine`
statement, now evaluated at the actual nested base faces.  A separate elementary
numerical lemma records a sufficient condition at the manuscript's cubic
logarithmic cap; it does not choose any missing statistical constants.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct
open Finset MeasureTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect

namespace SquareIce.ComponentBandBridge.O3CelnewCentreGeometry.Client

open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ChangingCellRecursion
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.CellIsotropy
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Explicit actual-centre/global-height domination on the zero-anchored
ambient square. -/
theorem actualNested_anchoredBase_cutoffHeight_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) :
    ∀ ω qj, (actualNestedChangedCellFamily D hfinite oldCut newCut N M a r
      hN hM ha hr (phaseRegularizedCentres D hfinite I s η
        (nestedTileBasePoint N M a r hN hM ha hr)) qj ω).cutoffHeight ≤
      phaseRegularizedHeight D hfinite I s η
        (anchoredLatticeSquare (N * (M * (a * r))))
        (anchoredLatticeSquare_nonempty
          (Nat.mul_pos hN (Nat.mul_pos hM (Nat.mul_pos ha hr)))) ω.1 := by
  exact actualNested_phaseRegularized_cutoffHeight_le D hfinite I s η
    oldCut newCut N M a r hN hM ha hr
    (nestedTileBasePoint N M a r hN hM ha hr)
    (anchoredLatticeSquare (N * (M * (a * r))))
    (anchoredLatticeSquare_nonempty
      (Nat.mul_pos hN (Nat.mul_pos hM (Nat.mul_pos ha hr))))
    (nestedTileBasePoint_mem N M a r hN hM ha hr)

/-- If `2000*Hcap ≤ s`, both terms in the good-event scale budget are at most
`1/2000`; squaring only makes the second one smaller. -/
lemma hscale_of_two_thousand_mul_cap_le {s Hcap : ℝ}
    (hs : 0 < s) (hH : 0 ≤ Hcap) (h : 2000 * Hcap ≤ s) :
    Hcap / s + Hcap ^ 2 / s ^ 2 ≤ 1 / 1000 := by
  have hratio : Hcap / s ≤ 1 / 2000 := by
    apply (div_le_iff₀ hs).2
    nlinarith
  have hratio0 : 0 ≤ Hcap / s := div_nonneg hH hs.le
  have hsq : (Hcap / s) ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 :=
    (sq_le_sq₀ hratio0 (by norm_num)).2 hratio
  calc
    Hcap / s + Hcap ^ 2 / s ^ 2 = Hcap / s + (Hcap / s) ^ 2 := by rw [div_pow]
    _ ≤ 1 / 2000 + (1 / 2000 : ℝ) ^ 2 := add_le_add hratio hsq
    _ ≤ 1 / 1000 := by norm_num

/-- The manuscript's cubic logarithmic cap has the required numerical scale
whenever the displayed explicit inequality holds. -/
lemma cubicLogCap_hscale {CT s : ℝ}
    (hCT : 0 ≤ CT) (hs : 1 ≤ s)
    (h : 2000 * CT * (1 + Real.log s) ^ 3 ≤ s) :
    (CT * (1 + Real.log s) ^ 3) / s +
      (CT * (1 + Real.log s) ^ 3) ^ 2 / s ^ 2 ≤ 1 / 1000 := by
  apply hscale_of_two_thousand_mul_cap_le (by linarith)
  · exact mul_nonneg hCT (pow_nonneg (by linarith [Real.log_nonneg hs]) 3)
  · simpa only [mul_assoc] using h

/-- Literal `celnewgd` upper comparison on all actual nested fine cells, with
centres evaluated at their genuine base faces and `Q_L` instantiated by the
ambient anchored square. -/
theorem actualNested_hAfine_anchoredBase_of_mem_good
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    {ν sbar : ℝ} (hν : 0 < ν) (hs : 0 < sbar) {t : ℝ}
    (ht : t ≠ 0) (hts : t ^ 2 = sbar⁻¹) {d Hcap : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (hscale : Hcap / sbar + Hcap ^ 2 / sbar ^ 2 ≤ 1 / 1000)
    (aω : Ω)
    (hgood : aω ∈ actualNestedCelnewGoodEvent D hfinite oldCut newCut N M a r
      hN hM ha hr (phaseRegularizedCentres D hfinite I s η
        (nestedTileBasePoint N M a r hN hM ha hr))
      (fun env => phaseRegularizedHeight D hfinite I s η
        (anchoredLatticeSquare (N * (M * (a * r))))
        (anchoredLatticeSquare_nonempty
          (Nat.mul_pos hN (Nat.mul_pos hM (Nat.mul_pos ha hr)))) env.1)
      (s := sbar) ν hν t d Hcap)
    (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2) :
    inner ℝ X (coarseOperator ν hν
      (streamOperator (smallSquare (a * r) (Nat.mul_pos ha hr))
        (restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) j
          (restrictTileFace N (M * (a * r)) hN
            (Nat.mul_pos hM (Nat.mul_pos ha hr)) q
            (actualCumulativeFineCell D hfinite newCut N M (a * r) hN hM
              (Nat.mul_pos ha hr) aω))))
      (datumConstant (smallSquare (a * r) (Nat.mul_pos ha hr)))
      (potZero (smallSquare (a * r) (Nat.mul_pos ha hr)))
      (solZero (smallSquare (a * r) (Nat.mul_pos ha hr))) X) ≤
      4 * (sbar * ‖WithLp.fst X‖ ^ 2 + sbar⁻¹ * ‖WithLp.snd X‖ ^ 2) := by
  exact actualNested_hAfine_phaseRegularized_of_mem_good D hfinite I s η
    oldCut newCut N M a r hN hM ha hr
    (nestedTileBasePoint N M a r hN hM ha hr)
    (anchoredLatticeSquare (N * (M * (a * r))))
    (anchoredLatticeSquare_nonempty
      (Nat.mul_pos hN (Nat.mul_pos hM (Nat.mul_pos ha hr))))
    (nestedTileBasePoint_mem N M a r hN hM ha hr)
    hν hs ht hts hd0 hd hscale hgood q j X

end
end SquareIce.ComponentBandBridge.O3CelnewCentreGeometry.Client
