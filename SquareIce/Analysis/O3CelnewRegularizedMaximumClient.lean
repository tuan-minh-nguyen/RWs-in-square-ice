import SquareIce.Analysis.O3CelnewRegularizedMaximum

/-!
# Changed-cell client of the actual regularized maximum

This file checks the exact consumer: the constructed phase-regularized centres
and global height discharge `hHdom` in `actualNested_hAfine_of_mem_good`.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct
open Finset MeasureTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect

namespace SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client

open SquareIce Components InfiniteVolume Environment
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.CellIsotropy
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Literal `hAfine` consequence with actual dyadic regularized centres.  The
formerly abstract global-height domination is proved from containment of the
centre positions in the maximizing region. -/
theorem actualNested_hAfine_phaseRegularized_of_mem_good
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (point : ((Fin N × Fin N) × (Fin M × Fin M)) → (Fin a × Fin a) → Lattice)
    (V : Finset Lattice) (hV : V.Nonempty)
    (hpoint : ∀ qj z, point qj z ∈ V)
    {ν sbar : ℝ} (hν : 0 < ν) (hs : 0 < sbar) {t : ℝ}
    (ht : t ≠ 0) (hts : t ^ 2 = sbar⁻¹) {d Hcap : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (hscale : Hcap / sbar + Hcap ^ 2 / sbar ^ 2 ≤ 1 / 1000)
    {ω : Ω}
    (hω : ω ∈ actualNestedCelnewGoodEvent D hfinite oldCut newCut N M a r
      hN hM ha hr (phaseRegularizedCentres D hfinite I s η point)
      (fun a => phaseRegularizedHeight D hfinite I s η V hV a.1)
      (s := sbar) ν hν t d Hcap)
    (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2) :
    inner ℝ X (coarseOperator ν hν
      (streamOperator (smallSquare (a * r) (Nat.mul_pos ha hr))
        (restrictTileFace M (a * r) hM (Nat.mul_pos ha hr) j
          (restrictTileFace N (M * (a * r)) hN
            (Nat.mul_pos hM (Nat.mul_pos ha hr)) q
            (actualCumulativeFineCell D hfinite newCut N M (a * r) hN hM
              (Nat.mul_pos ha hr) ω))))
      (datumConstant (smallSquare (a * r) (Nat.mul_pos ha hr)))
      (potZero (smallSquare (a * r) (Nat.mul_pos ha hr)))
      (solZero (smallSquare (a * r) (Nat.mul_pos ha hr))) X) ≤
      4 * (sbar * ‖WithLp.fst X‖ ^ 2 + sbar⁻¹ * ‖WithLp.snd X‖ ^ 2) := by
  apply actualNested_hAfine_of_mem_good D hfinite oldCut newCut N M a r hN hM ha hr
    (phaseRegularizedCentres D hfinite I s η point)
    (fun a => phaseRegularizedHeight D hfinite I s η V hV a.1)
    hν hs ht hts hd0 hd hscale
      (actualNested_phaseRegularized_cutoffHeight_le D hfinite I s η oldCut newCut
        N M a r hN hM ha hr point V hV hpoint) hω q j X

end
end SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client
