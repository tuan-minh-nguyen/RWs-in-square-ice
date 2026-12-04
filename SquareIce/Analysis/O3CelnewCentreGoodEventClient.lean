/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewCentreGeometryClient

/-!
# Literal simultaneous good-event client at the actual nested centres

This is the probability half of the actual centre client.  It keeps the native
old-average fourth moments and residual second moments as inputs and applies the
already proved numerical union absorption.  No `celsmall` or `celavp` estimate
is asserted by this file.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct
open Finset MeasureTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect

namespace SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient

open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The actual nested family with regularized values at the iterated tile base
faces. -/
noncomputable def actualNestedAnchoredChangedCellFamily
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) :=
  actualNestedChangedCellFamily D hfinite oldCut newCut N M a r hN hM ha hr
    (phaseRegularizedCentres D hfinite I s η (nestedTileBasePoint N M a r hN hM ha hr))

/-- The fair-phase maximum on the exact ambient anchored square. -/
noncomputable def anchoredPhaseRegularizedHeight
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N M a r : ℕ) (hN : 0 < N) (hM : 0 < M) (ha : 0 < a) (hr : 0 < r)
    (aω : Ω) : ℝ :=
  phaseRegularizedHeight D hfinite I s η (anchoredLatticeSquare (N * (M * (a * r))))
    (anchoredLatticeSquare_nonempty (Nat.mul_pos hN (Nat.mul_pos hM (Nat.mul_pos ha hr)))) aω.1

/-- The simultaneous good event on the actual centred native family. -/
def actualNestedAnchoredCelnewGoodEvent
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    {sbar : ℝ} (ν : ℝ) (hν : 0 < ν) (t : ℝ) (d Hcap : ℝ) : Set Ω :=
  actualNestedCelnewGoodEvent D hfinite oldCut newCut N M a r hN hM ha hr
    (phaseRegularizedCentres D hfinite I s η (nestedTileBasePoint N M a r hN hM ha hr))
    (anchoredPhaseRegularizedHeight D hfinite I s η N M a r hN hM ha hr)
    (s := sbar) ν hν t d Hcap

/-- Literal `C*sbar⁻¹^12` good-event complement estimate on the actual nested
regularized-centre family. -/
theorem actualNestedAnchored_good_compl_le_const_inv_pow_twelve
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    {ν sbar : ℝ} (hν : 0 < ν) (hs : 1 ≤ sbar) (t d : ℝ)
    {Hcap c CH CA CE K : ℝ}
    (hCH : 0 ≤ CH) (hCA : 0 ≤ CA) (hCE : 0 ≤ CE) (hK : 0 ≤ K)
    (hcard : (((N * M : ℕ) : ℝ)) ^ 2 ≤ K * sbar ^ 46)
    (hc : 58 ≤ c * Real.log sbar)
    (hHtail : (law D).real {aω | Hcap < anchoredPhaseRegularizedHeight
      D hfinite I s η N M a r hN hM ha hr aω} ≤
      CH * Real.exp (-c * (Real.log sbar) ^ 2))
    (hAint : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      Integrable (fun aω => ‖(actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oldAverage
          ν hν t - celnewMeanMatrix d‖ ^ 4) (law D))
    (hAmom : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (∫ aω, ‖(actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oldAverage
          ν hν t - celnewMeanMatrix d‖ ^ 4 ∂law D) ≤ CA * sbar⁻¹ ^ 400)
    (hEint : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      Integrable (fun aω => (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).residualError
          (s := sbar) hν t ^ 2) (law D))
    (hEmom : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (∫ aω, (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).residualError
          (s := sbar) hν t ^ 2 ∂law D) ≤ CE * sbar⁻¹ ^ 198) :
    (law D).real (actualNestedAnchoredCelnewGoodEvent D hfinite I s η oldCut newCut
      N M a r hN hM ha hr (sbar := sbar) ν hν t d Hcap)ᶜ ≤
      (CH + K * (256 * CA + 16 * CE)) * sbar⁻¹ ^ 12 := by
  exact actualNested_good_compl_le_const_inv_pow_twelve D hfinite oldCut newCut N M a r
    hN hM ha hr (phaseRegularizedCentres D hfinite I s η
      (nestedTileBasePoint N M a r hN hM ha hr))
    (anchoredPhaseRegularizedHeight D hfinite I s η N M a r hN hM ha hr)
    hν hs t d hCH hCA hCE hK hcard hc hHtail hAint hAmom hEint hEmom

end
end SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
