/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewNestedNativeMoments

/-!
# Logarithmic-exponential height tails on actual nested cells

The accepted regularized-maximum theorem already optimizes every even moment
and proves a logarithmic-exponential tail on the actual fair-phase law.  This
module instantiates it on the exact ambient anchored square and transports the
bound through the pointwise domination of each literal nested cutoff height.
No extra tail hypothesis, independence assumption, or fixed-moment proxy is
introduced.  The old-average and residual statistics needed by the good event
are not addressed here.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewNestedNativeHeightTail

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry.Client
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The exact fair-phase logarithmic-exponential tail on the ambient anchored
square used by every nested cell.  The constants are uniformly chosen from
`CI` and `CV`; both cardinality hypotheses remain explicit. -/
theorem exists_anchoredPhaseRegularizedHeight_exp_log_sq_tail
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N M a r : ℕ) (hN : 0 < N) (hM : 0 < M) (ha : 0 < a) (hr : 0 < r)
    (CI CV : ℝ) (hCI : 1 ≤ CI) (hCV : 1 ≤ CV) :
    ∃ CT CH c : ℝ, 0 < CT ∧ 0 ≤ CH ∧ 0 < c ∧ ∀ (R : ℝ), 1 ≤ R →
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      (I.card : ℝ) ≤ CI * (1 + Real.log R) →
      Real.logb 2 (2 + ((anchoredLatticeSquare (N * (M * (a * r)))).card : ℝ)) ≤
        CV * (1 + Real.log R) →
      (law D).real {aω | CT * (1 + Real.log R) ^ 3 <
        anchoredPhaseRegularizedHeight D hfinite I s η N M a r hN hM ha hr aω} ≤
        CH * Real.exp (-c * (Real.log R) ^ 2) := by
  obtain ⟨CT, CH, c, hCT, hCH, hc, htail⟩ :=
    exists_phaseRegularizedHeight_exp_log_sq_tail D S E hcross hfinite CI CV hCI hCV
  refine ⟨CT, CH, c, hCT, hCH, hc, ?_⟩
  intro R hR I hI s η hIj hη hsum hIcard hVlog
  let V := anchoredLatticeSquare (N * (M * (a * r)))
  let hV : V.Nonempty := anchoredLatticeSquare_nonempty
    (Nat.mul_pos hN (Nat.mul_pos hM (Nat.mul_pos ha hr)))
  exact htail R hR I hI s η hIj hη hsum V hV hIcard hVlog

/-- Every literal nested cutoff height has the same logarithmic-exponential
upper tail as the dominating fair-phase maximum.  The threshold and constants
do not depend on the nested cell index `qj`. -/
theorem exists_actualNestedAnchored_cutoffHeight_exp_log_sq_tail
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r) (CI CV : ℝ) (hCI : 1 ≤ CI) (hCV : 1 ≤ CV) :
    ∃ CT CH c : ℝ, 0 < CT ∧ 0 ≤ CH ∧ 0 < c ∧ ∀ (R : ℝ), 1 ≤ R →
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      (I.card : ℝ) ≤ CI * (1 + Real.log R) →
      Real.logb 2 (2 + ((anchoredLatticeSquare (N * (M * (a * r)))).card : ℝ)) ≤
        CV * (1 + Real.log R) →
      ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (law D).real {aω | CT * (1 + Real.log R) ^ 3 <
        (actualNestedAnchoredChangedCellFamily D hfinite I s η oldCut newCut N M a r
          hN hM ha hr qj aω).cutoffHeight} ≤
        CH * Real.exp (-c * (Real.log R) ^ 2) := by
  obtain ⟨CT, CH, c, hCT, hCH, hc, htail⟩ :=
    exists_anchoredPhaseRegularizedHeight_exp_log_sq_tail D S E hcross hfinite
      N M a r hN hM ha hr CI CV hCI hCV
  refine ⟨CT, CH, c, hCT, hCH, hc, ?_⟩
  intro R hR I hI s η hIj hη hsum hIcard hVlog qj
  have hsub : {aω | CT * (1 + Real.log R) ^ 3 <
      (actualNestedAnchoredChangedCellFamily D hfinite I s η oldCut newCut N M a r
        hN hM ha hr qj aω).cutoffHeight} ⊆
      {aω | CT * (1 + Real.log R) ^ 3 <
        anchoredPhaseRegularizedHeight D hfinite I s η N M a r hN hM ha hr aω} := by
    intro aω haω
    exact lt_of_lt_of_le haω (actualNested_anchoredBase_cutoffHeight_le D hfinite I s η
      oldCut newCut N M a r hN hM ha hr aω qj)
  exact (measureReal_mono hsub).trans (htail R hR I hI s η hIj hη hsum hIcard hVlog)

end
end SquareIce.ComponentBandBridge.O3CelnewNestedNativeHeightTail
