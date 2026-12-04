/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewNestedNativeHeightTail

/-!
# Native height-tail consumer for the simultaneous nested good event

The native logarithmic-exponential tail discharges the global-height premise
of `actualNestedAnchored_good_compl_le_const_inv_pow_twelve`.  The exact
old-average fourth-moment and residual second-moment decay inputs are retained;
no oscillation bound, old-matrix statistic, or unconditional `celnewgd` claim
is manufactured.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewNestedNativeHeightTail.Client

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeHeightTail
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Simultaneous nested good-event control with the native height tail already
 instantiated.  Only the old-average and residual quantitative statistics
 remain as explicit inputs, together with the original scale/cardinality
 conditions and the retained coherent/crossing interfaces. -/
theorem exists_actualNestedAnchored_good_compl_inv_pow_twelve_of_moment_caps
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
      ∀ {ν : ℝ} (hν : 0 < ν), ∀ (t d : ℝ) {CA CE K : ℝ},
      0 ≤ CA → 0 ≤ CE → 0 ≤ K →
      (((N * M : ℕ) : ℝ)) ^ 2 ≤ K * R ^ 46 →
      58 ≤ c * Real.log R →
      (∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
        (∫ aω, ‖(actualNestedAnchoredChangedCellFamily
          D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oldAverage
            ν hν t - celnewMeanMatrix d‖ ^ 4 ∂law D) ≤ CA * R⁻¹ ^ 400) →
      (∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
        (∫ aω, (actualNestedAnchoredChangedCellFamily
          D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).residualError
            (s := R) hν t ^ 2 ∂law D) ≤ CE * R⁻¹ ^ 198) →
      (law D).real (actualNestedAnchoredCelnewGoodEvent D hfinite I s η oldCut newCut
        N M a r hN hM ha hr (sbar := R) ν hν t d (CT * (1 + Real.log R) ^ 3))ᶜ ≤
        (CH + K * (256 * CA + 16 * CE)) * R⁻¹ ^ 12 := by
  obtain ⟨CT, CH, c, hCT, hCH, hc, htail⟩ :=
    exists_anchoredPhaseRegularizedHeight_exp_log_sq_tail D S E hcross hfinite
      N M a r hN hM ha hr CI CV hCI hCV
  refine ⟨CT, CH, c, hCT, hCH, hc, ?_⟩
  intro R hR I hI s η hIj hη hsum hIcard hVlog ν hν t d CA CE K hCA hCE hK
    hKcard hc58 hAmom hEmom
  apply actualNestedAnchored_good_compl_le_const_inv_pow_twelve
    D hfinite I s η oldCut newCut N M a r hN hM ha hr hν hR t d
    hCH hCA hCE hK hKcard hc58
    (htail R hR I hI s η hIj hη hsum hIcard hVlog)
  · intro qj
    exact integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
        (fun Z => ‖Z.oldAverage ν hν t - celnewMeanMatrix d‖ ^ 4)
  · exact hAmom
  · intro qj
    exact integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
        (fun Z => Z.residualError (s := R) hν t ^ 2)
  · exact hEmom

end
end SquareIce.ComponentBandBridge.O3CelnewNestedNativeHeightTail.Client
