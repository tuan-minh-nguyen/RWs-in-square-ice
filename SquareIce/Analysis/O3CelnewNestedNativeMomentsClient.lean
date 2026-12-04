/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewNestedNativeMoments

/-!
# Conditional residual moments for the literal nested changed cells

The finite-range theorem supplies integrability of the exact residual and its
moment budget.  The remaining statistical inputs are deliberately visible:
fourth/eighth/sixteenth native oscillation moments, the sixteenth cutoff-height
moment, and fourth moments of the normalized old matrices.  This is a residual
second-moment bound, not `celsmall`, `celavp`, `celnewl2`, or the scale-specific
simultaneous good-event estimate.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.Client

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments
open SquareIce.ComponentBandBridge.O3CelnewResidualMoments
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The exact nested residual second moment is bounded by the explicit tile
moment cap.  No manuscript decay rate is inserted into any cap. -/
theorem integral_actualNestedAnchoredChangedCell_residualError_sq_le_of_moment_caps
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M))
    {ν sbar : ℝ} (hν : 0 < ν) (hs : 0 < sbar)
    (t K4 K8 K16 KH KB : ℝ)
    (hδ4 : ∀ q : Fin a × Fin a,
      (∫ aω, (actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 4 ∂law D) ≤ K4)
    (hδ8 : ∀ q : Fin a × Fin a,
      (∫ aω, (actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 8 ∂law D) ≤ K8)
    (hδ16 : ∀ q : Fin a × Fin a,
      (∫ aω, (actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 16 ∂law D) ≤ K16)
    (hH16 : (∫ aω, (actualNestedAnchoredChangedCellFamily D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ 16 ∂law D) ≤ KH)
    (hB4 : ∀ q : Fin a × Fin a,
      (∫ aω, ‖(actualNestedAnchoredChangedCellFamily D hfinite I s η
        oldCut newCut N M a r hN hM ha hr qj aω).oldMatrix
          ν hν t q‖ ^ 4 ∂law D) ≤ KB) :
    (∫ aω, ((actualNestedAnchoredChangedCellFamily D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj aω).residualError
        (s := sbar) hν t) ^ 2 ∂law D) ≤
      2304 * changedCellMomentCap ν sbar K4 K8 K16 KH KB := by
  let Z := fun aω => actualNestedAnchoredChangedCellFamily D hfinite I s η
    oldCut newCut N M a r hN hM ha hr qj aω
  have htile (q : Fin a × Fin a) :
      (∫ aω, changedCellTileMomentBudget (Z aω) q (s := sbar) hν t ∂law D) ≤
        changedCellMomentCap ν sbar K4 K8 K16 KH KB := by
    let δ : Ω → ℝ := fun aω => (Z aω).oscillation q
    let H : Ω → ℝ := fun aω => (Z aω).cutoffHeight
    let B : Ω → ℝ := fun aω => ‖(Z aω).oldMatrix ν hν t q‖
    have hiδ4 : Integrable (fun aω => δ aω ^ 4) (law D) :=
      integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
        (fun A => A.oscillation q ^ 4)
    have hiδ8 : Integrable (fun aω => δ aω ^ 8) (law D) :=
      integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
        (fun A => A.oscillation q ^ 8)
    have hiδ16 : Integrable (fun aω => δ aω ^ 16) (law D) :=
      integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
        (fun A => A.oscillation q ^ 16)
    have hiH16 : Integrable (fun aω => H aω ^ 16) (law D) :=
      integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
        (fun A => A.cutoffHeight ^ 16)
    have hiB4 : Integrable (fun aω => B aω ^ 4) (law D) :=
      integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
        (fun A => ‖A.oldMatrix ν hν t q‖ ^ 4)
    have h1 : (∫ aω, (δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 ∂law D) ≤
        (K4 / 2 + KB / 2) / ν ^ 2 := by
      rw [integral_div, integral_add (hiδ4.div_const 2) (hiB4.div_const 2),
        integral_div, integral_div]
      exact div_le_div_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (hδ4 q) (by norm_num : 0 ≤ (2 : ℝ)))
          (div_le_div_of_nonneg_right (hB4 q) (by norm_num : 0 ≤ (2 : ℝ))))
        (sq_nonneg ν)
    have h2 : (∫ aω, (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) /
        (ν ^ 2 * sbar ^ 4) ∂law D) ≤ (K8 / 4 + KH / 4 + KB / 2) / (ν ^ 2 * sbar ^ 4) := by
      rw [integral_div]
      have hadd : (∫ aω, δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2 ∂law D) =
          (∫ aω, (δ aω ^ 8 / 4 + H aω ^ 16 / 4) ∂law D) + ∫ aω, B aω ^ 4 / 2 ∂law D :=
        integral_add ((hiδ8.div_const 4).add (hiH16.div_const 4)) (hiB4.div_const 2)
      have hadd' : (∫ aω, (δ aω ^ 8 / 4 + H aω ^ 16 / 4) ∂law D) =
          (∫ aω, δ aω ^ 8 / 4 ∂law D) + ∫ aω, H aω ^ 16 / 4 ∂law D :=
        integral_add (hiδ8.div_const 4) (hiH16.div_const 4)
      rw [hadd, hadd', integral_div, integral_div, integral_div]
      exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add (div_le_div_of_nonneg_right (hδ8 q) (by norm_num : 0 ≤ (4 : ℝ)))
          (div_le_div_of_nonneg_right hH16 (by norm_num : 0 ≤ (4 : ℝ))))
          (div_le_div_of_nonneg_right (hB4 q) (by norm_num : 0 ≤ (2 : ℝ))))
        (by positivity)
    have h3 : (∫ aω, (δ aω ^ 8 / 2 + B aω ^ 4 / 2) / ν ^ 4 ∂law D) ≤
        (K8 / 2 + KB / 2) / ν ^ 4 := by
      rw [integral_div, integral_add (hiδ8.div_const 2) (hiB4.div_const 2),
        integral_div, integral_div]
      exact div_le_div_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (hδ8 q) (by norm_num : 0 ≤ (2 : ℝ)))
          (div_le_div_of_nonneg_right (hB4 q) (by norm_num : 0 ≤ (2 : ℝ))))
        (by positivity)
    have h4 : (∫ aω, (δ aω ^ 16 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) /
        (ν ^ 4 * sbar ^ 4) ∂law D) ≤ (K16 / 4 + KH / 4 + KB / 2) / (ν ^ 4 * sbar ^ 4) := by
      rw [integral_div]
      have hadd : (∫ aω, δ aω ^ 16 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2 ∂law D) =
          (∫ aω, (δ aω ^ 16 / 4 + H aω ^ 16 / 4) ∂law D) + ∫ aω, B aω ^ 4 / 2 ∂law D :=
        integral_add ((hiδ16.div_const 4).add (hiH16.div_const 4)) (hiB4.div_const 2)
      have hadd' : (∫ aω, (δ aω ^ 16 / 4 + H aω ^ 16 / 4) ∂law D) =
          (∫ aω, δ aω ^ 16 / 4 ∂law D) + ∫ aω, H aω ^ 16 / 4 ∂law D :=
        integral_add (hiδ16.div_const 4) (hiH16.div_const 4)
      rw [hadd, hadd', integral_div, integral_div, integral_div]
      exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add (div_le_div_of_nonneg_right (hδ16 q) (by norm_num : 0 ≤ (4 : ℝ)))
          (div_le_div_of_nonneg_right hH16 (by norm_num : 0 ≤ (4 : ℝ))))
          (div_le_div_of_nonneg_right (hB4 q) (by norm_num : 0 ≤ (2 : ℝ))))
        (by positivity)
    have hi1 : Integrable (fun aω => (δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2) (law D) :=
      ((hiδ4.div_const 2).add (hiB4.div_const 2)).div_const (ν ^ 2)
    have hi2 : Integrable (fun aω => (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) /
        (ν ^ 2 * sbar ^ 4)) (law D) :=
      (((hiδ8.div_const 4).add (hiH16.div_const 4)).add (hiB4.div_const 2)).div_const
        (ν ^ 2 * sbar ^ 4)
    have hi3 : Integrable (fun aω => (δ aω ^ 8 / 2 + B aω ^ 4 / 2) / ν ^ 4) (law D) :=
      ((hiδ8.div_const 2).add (hiB4.div_const 2)).div_const (ν ^ 4)
    have hi4 : Integrable (fun aω => (δ aω ^ 16 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) /
        (ν ^ 4 * sbar ^ 4)) (law D) :=
      (((hiδ16.div_const 4).add (hiH16.div_const 4)).add (hiB4.div_const 2)).div_const
        (ν ^ 4 * sbar ^ 4)
    change (∫ aω, ((δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 +
      (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 2 * sbar ^ 4) +
      (δ aω ^ 8 / 2 + B aω ^ 4 / 2) / ν ^ 4 +
      (δ aω ^ 16 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 4 * sbar ^ 4)) ∂law D) ≤ _
    calc
      (∫ aω, ((δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 +
        (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 2 * sbar ^ 4) +
        (δ aω ^ 8 / 2 + B aω ^ 4 / 2) / ν ^ 4 +
        (δ aω ^ 16 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 4 * sbar ^ 4)) ∂law D) =
      (∫ aω, ((δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 +
        (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 2 * sbar ^ 4) +
        (δ aω ^ 8 / 2 + B aω ^ 4 / 2) / ν ^ 4) ∂law D) +
        ∫ aω, (δ aω ^ 16 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 4 * sbar ^ 4) ∂law D :=
        integral_add ((hi1.add hi2).add hi3) hi4
      _ = (((∫ aω, (δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 ∂law D) +
        (∫ aω, (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 2 * sbar ^ 4) ∂law D)) +
        (∫ aω, (δ aω ^ 8 / 2 + B aω ^ 4 / 2) / ν ^ 4 ∂law D)) +
        (∫ aω, (δ aω ^ 16 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 4 * sbar ^ 4) ∂law D) := by
        have hadd123 : (∫ aω, ((δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 +
          (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 2 * sbar ^ 4) +
          (δ aω ^ 8 / 2 + B aω ^ 4 / 2) / ν ^ 4) ∂law D) =
          (∫ aω, ((δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 +
            (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 2 * sbar ^ 4)) ∂law D) +
            ∫ aω, (δ aω ^ 8 / 2 + B aω ^ 4 / 2) / ν ^ 4 ∂law D :=
          integral_add (hi1.add hi2) hi3
        have hadd12 : (∫ aω, ((δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 +
          (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 2 * sbar ^ 4)) ∂law D) =
          (∫ aω, (δ aω ^ 4 / 2 + B aω ^ 4 / 2) / ν ^ 2 ∂law D) +
            ∫ aω, (δ aω ^ 8 / 4 + H aω ^ 16 / 4 + B aω ^ 4 / 2) / (ν ^ 2 * sbar ^ 4) ∂law D :=
          integral_add hi1 hi2
        rw [hadd123, hadd12]
      _ ≤ changedCellMomentCap ν sbar K4 K8 K16 KH KB :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  have hpoint (aω : Ω) : ((Z aω).residualError (s := sbar) hν t) ^ 2 ≤
      ∑ q : Fin a × Fin a, tileMass a r ha hr *
        (2304 * changedCellTileMomentBudget (Z aω) q (s := sbar) hν t) :=
    changedCell_residualError_sq_le_momentBudget (Z aω) hν hs t
  have hL := integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
    (fun A => (A.residualError (s := sbar) hν t) ^ 2)
  have hR := integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
    (fun A => ∑ q : Fin a × Fin a, tileMass a r ha hr *
      (2304 * changedCellTileMomentBudget A q (s := sbar) hν t))
  have hint (q : Fin a × Fin a) :=
    integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj
      (fun A => tileMass a r ha hr *
        (2304 * changedCellTileMomentBudget A q (s := sbar) hν t))
  change Integrable (fun aω => ((Z aω).residualError (s := sbar) hν t) ^ 2) (law D) at hL
  change Integrable (fun aω => ∑ q : Fin a × Fin a,
    tileMass a r ha hr *
      (2304 * changedCellTileMomentBudget (Z aω) q (s := sbar) hν t)) (law D) at hR
  change ∀ q, Integrable (fun aω => tileMass a r ha hr *
    (2304 * changedCellTileMomentBudget (Z aω) q (s := sbar) hν t)) (law D) at hint
  change (∫ aω, ((Z aω).residualError (s := sbar) hν t) ^ 2 ∂law D) ≤ _
  calc
    _ ≤ ∫ aω, ∑ q : Fin a × Fin a, tileMass a r ha hr *
        (2304 * changedCellTileMomentBudget (Z aω) q (s := sbar) hν t) ∂law D :=
      integral_mono hL hR hpoint
    _ = ∑ q : Fin a × Fin a, tileMass a r ha hr *
        (2304 * ∫ aω, changedCellTileMomentBudget (Z aω) q (s := sbar) hν t ∂law D) := by
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro q _hq
        rw [integral_const_mul, integral_const_mul]
      · intro q _hq
        exact hint q
    _ ≤ ∑ _q : Fin a × Fin a, tileMass a r ha hr *
        (2304 * changedCellMomentCap ν sbar K4 K8 K16 KH KB) := by
      apply Finset.sum_le_sum
      intro q _hq
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (htile q) (by norm_num : 0 ≤ (2304 : ℝ)))
        (tileMass_nonneg _ _ _ _)
    _ = 2304 * changedCellMomentCap ν sbar K4 K8 K16 KH KB := by
      rw [← Finset.sum_mul, sum_tileMass, one_mul]


/-- The residual second moment integrability required by the actual nested
good-event client follows on the same sample; its quantitative cap remains the
separate theorem above. -/
lemma integrable_actualNestedAnchored_residualError_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M))
    {ν sbar : ℝ} (hν : 0 < ν) (t : ℝ) :
    Integrable (fun aω => ((actualNestedAnchoredChangedCellFamily D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj aω).residualError
        (s := sbar) hν t) ^ 2) (law D) :=
  integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
    oldCut newCut N M a r hN hM ha hr qj
      (fun Z => (Z.residualError (s := sbar) hν t) ^ 2)

/-- In particular, the sixteenth-height integrability required by the residual
client is not an extra assumption: it follows from the source finite-range
construction for the same nested cell and sample. -/
lemma integrable_actualNestedAnchored_cutoffHeight_sixteen
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    (qj : (Fin N × Fin N) × (Fin M × Fin M)) :
    Integrable (fun aω => (actualNestedAnchoredChangedCellFamily D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ 16) (law D) :=
  integrable_actualNestedAnchoredChangedCell_comp D hfinite I s η
    oldCut newCut N M a r hN hM ha hr qj (fun Z => Z.cutoffHeight ^ 16)

end
end SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.Client
