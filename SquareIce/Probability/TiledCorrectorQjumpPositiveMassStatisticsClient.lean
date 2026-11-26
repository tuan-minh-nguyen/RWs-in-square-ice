/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQjumpPositiveMassStatistics
import SquareIce.Analysis.CellJoinedGraph

/-!
# A nonconstant native-cell client at positive mass

The local source `rect22FaceX` takes both values zero and one on the native
`2 × 2` face grid.  Its actual minimizing coordinate field at coefficient
`1/4` and source scale `4` satisfies the proved `50 * area * s⁸` bound.
This is a finite-cell estimate, not a constant-stream, changing-law or
small-mass-response theorem.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PositiveMassClient

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open InfiniteVolume

/-- A nonconstant face datum on the native two-by-two weighted cell. -/
def rect22FaceX : Rect.Face CellGrid.Rect.rect22 → ℝ :=
  fun f => (f.1.val : ℝ)

private lemma rect22FaceX_abs_le (f : Rect.Face CellGrid.Rect.rect22) :
    |rect22FaceX f| ≤ 1 := by
  have hlt : f.1.val < 2 := by
    simpa only [CellGrid.Rect.rect22] using f.1.isLt
  have hle : f.1.val ≤ 1 := by omega
  rw [rect22FaceX, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle

/-- The client source genuinely takes different values on two actual faces. -/
theorem rect22FaceX_not_constant :
    ¬ ∃ c : ℝ, ∀ f, rect22FaceX f = c := by
  rintro ⟨c, hc⟩
  have h0 := hc ((⟨0, by norm_num [CellGrid.Rect.rect22]⟩,
    ⟨0, by norm_num [CellGrid.Rect.rect22]⟩) : Rect.Face CellGrid.Rect.rect22)
  have h1 := hc ((⟨1, by norm_num [CellGrid.Rect.rect22]⟩,
    ⟨0, by norm_num [CellGrid.Rect.rect22]⟩) : Rect.Face CellGrid.Rect.rect22)
  norm_num [rect22FaceX] at h0 h1
  linarith

/-- The positive-mass `r²*sCell⁸` bound on a genuinely nonconstant native
cell source, with `ν=1/4`, `r=2` and `sCell=4`. -/
theorem rect22FaceX_quarterMass_fourthEnergy_le :
    Rect.fourthEnergy CellGrid.Rect.rect22
      (localGradient CellGrid.Rect.rect22 (1 / 4 : ℝ) (by norm_num)
        rect22FaceX (FullPlaneWalk.coordinateDatum 0
          ((4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))) ≤
      50 * (2 : ℝ) ^ 2 * 4 ^ 8 := by
  have h := fourthEnergy_coordinateDatum_le_fifty_of_inv_le
    CellGrid.Rect.rect22 (1 / 4 : ℝ) (by norm_num) rect22FaceX 0 4 1
    rect22FaceX_abs_le (by norm_num) (by norm_num)
  norm_num [Rect.area, CellGrid.Rect.rect22] at h ⊢
  exact h

end SquareIce.InfiniteVolume.StationaryCellTrial.PositiveMassClient
