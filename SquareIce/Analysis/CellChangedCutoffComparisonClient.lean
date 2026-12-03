import SquareIce.Analysis.CellChangedCutoffComparison
import SquareIce.Analysis.O3ActualFineCellContraction

/-!
# Cumulative-cutoff client of the deterministic changed-cell comparison

The two stream fields are the actual cumulative finite-cutoff fields on the
same aligned partition.  Centres are the actual increments at the base face
of each tile.  The conclusions are deterministic inputs to subsequent
moment integration; no second-moment or good-event conclusion is asserted.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct
open Finset
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.ComponentBandBridge

namespace SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client

open SquareIce.ComponentBandBridge.O3ActualFineCellContraction

set_option maxHeartbeats 800000

/-- Actual cumulative old/new fields on one aligned partition, with the actual
increment at the local base face as the shear centre. -/
noncomputable def cumulativeChangedCellTileData
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ω : InfiniteVolume.PhaseAugmented.Ω) :
    ChangedCellTileData N (1 * r) hN (Nat.mul_pos (by norm_num) hr) where
  oldField := actualCumulativeFineCell D hfinite oldCut N 1 r hN
    (by norm_num) hr ω
  newField := actualCumulativeFineCell D hfinite newCut N 1 r hN
    (by norm_num) hr ω
  shearCentre := fun q =>
    restrictTileFace N (1 * r) hN (Nat.mul_pos (by norm_num) hr) q
      (actualCumulativeFineCell D hfinite newCut N 1 r hN
        (by norm_num) hr ω)
      (⟨0, Nat.mul_pos (by norm_num) hr⟩, ⟨0, Nat.mul_pos (by norm_num) hr⟩) -
    restrictTileFace N (1 * r) hN (Nat.mul_pos (by norm_num) hr) q
      (actualCumulativeFineCell D hfinite oldCut N 1 r hN
        (by norm_num) hr ω)
      (⟨0, Nat.mul_pos (by norm_num) hr⟩, ⟨0, Nat.mul_pos (by norm_num) hr⟩)

lemma cumulativeChangedCellTileData_shearCentre
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ω : InfiniteVolume.PhaseAugmented.Ω) (q : Fin N × Fin N) :
    (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr ω).shearCentre q =
      (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr ω).increment q
        (⟨0, Nat.mul_pos (by norm_num) hr⟩, ⟨0, Nat.mul_pos (by norm_num) hr⟩) := rfl

/-- Literal normalized upper comparison for actual cumulative cutoffs. -/
theorem cumulative_changedCell_normalized_upper_celnewup
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (ω : InfiniteVolume.PhaseAugmented.Ω) :
    let Z := cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr ω
    ((Z.oldAverage ν hν t +
        (24 * (Z.cutoffHeight / s + Z.cutoffHeight ^ 2 / s ^ 2) *
            (Z.oldAverage ν hν t).trace + Z.residualError (s := s) hν t) •
          (1 : ShortInterval.Mat)) -
      normalizedCellMatrix4 (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)) Z.newField ν hν t).PosSemidef := by
  dsimp only
  exact ChangedCellTileData.changedCell_normalized_upper_comparison_celnewup
    _ hν hs ht hts

/-- Pointwise deterministic integrand estimate for the later `celnewl2`
second-moment assembly.  No moment bound is assumed or claimed here. -/
theorem cumulative_changedCell_operatorNorm_sq_le_defect_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (ω : InfiniteVolume.PhaseAugmented.Ω) :
    let Z := cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr ω
    ‖normalizedCellMatrix4 (largeSquare N (1 * r) hN (Nat.mul_pos (by norm_num) hr)) Z.newField ν hν t - 1‖ ^ 2 ≤
      (Z.changedCellDefect (s := s) hν t) ^ 2 := by
  dsimp only
  have hnorm := ChangedCellTileData.changedCell_normalized_operator_norm_le
    (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr ω) hν hs ht hts
  have hnon := ChangedCellTileData.changedCellDefect_nonneg
    (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr ω) hν hs t
  exact (sq_le_sq₀ (norm_nonneg _) hnon).mpr hnorm


/-- Triadic specialization `N = 3^a` of the deterministic downstream client. -/
theorem cumulative_triadic_changedCell_operatorNorm_sq_le_defect_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut a r : ℕ) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (ω : InfiniteVolume.PhaseAugmented.Ω) :
    let hN : 0 < 3 ^ a := pow_pos (by norm_num : 0 < 3) a
    let Z := cumulativeChangedCellTileData D hfinite oldCut newCut (3 ^ a) r hN hr ω
    ‖normalizedCellMatrix4 (largeSquare (3 ^ a) (1 * r) hN
      (Nat.mul_pos (by norm_num) hr)) Z.newField ν hν t - 1‖ ^ 2 ≤
        (Z.changedCellDefect (s := s) hν t) ^ 2 := by
  dsimp only
  exact cumulative_changedCell_operatorNorm_sq_le_defect_sq
    D hfinite oldCut newCut (3 ^ a) r
      (pow_pos (by norm_num : 0 < 3) a) hr hν hs ht hts ω

end SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client
