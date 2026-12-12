import SquareIce.Analysis.PlanarLocalExtension
import SquareIce.InfiniteVolume.ActualTiledCorrectorSubstrate

/-! # Gluing the zero-boundary corrector in Section 6 -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.InfiniteVolume.NativeO3AdjointExtension
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- At the origin both endpoints of each edge are vertices of the
selected cell. On each shared edge the two gradients agree. -/
private theorem gradient_origin (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (P : Datum2) (i : Axis) (a : Ω × GridOffset U) :
    tiledGradientData U 1 one_pos P (G.toFun a.1) i a.2 0 =
      (WithLp.fst P).ofLp i + (augmentedTiledPotentialValue G U 1 one_pos P a (0 + step i) -
        augmentedTiledPotentialValue G U 1 one_pos P a 0) := by
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · let e := gridHEdge U a.2 0
    have hl : cellHEdgePoint U a.2 e = 0 := cellHEdgePoint_gridHEdge_zero U a.2
    have hr := cellHEdgePoint_add_step U a.2 e
    rw [hl] at hr
    rw [tiledGradientData_horizontal_current, hr, augmentedTiledPotentialValue_cellVertexPoint]
    have h := augmentedTiledPotentialValue_cellVertexPoint G U 1 one_pos P a (e.1.castSucc, e.2)
    change augmentedTiledPotentialValue G U 1 one_pos P a (cellHEdgePoint U a.2 e) = _ at h
    rw [hl] at h
    rw [h]
    exact congrFun (gradient_localPotential U 1 one_pos (augmentedCellFaceData G U a 0) P) (Sum.inl e)
  · let e := gridVEdge U a.2 0
    have hl : cellVEdgePoint U a.2 e = 0 := cellVEdgePoint_gridVEdge_zero U a.2
    have hr := cellVEdgePoint_add_step U a.2 e
    rw [hl] at hr
    rw [tiledGradientData_vertical_current, hr, augmentedTiledPotentialValue_cellVertexPoint]
    have h := augmentedTiledPotentialValue_cellVertexPoint G U 1 one_pos P a (e.1, e.2.castSucc)
    change augmentedTiledPotentialValue G U 1 one_pos P a (cellVEdgePoint U a.2 e) = _ at h
    rw [hl] at h
    rw [h]
    exact congrFun (gradient_localPotential U 1 one_pos (augmentedCellFaceData G U a 0) P) (Sum.inr e)

/-- With the checkerboard phase and offset translated together, the
weighted extension is the prescribed constant plus the forward gradient
of the tiled potential at every lattice point. -/
theorem tiledGradientData_eq_augmentedPotential (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (P : Datum2) (i : Axis) (a : Ω × GridOffset U) (x : Lattice) :
    tiledGradientData U 1 one_pos P (G.toFun a.1) i a.2 x =
      (WithLp.fst P).ofLp i + (augmentedTiledPotentialValue G U 1 one_pos P a (x + step i) -
        augmentedTiledPotentialValue G U 1 one_pos P a x) := by
  have hF := augmentedLocalEdgeValue_translate G U (fun g => localGradient U 1 one_pos g P) i x x a
  have hl := augmentedTiledPotentialValue_translate G U 1 one_pos P x x a
  have hr := augmentedTiledPotentialValue_translate G U 1 one_pos P x (x + step i) a
  rw [sub_self] at hF hl
  rw [show x + step i - x = 0 + step i by abel] at hr
  rewrite [← hr, ← hl]
  exact hF.symm.trans (gradient_origin G U P i (augmentedJointTranslate U x a))

end
end SquareIce.FiniteCell.ShortInterval
