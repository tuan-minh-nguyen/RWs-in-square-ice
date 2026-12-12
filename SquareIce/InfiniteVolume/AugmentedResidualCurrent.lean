/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedTiledTrialU4

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

/-- The residual `ν⁻¹((νI+K_H)F_R-J_R)`, evaluated on the
bounded augmented environment/phase/independent-offset carrier. -/
def augmentedResidualZValue (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  tiledResidualZData U ν hν P (G.toFun a.1) i a.2 x

/-- Expansion retaining the actual tiled minimizer, skew operator, flux,
boundary-gluing maps and `ν`; no omitted-stream term is included here. -/
theorem augmentedResidualZValue_eq_physical (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedResidualZValue G U ν hν P i a x =
      ν⁻¹ * (ν * tiledGradientData U ν hν P (G.toFun a.1) i a.2 x +
        fullStreamData (G.toFun a.1)
          (fun j y => tiledGradientData U ν hν P (G.toFun a.1) j a.2 y) i x -
        tiledFluxData U ν hν P i (G.toFun a.1) a.2 x) := rfl

/-- The same current is the positively boundary-weighted gluing of the actual
cell minimizer's potential component minus its residual. -/
theorem augmentedResidualZValue_eq_glued (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedResidualZValue G U ν hν P i a x =
      gluedCellData U (fun θ y =>
        cellGradientData U ν hν P (G.toFun a.1) θ y -
          cellResidualData U ν hν P (G.toFun a.1) θ y) i a.2 x := by
  exact tiledResidualZData_eq_gluedCellData U ν hν P (G.toFun a.1) i a.2 x

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
