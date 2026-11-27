/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedTiledTrialU4
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellResponseClient

set_option autoImplicit false

/-!
# Native and nonzero clients of bounded augmented tiled `U4`

The native client is the actual finite cutoff on the supplied balanced-plane
model. The separate nonzero client is the previously defined alternating
covariant field; it is a compatibility witness, not a native-field surrogate.
Both conclusions use the same original zero-boundary tiled potential.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance clientTiledNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance clientTiledNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance clientTiledOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance clientTiledJointProbability (P : BalancedPlaneLimit) (U : Rect) :
    IsProbabilityMeasure ((law P.model).prod (offsetLaw U)) := by
  infer_instance

/-- The literal square-cell `hU4` scale bound for the actual native finite
cutoff on the balanced plane. No `celiso`, N2/N4 budget, physical response or
infinite-cutoff stationarization is included. -/
theorem balancedPlane_nativeTiledPotential_hU4
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖augmentedTiledPotentialL4 (balancedPlaneNativeAugmentedField P E hradius N)
      U ν hν (FiniteCell.pair p (s • p)) 0
      (μ := (law P.model).prod (offsetLaw U))‖ ^ 2 / (r ^ 2 * s ^ 2) ≤
      4 * correctorGradientConstant ν (balancedPlaneNativeAugmentedField P E hradius N).bound := by
  exact augmentedTiledPotentialL4_hU4_of_square P.model
    (balancedPlaneNativeAugmentedField P E hradius N) U ν hν hr hs hmr hsquare p hp

/-- Positive-cell, positive-cutoff specialization with the width displayed as
the actual natural side length of `squareRect`. -/
theorem balancedPlane_cutoffOne_nativeTiledPotential_hU4
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    {s : ℝ} (hs : 1 ≤ s) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖augmentedTiledPotentialL4 (balancedPlaneNativeAugmentedField P E hradius 1)
      (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) 0
      (μ := (law P.model).prod (offsetLaw (squareRect Ncell hNcell)))‖ ^ 2 /
        ((Ncell : ℝ) ^ 2 * s ^ 2) ≤
      4 * correctorGradientConstant ν (balancedPlaneNativeAugmentedField P E hradius 1).bound := by
  exact augmentedTiledPotentialL4_hU4_of_square P.model
    (balancedPlaneNativeAugmentedField P E hradius 1) (squareRect Ncell hNcell)
    ν hν (by exact_mod_cast hNcell) hs rfl rfl p hp

/-- A genuinely nonzero phase-consistent input client. The first conjunct is
the existing unit cell-data second moment; the second is the new tiled `hU4`
bound for that same alternating field on the same law and square cell. -/
theorem balancedPlane_alternating_nonzero_and_tiledPotential_hU4
    (P : BalancedPlaneLimit) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (f : Rect.Face (squareRect Ncell hNcell)) :
    (∫ a : Ω × GridOffset (squareRect Ncell hNcell),
      (augmentedCellFaceData alternatingAugmentedField
        (squareRect Ncell hNcell) a 0 f) ^ 2
      ∂((law P.model).prod (offsetLaw (squareRect Ncell hNcell)))) = 1 ∧
    ‖augmentedTiledPotentialL4 alternatingAugmentedField
      (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) 0
      (μ := (law P.model).prod (offsetLaw (squareRect Ncell hNcell)))‖ ^ 2 /
        ((Ncell : ℝ) ^ 2 * s ^ 2) ≤
      4 * correctorGradientConstant ν alternatingAugmentedField.bound := by
  constructor
  · exact integral_alternatingAugmentedCell_sq P (squareRect Ncell hNcell) f
  · exact augmentedTiledPotentialL4_hU4_of_square P.model alternatingAugmentedField
      (squareRect Ncell hNcell) ν hν (by exact_mod_cast hNcell) hs rfl rfl p hp

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.Client
