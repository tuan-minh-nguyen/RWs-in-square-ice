/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedDirectDualBudget
import SquareIce.InfiniteVolume.NativePhaseAugmentedN2DyadicBudgetClient
import SquareIce.InfiniteVolume.NativeAugmentedBoundedTiledTrialU4Client

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Clients of the direct bounded-augmented dual budget

The first client uses the actual balanced-plane native cumulative field and
its canonical common-cutoff dictionary. The second is a nonzero compatibility
client on the alternating covariant field and every literal positive square
cell, with arbitrary unit forcing and `s≥1`. It checks the new normalized
second-moment conclusion, not a physical-response assertion.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectDualBudget.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectDualBudget
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

noncomputable section

local instance clientDirectOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance clientDirectJointProbability (P : BalancedPlaneLimit) (U : Rect) :
    IsProbabilityMeasure ((law P.model).prod (offsetLaw U)) := by
  infer_instance

/-- Actual native common-cutoff client. Both omitted-stream budgets are
inserted at the same cutoff and dictionary as the direct tiled U4 field. -/
theorem balancedPlane_direct_mass_add_dualStream_le_commonScale
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) {s d lambda r : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let N := leastNativeCommonDyadicCutoff hβ r s
    let F := cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) N
    let CD := balancedPlaneNativePhaseDictionary P E hradius N
    let G := balancedPlaneNativeAugmentedField P E hradius N
    let N4 := phaseCelmass2N4 P.model E hradius hβ N F CD
    let N2 := augmentedCelmass2N2xi P.model E hradius
      (by linarith : 10 < E.beta) N G
      (balancedPlaneNativeAugmentedDictionary P E hradius N)
      (FiniteCell.pair p (s • p))
    4 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν
        (FiniteCell.pair p (s • p)) a 0 ^ 2 ∂(law P.model).prod (offsetLaw U)) +
      (8 * (((4 * Real.sqrt 2 * N4 *
        ‖augmentedTiledPotentialL4 G U ν hν (FiniteCell.pair p (s • p)) 0
          (μ := (law P.model).prod (offsetLaw U))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * N2 ^ 2)) ≤
    4 * (4 * correctorGradientConstant ν G.bound) +
      ((4 * correctorGradientConstant ν G.bound) *
          phaseNativeFourthBudgetConstant ν E.beta +
        160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by
  dsimp only
  have hb := balancedPlane_augmentedCelmass2_hN2_hN4
    P E hradius hβ p hp hν hr hs hd
  dsimp only at hb
  exact augmentedDirect_mass_add_dualStream_le_commonScale
    P.model (balancedPlaneNativeAugmentedField P E hradius
      (leastNativeCommonDyadicCutoff hβ r s)) U ν hν hlambda hr hs hscale
      hmr hsquare p hp hb.2 hb.1

/-- Nonzero alternating-field client at every literal positive square cell.
The forcing is an arbitrary unit vector with collinear scale `s≥1`; the
normalized second moment keeps the full denominator `r²*s²`. -/
theorem balancedPlane_alternating_nonzero_direct_sq
    (P : BalancedPlaneLimit) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (f : Rect.Face (squareRect Ncell hNcell)) :
    (∫ a : Ω × GridOffset (squareRect Ncell hNcell),
      (augmentedCellFaceData alternatingAugmentedField
        (squareRect Ncell hNcell) a 0 f) ^ 2
      ∂((law P.model).prod (offsetLaw (squareRect Ncell hNcell)))) = 1 ∧
    (∫ a, augmentedTiledPotentialValue alternatingAugmentedField
        (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) a 0 ^ 2
        ∂(law P.model).prod (offsetLaw (squareRect Ncell hNcell))) /
      ((Ncell : ℝ) ^ 2 * s ^ 2) ≤
      4 * correctorGradientConstant ν alternatingAugmentedField.bound := by
  constructor
  · exact integral_alternatingAugmentedCell_sq P _ f
  · exact integral_augmentedTiledPotential_sq_div_le_of_square
      P.model alternatingAugmentedField (squareRect Ncell hNcell)
      ν hν (by exact_mod_cast hNcell) hs rfl rfl p hp

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectDualBudget.Client

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectDualBudget.Client

#check @clientDirectOffsetProbability
#check @clientDirectJointProbability
#check @balancedPlane_direct_mass_add_dualStream_le_commonScale
#check @balancedPlane_alternating_nonzero_direct_sq

#print axioms clientDirectOffsetProbability
#print axioms clientDirectJointProbability
#print axioms balancedPlane_direct_mass_add_dualStream_le_commonScale
#print axioms balancedPlane_alternating_nonzero_direct_sq
