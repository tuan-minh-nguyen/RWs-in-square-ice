/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedDirectPrimal
import SquareIce.InfiniteVolume.NativeAugmentedBoundedDirectDualBudgetClient

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Clients of the bounded augmented direct primal/dual budget

The first client inserts the actual balanced-plane native N2 and N4 at their
common cutoff. The cell-gradient estimate remains an explicit statistical
input; no `celiso` or physical-response conclusion is manufactured. The second
client checks the new Poincare bound on the existing nonconstant alternating
field, whose face-data second moment is exactly one.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.Client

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
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

noncomputable section

local instance clientPrimalNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance clientPrimalNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance clientPrimalOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance clientPrimalJointProbability (P : BalancedPlaneLimit) (U : Rect) :
    IsProbabilityMeasure ((law P.model).prod (offsetLaw U)) := by
  infer_instance

/-- Actual native common-cutoff client. `hG` is precisely the remaining
second-order cell statistic; N4 and N2 are proved from the original native
balanced-plane dictionaries at the same cutoff. -/
theorem balancedPlane_direct_mass_add_dualStream_le_commonScale_of_cellGradient
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) {s d lambda r CG : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (hCG : 0 ≤ CG)
    (hG : (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius
          (leastNativeCommonDyadicCutoff hβ r s)) U a 0)
          (FiniteCell.pair p (s • p)))‖ ^ 2
        ∂(law P.model).prod (offsetLaw U)) ≤ CG * s) :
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
    (4 * CG + (4 * correctorGradientConstant ν G.bound) *
        phaseNativeFourthBudgetConstant ν E.beta +
      160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by
  dsimp only
  have hb := balancedPlane_augmentedCelmass2_hN2_hN4
    P E hradius hβ p hp hν hr hs hd
  dsimp only at hb
  exact augmentedDirect_mass_add_dualStream_le_commonScale_of_cellGradient
    P.model (balancedPlaneNativeAugmentedField P E hradius
      (leastNativeCommonDyadicCutoff hβ r s)) U ν hν hlambda hr hs hd hscale
      hmr hsquare p hp hCG hG hb.2 hb.1

/-- Nonconstant nonzero-field compatibility client. The second conjunct is
the new stationary Poincare estimate; no finite-range representative of the
alternating field is used. -/
theorem balancedPlane_alternating_nonzero_directPoincare
    (P : BalancedPlaneLimit) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (_hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (_hp : ‖p‖ ^ 2 = 1)
    (f : Rect.Face (squareRect Ncell hNcell)) :
    (∫ a : Ω × GridOffset (squareRect Ncell hNcell),
      (augmentedCellFaceData alternatingAugmentedField
        (squareRect Ncell hNcell) a 0 f) ^ 2
      ∂((law P.model).prod (offsetLaw (squareRect Ncell hNcell)))) = 1 ∧
    (∫ a, augmentedTiledPotentialValue alternatingAugmentedField
        (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) a 0 ^ 2
        ∂((law P.model).prod (offsetLaw (squareRect Ncell hNcell)))) ≤
      (Ncell : ℝ) ^ 2 *
        ∫ a, ‖Rect.dirichletGradient (squareRect Ncell hNcell)
          (localPotential (squareRect Ncell hNcell) ν hν
            (augmentedCellFaceData alternatingAugmentedField
              (squareRect Ncell hNcell) a 0)
            (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂((law P.model).prod (offsetLaw (squareRect Ncell hNcell))) := by
  constructor
  · exact integral_alternatingAugmentedCell_sq P (squareRect Ncell hNcell) f
  · exact integral_augmentedTiledPotential_sq_le_gradient
      P.model alternatingAugmentedField (squareRect Ncell hNcell)
      ν hν (FiniteCell.pair p (s • p))

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.Client

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.Client

#check @clientPrimalNeZeroM
#check @clientPrimalNeZeroN
#check @clientPrimalOffsetProbability
#check @clientPrimalJointProbability
#check @balancedPlane_direct_mass_add_dualStream_le_commonScale_of_cellGradient
#check @balancedPlane_alternating_nonzero_directPoincare

#print axioms clientPrimalNeZeroM
#print axioms clientPrimalNeZeroN
#print axioms clientPrimalOffsetProbability
#print axioms clientPrimalJointProbability
#print axioms balancedPlane_direct_mass_add_dualStream_le_commonScale_of_cellGradient
#print axioms balancedPlane_alternating_nonzero_directPoincare
