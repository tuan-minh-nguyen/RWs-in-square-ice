/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseCumulativeN2Bridge
import SquareIce.InfiniteVolume.NativePhaseCumulativePathDictionaryClient

/-!
# Actual balanced-plane client of the phase-augmented `N2` bridge

The only geometric premises are the existing crossing-arm law, its native
radius/circuit interface, and `14 ≤ beta`. The checkerboard phase dictionary
is the canonical full-plane native one. No finite-orbit instance, replacement
law, scalar promotion, `celiso`, `hN4`, `hU4`, O1 or QIP assertion is added.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- On the actual balanced plane, the omitted negative-`x` `L²` element has
exactly the literal full-minus-native-phase-cutoff representative. The native
phase-one anchored path is consequently retained, not replaced by the scalar
unshifted path. -/
theorem balancedPlane_phaseOmittedNegX_identity
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 10 < E.beta)
    (N : ℕ) :
    phaseOmittedNegXLp P.model E hradius hβ N
      (cumulativeNormalizedPhaseField P.model (actualOddFiniteField P.model E hradius) N)
      (balancedPlaneNativePhaseDictionary P E hradius N) =ᵐ[law P.model]
      phaseOmittedIncrement
        (cumulativeNormalizedPhaseField P.model (actualOddFiniteField P.model E hradius) N)
        (-step 0) := by
  unfold phaseOmittedNegXLp
  exact coeFn_phaseOmittedIncrementLp P.model E hradius hβ N _
    (balancedPlaneNativePhaseDictionary P E hradius N).negXPath
    (balancedPlaneNativePhaseDictionary P E hradius N).negX_gradient

/-- The full-plane unit-datum least-dyadic budget on the exact native phase
field. Its constant `160 * dyadicIncrementSecondFactor beta` includes the
proved two-endpoint transport loss. -/
theorem balancedPlane_phaseCelmass2_hN2_of_leastDyadicCutoff
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 14 ≤ E.beta)
    {r s d : ℝ} (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    4 * (r * s * phaseCelmass2N2xi P.model E hradius (by linarith : 10 < E.beta)
      (leastDyadicCutoff r s)
      (cumulativeNormalizedPhaseField P.model (actualOddFiniteField P.model E hradius)
        (leastDyadicCutoff r s))
      (balancedPlaneNativePhaseDictionary P E hradius (leastDyadicCutoff r s))
      (FiniteCell.pair p (s • p))) ^ 2 ≤
        (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by
  exact phaseCelmass2_hN2_of_leastDyadicCutoff P.model E hradius hβ _ _ p hp hr hs hd

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2.Client
