/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseAugmentedBoundedBridge
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Balanced-plane client of the joint-carrier native cutoff

The client uses the actual `BalancedPlaneLimit.model` and the supplied
crossing-arm/radius interface. The field and all three path dictionaries use
`law P.model = P.model.π.prod phaseLaw` on `Environment × Phase`. No scalar
representative, finite test orbit, replacement law, N2 budget, or physical
response claim is added.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.Client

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
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeSpectralGradient

noncomputable section

/-- The actual native finite dyadic field on the balanced plane's augmented
carrier, retaining the independent uniform checkerboard phase. -/
noncomputable def balancedPlaneNativeAugmentedField
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ) :
    AugmentedBoundedCovariantFaceField :=
  cumulativeAugmentedFaceField P.model (actualOddFiniteField P.model E hradius) N

/-- The actual native three-path dictionary on the same field and law. -/
noncomputable def balancedPlaneNativeAugmentedDictionary
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ) :
    AugmentedCumulativeCutoffDictionary P.model
      (balancedPlaneNativeAugmentedField P E hradius N) N :=
  nativeAugmentedCumulativeCutoffDictionary P.model
    (actualOddFiniteField P.model E hradius) N

/-- Pointwise full covariance on the real balanced-plane client. In
particular, an odd translation changes `a.2` through `augTranslate`. -/
theorem balancedPlaneNativeAugmentedField_covariant
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ)
    (z : Lattice) (a : Ω) (x : Lattice) :
    (balancedPlaneNativeAugmentedField P E hradius N).toFun (augTranslate z a) x =
      (balancedPlaneNativeAugmentedField P E hradius N).toFun a (x + z) :=
  cumulativeAugmentedFaceField_covariant P.model
    (actualOddFiniteField P.model E hradius) N z a x

/-- The south, west, and two-edge diagonal gradients hold simultaneously on
one event of the balanced plane's actual fair phase-augmented law. -/
theorem balancedPlaneNativeAugmentedDictionary_all_three
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ) :
    let G := balancedPlaneNativeAugmentedField P E hradius N
    let C := balancedPlaneNativeAugmentedDictionary P E hradius N
    ∀ᵐ a ∂law P.model,
      (G.toFun a (-step 1) - G.toFun a 0 =
          cumulativePhasePathSum P.model N a.2 a.1 C.negYPath) ∧
      (G.toFun a (-step 0) - G.toFun a 0 =
          cumulativePhasePathSum P.model N a.2 a.1 C.negXPath) ∧
      (G.toFun a (-(step 0 + step 1)) - G.toFun a 0 =
          cumulativePhasePathSum P.model N a.2 a.1 C.negDiagonalPath) :=
  nativeAugmentedCumulativeCutoffDictionary_all_three P.model
    (actualOddFiniteField P.model E hradius) N

/-- A real N2 consumer on the joint carrier: the negative-`x` `L²` response
has exactly the literal full-height-minus-native-cutoff representative. -/
theorem balancedPlane_augmentedOmittedNegX_identity
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 10 < E.beta)
    (N : ℕ) :
    augmentedOmittedNegXLp P.model E hradius hβ N
      (balancedPlaneNativeAugmentedField P E hradius N)
      (balancedPlaneNativeAugmentedDictionary P E hradius N) =ᵐ[law P.model]
      augmentedOmittedIncrement (balancedPlaneNativeAugmentedField P E hradius N)
        (-step 0) := by
  unfold augmentedOmittedNegXLp
  exact coeFn_augmentedOmittedIncrementLp P.model E hradius hβ N _
    (balancedPlaneNativeAugmentedDictionary P E hradius N).negXPath
    (balancedPlaneNativeAugmentedDictionary P E hradius N).negX_gradient

/-- The same client's three response elements are precisely the existing
native tails. This proves path independence without an old scalar bridge. -/
theorem balancedPlane_augmentedOmitted_eq_native
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 10 < E.beta)
    (N : ℕ) :
    (augmentedOmittedNegYLp P.model E hradius hβ N
        (balancedPlaneNativeAugmentedField P E hradius N)
        (balancedPlaneNativeAugmentedDictionary P E hradius N) =
      nativePhaseComplexTail P.model E hradius N (-step 1)) ∧
    (augmentedOmittedNegXLp P.model E hradius hβ N
        (balancedPlaneNativeAugmentedField P E hradius N)
        (balancedPlaneNativeAugmentedDictionary P E hradius N) =
      nativePhaseComplexTail P.model E hradius N (-step 0)) ∧
    (augmentedOmittedNegDiagonalLp P.model E hradius hβ N
        (balancedPlaneNativeAugmentedField P E hradius N)
        (balancedPlaneNativeAugmentedDictionary P E hradius N) =
      nativePhaseComplexTail P.model E hradius N (-(step 0 + step 1))) := by
  exact ⟨augmentedOmittedNegYLp_eq_native P.model E hradius hβ N _ _,
    augmentedOmittedNegXLp_eq_native P.model E hradius hβ N _ _,
    augmentedOmittedNegDiagonalLp_eq_native P.model E hradius hβ N _ _⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.Client

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.Client

#check @balancedPlaneNativeAugmentedField
#check @balancedPlaneNativeAugmentedDictionary
#check @balancedPlaneNativeAugmentedField_covariant
#check @balancedPlaneNativeAugmentedDictionary_all_three
#check @balancedPlane_augmentedOmittedNegX_identity
#check @balancedPlane_augmentedOmitted_eq_native

#print axioms balancedPlaneNativeAugmentedField
#print axioms balancedPlaneNativeAugmentedDictionary
#print axioms balancedPlaneNativeAugmentedField_covariant
#print axioms balancedPlaneNativeAugmentedDictionary_all_three
#print axioms balancedPlane_augmentedOmittedNegX_identity
#print axioms balancedPlane_augmentedOmitted_eq_native
