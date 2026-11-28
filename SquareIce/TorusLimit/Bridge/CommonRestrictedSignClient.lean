import SquareIce.TorusLimit.Bridge.CommonLimitClient
import SquareIce.Components.RestrictedGoodSeedsDLR
import SquareIce.Components.FullPlaneCoherentSignLaw

/-!
# Restricted-DLR marked signs on the accepted common plane law

This is a client of the new finite-cylinder restricted-flip constructor. The
rectangular torus limit, maximal-entropy uniqueness, crossing/radius interface,
and restricted native flip invariances remain explicit premises. No premise is
constructed here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.Bridge

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw
open SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR

noncomputable section

/-- On the exact accepted common plane model, restricted native DLR flips and
the native crossing/radius interface give one simultaneous finite-component
event and every finite marked sign-vector law. -/
theorem commonLimit_simultaneous_marked_sign_law_of_goodSeeds_native_flips
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hradius : ActualRadiusCircuitInterface
      (commonLimitCertificate H U).balancedPlaneLimit.model A)
    (hflip : ∀ (s : Finset ComponentBandBridge.OddFaceIndex) (i : ComponentBandBridge.OddFaceIndex),
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
          {ω : Environment | GoodSeeds s ω})
        ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
          {ω : Environment | GoodSeeds s ω})) :
    (∀ᵐ ω ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π,
      (∀ i : ComponentBandBridge.OddFaceIndex, FiniteComponentAt i.1 ω) ∧
        ∀ s : Finset ComponentBandBridge.OddFaceIndex, GoodSeeds s ω) ∧
      (∀ {s : Finset ComponentBandBridge.OddFaceIndex} (σ : s → Bool) (B : Set Environment),
        MeasurableSet[SquareIce.ComponentBandBridge.CompatibleO1.selectedGeometrySigma] B →
        (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0
          ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π) =
        ∫ ω in B, markSignFairAverage σ ω
          ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π) := by
  exact simultaneous_fullPlane_marked_sign_law
    (commonLimitCertificate H U).balancedPlaneLimit.model A hradius
    (coherentE3Input_of_goodSeeds_native_flips
      (commonLimitCertificate H U).balancedPlaneLimit.model hflip)

end

end SquareIce.TorusLimit.CommonLimit.Bridge
