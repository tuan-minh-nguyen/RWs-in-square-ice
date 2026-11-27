import SquareIce.Components.NativeJointComponentDLR
import SquareIce.Components.FullPlaneCoherentSignLawClient

/-!
# Real clients for joint coherent signs from native bounded flips

The duplicate-mark example uses the previously checked four-point component
with two distinct marked representatives.  The probabilistic clients concern
the intended `E1.BalancedPlaneLimit` type and use only its supplied radius and
per-seed flip inputs.  Neither client supplies the intended flip invariance.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.Client

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity UnsignedCovariance
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open SquareIce.TorusLimit SquareIce.FiniteOrbitExample FullPlaneSignLaw.Client

noncomputable section

/-- Every sign target on the existing non-singleton four-point component,
whose two marks are distinct representatives of that same component, is hit
by a literal native flip word. -/
theorem exists_word_bits_defectTwoMarks {ω : Environment}
    (hω : ω ∈ defectCylinder)
    (ε : physicalComponents defectTwoMarks (goodSeeds_defectTwoMarks hω) → Bool) :
    ∃ b : defectTwoMarks → Bool,
      componentParity (goodSeeds_defectTwoMarks hω) b = ε :=
  surjective_componentParity (goodSeeds_defectTwoMarks hω) ε

/-- Full marked sign-vector law at the intended E1 model type from native
per-seed flips.  This is the joint consumer comparison, not a pair-flip model. -/
theorem balancedPlane_marked_sign_law_of_native_flips
    (P : E1.BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A)
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) P.model.π P.model.π) :
    (∀ᵐ ω ∂P.model.π, (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
        ∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
      (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
        MeasurableSet[selectedGeometrySigma] B →
        (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂P.model.π) =
          ∫ ω in B, markSignFairAverage σ ω ∂P.model.π) :=
  simultaneous_fullPlane_marked_sign_law P.model A hradius
    (coherentE3Input_of_all_native_flips P.model hflip)

/-- The full coherent consumer also applies to actual normalized band
covariances, without replacing its varying physical-component kernel by a
two-component approximation. -/
theorem balancedPlane_band_covariance_of_native_flips
    (P : E1.BalancedPlaneLimit)
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) P.model.π P.model.π)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂P.model.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) :
    (∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand P.model hfinite m) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand P.model hfinite n) y ω ∂P.model.π) =
      ∫ ω, originalUnsignedCrossKernel P.model hfinite m n x y ω ∂P.model.π :=
  integral_originalCrossMoment_eq_unsignedCrossKernel
    (coherentE3Input_of_all_native_flips P.model hflip) hfinite m n x y

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.Client

#check @SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.Client.exists_word_bits_defectTwoMarks
#check @SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.Client.balancedPlane_marked_sign_law_of_native_flips
#check @SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.Client.balancedPlane_band_covariance_of_native_flips
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.Client.exists_word_bits_defectTwoMarks
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.Client.balancedPlane_marked_sign_law_of_native_flips
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.Client.balancedPlane_band_covariance_of_native_flips
