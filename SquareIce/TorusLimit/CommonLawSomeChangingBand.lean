import SquareIce.Components.CoherentSomeChangingBand
import SquareIce.TorusLimit.CommonLawNativeRealization

/-!
# A nonempty native changing sector on the common full-plane law

This client puts the generic coherent-sign changing-sector theorem on the
existing common rectangular-limit model. It uses the same native flips,
corrected coherent E3 input, marked signs, and shared finiteness witness as
the established common realization. No eventual flat-sector floor is assumed
or concluded.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSomeChangingBand

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization

noncomputable section

/-- **Common-limit realization with a nonempty native changing sector.**
This is the existing one-law native realization together with a positive
second moment at some actual dyadic level.  Every band-dependent clause uses
the same `hfinite`; native flips, coherent E3 and all marked signs remain on
that same law.  No eventual flat-sector floor is assumed or concluded. -/
theorem commonLimit_nativeRealization_someChangingBand
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (i : OddFaceIndex) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    (Tendsto evenTorusProbability atTop (𝓝 E.law)) ∧
    (Tendsto balancedProbability atTop (𝓝 E.law)) ∧
    (Tendsto zeroWindingProbability atTop (𝓝 E.law)) ∧
    (∀ j : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip j.1 j.2) E.model.π E.model.π) ∧
    CoherentE3Input E.model ∧
    (∃ hfinite : ∀ j : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt j.1 ω,
      (∀ᵐ ω ∂E.model.π,
        (∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
          Bornology.IsBounded
            (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) ∧
        (∀ j : OddFaceIndex, FiniteComponentAt j.1 ω) ∧
        (∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
        (∀ {u v : Lattice} (p : ComponentFacePath u v),
          ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
            globalNormalizedPathSum ω p) ∧
        (∀ (n : ℕ) {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u),
          globalNormalizedBandGradient (AEActualBandData.dyadicBand E.model hfinite n)
              u v ω =
            if (AEActualBandData.dyadicBand E.model hfinite n).IsActiveAt
              ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
              ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0)) ∧
      (∃ n, 0 < ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite n) i.1 ω) ^ 2 ∂E.model.π) ∧
      (∀ (m n : ℕ) (x y : Lattice),
        (∫ ω, AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite m) x ω *
          AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite n) y ω ∂E.model.π) =
        ∫ ω, originalUnsignedCrossKernel E.model hfinite m n x y ω ∂E.model.π) ∧
      (∀ {m n : ℕ}, m ≠ n → ∀ x y : Lattice,
        (∫ ω, AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite m) x ω *
          AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite n) y ω ∂E.model.π) = 0)) ∧
    (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
      MeasurableSet[selectedGeometrySigma] B →
      (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
        ∫ ω in B, markSignFairAverage σ ω ∂E.model.π) := by
  dsimp only
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  obtain ⟨hraw, hbal, hzero, hflip, hE3, hfinite, hAE,
    hcov, horth, hsign⟩ :=
    commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  have hnonempty := exists_integral_normalizedValue_sq_pos hE3 hfinite i
  exact ⟨hraw, hbal, hzero, hflip, hE3,
    ⟨hfinite, hAE, hnonempty, hcov, horth⟩, hsign⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSomeChangingBand
