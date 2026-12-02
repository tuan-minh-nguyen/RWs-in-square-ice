/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.MeasurablePlanarExteriorSelection

/-!
# Common-model client of measurable planar exterior selection

The selected interfaces are added to the existing native common realization,
with the same three finite-volume limits, native flips, corrected sign law,
covariance/orthogonality and marked-sign identities. No exterior `X`, DKKLM
interface, crossing interface or protective-law input is added by this client.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.Client

open SquareIce SquareIce.Environment
open SquareIce.ComponentBandBridge
open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open UnsignedCovariance
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitInvariantAEPackage
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection

noncomputable section

/-- On the one constructed intended full-plane law, all marked components have
finite-record measurably selected planar exterior interfaces on the same AE
event as the native finite geometry. The covariance, orthogonality and
marked-sign conclusions retain their original model and normalization. -/
theorem commonLimit_native_measurablePlanarExteriorSelection
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    (Tendsto evenTorusProbability atTop (𝓝 E.law)) ∧
    (Tendsto balancedProbability atTop (𝓝 E.law)) ∧
    (Tendsto zeroWindingProbability atTop (𝓝 E.law)) ∧
    (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
    CoherentE3Input E.model ∧
    ∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      (∀ᵐ ω ∂E.model.π, NativeFiniteGeometryEvent E hfinite ω ∧
        ∀ i : OddFaceIndex, ∃ hC : FiniteComponentAt i.1 ω,
          let ωf : FiniteComponentEnvironment i.1 := ⟨ω, hC⟩
          let C := BoundedOddComponent.ofSeed i.1 i.2 hC
          let S := selectedPlanarExteriorInterfaceSeed i.1 i.2 ωf
          Pick.toReal S.w ∈ (filledPlanarRegion
            (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
              (Pick.toReal C.representative)))ᶜ ∧
          (S.u, S.z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
            (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
              (Pick.toReal C.representative)) ∧
          (dualBoundaryGraph C.1).Adj S.u S.z ∧
          C.potential S.u = 0 ∧ C.potential S.z = 0 ∧
          S.v ∈ C.1 ∧ C.potential S.v = evenSpin (normalizedHeight ω) S.u ∧
          C.potential S.v ≠ 0) ∧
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
            (AEActualBandData.dyadicBand E.model hfinite n) y ω ∂E.model.π) = 0) ∧
      (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
        MeasurableSet[selectedGeometrySigma] B →
        (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
          ∫ ω in B, markSignFairAverage σ ω ∂E.model.π) := by
  dsimp only
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  obtain ⟨hraw, hbal, hzero, hflip, hE3, hfinite, hAE, hcov, horth, hsign⟩ :=
    commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  refine ⟨hraw, hbal, hzero, hflip, hE3, hfinite, ?_, hcov, horth, hsign⟩
  filter_upwards [hAE, ae_all_selectedPlanarExteriorInterface E.model hfinite] with ω hω hs
  exact ⟨hω, hs⟩

/-- The vertex selector retained by the common-model client is a genuine
measurable full-plane observable, with zero used only off finite components. -/
theorem commonLimit_measurable_selectedRightmostComponentFaceOrZero
    (seed : Lattice) :
    Measurable (selectedRightmostComponentFaceOrZero seed) :=
  measurable_selectedRightmostComponentFaceOrZero seed

end

end SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.Client
