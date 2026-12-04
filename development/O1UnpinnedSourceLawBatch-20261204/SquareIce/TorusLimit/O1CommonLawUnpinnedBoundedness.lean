import SquareIce.TorusLimit.CommonLawCoherentGeometry
import SquareIce.TorusLimit.M2PlanarRadiusPaperClient
import SquareIce.TorusLimit.Bridge.CommonLimitClient
import SquareIce.Components.ActualJordanCutArmBridge
import SquareIce.Components.ActualFullPlaneComponentStatistics
import SquareIce.TorusLimit.UnpinnedComponentFiniteness
import SquareIce.TorusLimit.PlanarExteriorSeedIdentification
import SquareIce.TorusLimit.OddFaceInPlanarComponent

/-! Unelaborated candidate: the cited DKKLM boundedness and arrow marginal directly supply the common native E1/E3 event. No oriented cut-arm counter is needed for this step. -/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open UnsignedCovariance SquareIce.TorusLimit SquareIce.EnvironmentCompact
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge

noncomputable section

theorem commonLimit_nativeRealization_of_unpinned_boundedness
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (hb : ∀ᵐ s ∂μ, ∀ seed, OddFace seed →
      Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (height s))ᶜ (Pick.toReal seed))) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    (Tendsto evenTorusProbability atTop (𝓝 E.law)) ∧
    (Tendsto balancedProbability atTop (𝓝 E.law)) ∧
    (Tendsto zeroWindingProbability atTop (𝓝 E.law)) ∧
    (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
    CoherentE3Input E.model ∧
    ∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      (∀ᵐ ω ∂E.model.π,
        (∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
          Bornology.IsBounded
            (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) ∧
        (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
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
  have hraw : Tendsto evenTorusProbability atTop (𝓝 E.law) := by
    exact H.evenTorus_tendsto
  have hbal : Tendsto balancedProbability atTop (𝓝 E.law) :=
    (commonLimitCertificate H U).balanced_tendsto
  have hzero : Tendsto zeroWindingProbability atTop (𝓝 E.law) :=
    (commonLimitCertificate H U).zeroWinding_tendsto
  have hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π := by
    intro i
    unfold boundedComponentFlip FiniteComponentAt
    simpa only [E1.BalancedPlaneLimit.model_pi] using
      (SquareIce.Components.measurePreserving_componentFlip_of_evenTorusLimit
        hraw i.1 i.2)
  have hE3 : CoherentE3Input E.model :=
    coherentE3Input_of_all_native_flips E.model hflip
  have hall : ∀ᵐ ω ∂E.model.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    ae_allOddFacesFinite_of_unpinned_agreementComponents harrows hπ height hheight hb
  have hplanar : ∀ᵐ ω ∂E.model.π,
      ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
        Bornology.IsBounded
          (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p) := by
    filter_upwards [hall] with ω hω
    intro p hp
    apply isBounded_planarComponent_of_allOddFaces (h := normalizedHeight ω) ?_ hp
    intro v hv
    exact isBounded_planarComponent_of_finite_complementComponent
      (normalizedHeight ω) hv (hω ⟨v, hv⟩)
  let hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω :=
    fun i => hall.mono (fun _ω hω => hω i)
  refine ⟨hraw, hbal, hzero, hflip, hE3, hfinite, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hplanar, hall] with ω hp hω
    refine ⟨hp, hω, fun _s i _hi => hω i, ?_, ?_⟩
    · intro u v p
      exact height_sub_eq_globalNormalizedPathSum hω p
    · intro n u v huv hu
      exact globalNormalizedBandGradient_eq_masked_height
        (AEActualBandData.dyadicBand E.model hfinite n)
        (AEActualBandData.saturated_isSeedSaturated E.model (dyadicScale n) hfinite)
        huv hu (hω ⟨v, oddFace_of_even_adjacent huv hu⟩)
  · intro m n x y
    exact integral_originalCrossMoment_eq_unsignedCrossKernel hE3 hfinite m n x y
  · intro m n hmn x y
    exact integral_originalCrossMoment_of_ne_of_unsignedKernel hE3 hfinite hmn x y
  · intro s σ B hB
    exact integral_markedSignEvent_eq_fair hE3 σ B hB


end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
