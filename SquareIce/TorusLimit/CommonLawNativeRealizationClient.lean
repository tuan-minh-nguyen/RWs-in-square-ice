import SquareIce.TorusLimit.CommonLawNativeRealization
import SquareIce.Components.PositiveConditionalSignLaw

/-!
# Consumers of the native common-law realization

This client keeps the DCHLRR height input and the positive conditioning
 denominator explicit.  Every field below is evaluated on the model made by
the same `commonLimitCertificate H U` as the native realization theorem.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.Client

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open FullPlaneSignLaw.PositiveConditioning UnsignedCovariance
open SquareIce.TorusLimit SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.CommonTorusLimitReversible
open SquareIce.TorusLimit.StoppedWalkHeightVariance
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight

noncomputable section

/-- On the constructed common model, the transferred DCHLRR logarithmic
height estimate, all planar boundedness, and an exact positive-denominator
conditional sign probability hold simultaneously.  The hypotheses `hpos` and
`hstratum` are genuine properties of the selected event, not inferred from
maximal entropy or the sign law. -/
theorem commonLimit_nativeRealization_heightVariance_planar_and_conditional_markedSignProbability
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (hvar : PositiveLogTorusDCHLRRInput)
    {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment)
    (hB : MeasurableSet[selectedGeometrySigma] B) (n : ℕ)
    (hstratum : ∀ᵐ ω ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict B,
      FairStratum σ n ω)
    (hpos : 0 < (commonLimitCertificate H U).balancedPlaneLimit.model.π.real B) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    (Tendsto balancedProbability atTop (𝓝 E.law)) ∧
    (Tendsto zeroWindingProbability atTop (𝓝 E.law)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ z : Lattice,
      K⁻¹ * Real.log (1 + stoppedWalkRadius z) ≤ V E.model z ∧
        V E.model z ≤ (2 * K) * Real.log (1 + stoppedWalkRadius z)) ∧
    (∀ᵐ ω ∂E.model.π,
      ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
        Bornology.IsBounded
          (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) ∧
    E.model.π.real (B ∩ MarkedSignEvent σ) / E.model.π.real B =
      (2 ^ n : ℝ)⁻¹ := by
  dsimp only
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  obtain ⟨_hraw, hbal, hzero, _hflip, hE3, _hfinite, hAE,
    _hcov, _hcross, _hsign⟩ :=
    commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  refine ⟨hbal, hzero,
    (commonLimitCertificate H U).log_heightVariance_on_stoppedWalkRadius hvar, ?_, ?_⟩
  · filter_upwards [hAE] with ω hω
    exact hω.1
  · exact conditional_markedSignProbability_of_fixedStratum
      hE3 σ B hB n hstratum hpos

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.Client

#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.Client.commonLimit_nativeRealization_heightVariance_planar_and_conditional_markedSignProbability
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.Client.commonLimit_nativeRealization_heightVariance_planar_and_conditional_markedSignProbability
