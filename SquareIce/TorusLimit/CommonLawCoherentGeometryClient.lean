import SquareIce.TorusLimit.CommonLawCoherentGeometry
import SquareIce.Components.PositiveConditionalSignLaw

/-! # Positive-denominator consumer of the common coherent geometry package -/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry.Client

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open FullPlaneSignLaw.PositiveConditioning UnsignedCovariance
open SquareIce.TorusLimit SquareIce.EnvironmentCompact

noncomputable section

/-- On the same common limit and with the same circuit-tail hypotheses, all
planar complementary components are bounded on one probability-one event,
and a positive selected event in a fixed compatible physical-component
stratum has the exact conditional marked-sign probability.  The positive
conditioning denominator is retained explicitly. -/
theorem ae_planarBounded_and_conditional_markedSignProbability
    (E : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E.law))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = E.model.π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ v : Lattice, OddFace v → ∀ R : ℕ, 8 ≤ R →
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) v 4 R)} ≤
        ENNReal.ofReal ((4 / (R : ℝ)) ^ β))
    {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment)
    (hB : MeasurableSet[selectedGeometrySigma] B) (n : ℕ)
    (hstratum : ∀ᵐ ω ∂E.model.π.restrict B, FairStratum σ n ω)
    (hpos : 0 < E.model.π.real B) :
    (∀ᵐ ω ∂E.model.π,
      ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
        Bornology.IsBounded
          (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) ∧
    E.model.π.real (B ∩ MarkedSignEvent σ) / E.model.π.real B =
      (2 ^ n : ℝ)⁻¹ := by
  obtain ⟨_hflip, hE3, _hfinite, hAE, _hcov, _hcross, _hsign⟩ :=
    commonLimit_nativeDLR_coherentE3_planar_oneCopy_unsignedCovariance
      E hraw harrows hπ height hheight hβ htail
  constructor
  · filter_upwards [hAE] with ω hω
    exact hω.1
  · exact conditional_markedSignProbability_of_fixedStratum
      hE3 σ B hB n hstratum hpos

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry.Client

#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry.Client.ae_planarBounded_and_conditional_markedSignProbability
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry.Client.ae_planarBounded_and_conditional_markedSignProbability
