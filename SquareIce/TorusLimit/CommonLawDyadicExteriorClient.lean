import SquareIce.TorusLimit.CommonLawDyadicExterior

/-!
# Native full-plane consumer of the common dyadic exterior package

The consumer below is at the ordinary odd face `(1,0)`.  On one AE event it
obtains the canonical exterior seed, every genuine northeast external-edge
cut, and an actual signed exterior circuit with its nesting/sign-alternation
input in the zeroth dyadic band.  It also consumes the measurable full-plane
radius and its tail from the same realization package.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.Client

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawWindowChangingBand
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentWindowChangingBand
open SquareIce.ComponentBandBridge.O1O3ProtectiveBatch
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior

noncomputable section

/-- Extract one actual full-plane index's exterior geometry at dyadic level
zero from the common event. -/
theorem ae_canonicalExterior_and_dyadic_zero_order_of_realization
    {E : E1.BalancedPlaneLimit}
    {A : CrossingArmTails Environment Lattice Lattice E.model.π}
    {hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω}
    {hcross : ActualSameScaleCrossingInterface E.model A}
    {P : ActualUniformPositiveCircuitInput E.model}
    {X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand E.model hfinite n)}
    (R : CommonDyadicExteriorRealization E A hfinite hcross P X)
    (i : OddFaceIndex) :
    ∀ᵐ ω ∂E.model.π,
      CanonicalExteriorSeedAt i ω ∧ NortheastExternalEdgesAt i ω ∧
      ∃ hf : (AEActualBandData.dyadicBand E.model hfinite 0).AllFiniteAt ω,
        SignedAgreementCircuit (normalizedHeight ω)
          ((X 0).boundarySign ω i) ((X 0).circuit ω i) ∧
        ∃ N : Components.DKKLMInput ((X 0).geometry hf), ∀ x : Lattice,
          (X 0).SameScaleAlternationAt hf N x := by
  filter_upwards [R.ae_event] with ω hω
  obtain ⟨hf, _hsupport, hcircuits, N, hN⟩ := hω.2.2.2 0
  exact ⟨hω.2.1 i, hω.2.2.1 i, hf, hcircuits i, N, hN⟩

/-- The top-valued full-plane component radius is measurable and its tail is
the one carried by the same common realization. -/
theorem measurableRadius_and_tail_of_realization
    {E : E1.BalancedPlaneLimit}
    {A : CrossingArmTails Environment Lattice Lattice E.model.π}
    {hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω}
    {hcross : ActualSameScaleCrossingInterface E.model A}
    {P : ActualUniformPositiveCircuitInput E.model}
    {X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand E.model hfinite n)}
    (R : CommonDyadicExteriorRealization E A hfinite hcross P X)
    (i : OddFaceIndex) :
    Measurable (fun ω : Environment => componentRadiusTop (normalizedHeight ω) i.1) ∧
    ∀ L : ℝ, 64 ≤ L →
      E.model.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) i.1} ≤
        ENNReal.ofReal ((2 * (32 : ℝ) ^ A.beta) * L ^ (-A.beta)) := by
  exact ⟨measurable_componentRadiusTop i.1 i.2, R.radius_tail i⟩

/-- End-to-end common-limit consumer at `(1,0)`, retaining the actual signed
circuit and exterior order rather than a finite `NestedTent` witness. -/
theorem commonLimit_east_fullPlane_exterior_and_measurableRadius
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    let east : OddFaceIndex := ⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩
    ∀ (X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
        (B := AEActualBandData.dyadicBand E.model hfinite n)),
      (∀ n : ℕ, AEActualBandData.DKKLMFullPlaneInterface (X n)) →
      ∀ (_hcross : ActualSameScaleCrossingInterface E.model A)
        (_P : ActualUniformPositiveCircuitInput E.model),
      (∀ᵐ ω ∂E.model.π,
        CanonicalExteriorSeedAt east ω ∧ NortheastExternalEdgesAt east ω ∧
        ∃ hf : (AEActualBandData.dyadicBand E.model hfinite 0).AllFiniteAt ω,
          SignedAgreementCircuit (normalizedHeight ω)
            ((X 0).boundarySign ω east) ((X 0).circuit ω east) ∧
          ∃ N : Components.DKKLMInput ((X 0).geometry hf), ∀ x : Lattice,
            (X 0).SameScaleAlternationAt hf N x) ∧
      (Measurable (fun ω : Environment =>
        componentRadiusTop (normalizedHeight ω) east.1) ∧
      ∀ L : ℝ, 64 ≤ L →
        E.model.π {ω | ENNReal.ofReal L <
          componentRadiusTop (normalizedHeight ω) east.1} ≤
          ENNReal.ofReal ((2 * (32 : ℝ) ^ A.beta) * L ^ (-A.beta))) := by
  dsimp only
  intro X hX _hcross _P
  let east : OddFaceIndex := ⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩
  let Q := commonLimit_nativeRealization_commonDyadicExterior H U A hK X hX _hcross _P
  exact ⟨ae_canonicalExterior_and_dyadic_zero_order_of_realization Q east,
    measurableRadius_and_tail_of_realization Q east⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.Client
