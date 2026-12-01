import SquareIce.TorusLimit.CommonLawCoherentGeometry
import SquareIce.TorusLimit.M2PlanarRadiusPaperClient
import SquareIce.TorusLimit.Bridge.CommonLimitClient
import SquareIce.Components.ActualJordanCutArmBridge
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
# Native common-law realization with the actual Jordan cut-arm tail

The accepted common rectangular-limit certificate constructs one E1 model.
A `CrossingArmTails` record is then required on that model's own measure,
with its counter identified pointwise with `actualJordanCutArmK`.  No second
source space, separately selected height representative, arrow-law equality,
or raw-limit premise is needed.  The retained tail is the actual quadratic
arm estimate, including its prefactor two and the current fixed-angle arm
convention.

On that same model we obtain bounded planar components, one-copy saturated
band geometry, native DLR flips, coherent signs, unsigned covariances, and
the marked-sign event law.  The three finite-volume families still converge
to this same law by the closed maximal-entropy common-limit client.
-/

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

/-- The first defect of the actual Jordan cut-arm counter controls exactly
the no-Jordan-circuits event at inner radius four.  The source prefactor two
is retained; it is not hidden by changing the counter or the exponent. -/
private lemma noJordanCircuit_tail_of_actualJordanCutArmTails
    (D : StationaryModel)
    (A : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (v : Lattice) (R : ℕ) (hR : 8 ≤ R) :
    D.π {ω | ¬ Nonempty (JordanNestedAlternatingCircuits
      (normalizedHeight ω) v 4 R)} ≤
        ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ A.beta) := by
  have hRreal : (8 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hrR : (4 : ℝ) ≤ (R : ℝ) / 2 := by linarith
  calc
    D.π {ω | ¬ Nonempty (JordanNestedAlternatingCircuits
        (normalizedHeight ω) v 4 R)} ≤
        D.π {ω | 1 ≤ A.K ω v (R : ℝ) 4} := by
      apply measure_mono
      intro ω hω
      change ¬ Nonempty (JordanNestedAlternatingCircuits
        (normalizedHeight ω) v 4 R) at hω
      change 1 ≤ A.K ω v (R : ℝ) 4
      rw [hK]
      simp [actualJordanCutArmK, hω]
    _ ≤ ENNReal.ofReal
        (2 * (4 / (R : ℝ)) ^ (A.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
      A.quadratic_arm_tail v (R : ℝ) 4 1 (by norm_num) hrR
    _ = ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ A.beta) := by norm_num

/-- **One constructed common-intended-law model with native geometry and
signs.**  `H` is the genuine arbitrary-rectangle limit and `U` is the cited
maximal-entropy uniqueness input.  The only further law-level input is the
explicit quadratic/rectangle tail record on the resulting model itself;
none of the conclusions is supplied as a new hypothesis. -/
theorem commonLimit_nativeRealization_of_actualJordanCutArmTails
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
  have hheight : ∀ᵐ ω ∂E.model.π,
      HeightRep ω (normalizedHeight ω) ∧ Even (normalizedHeight ω 0) :=
    ae_of_all _ (fun ω => ⟨normalizedHeight_rep ω, by simp⟩)
  have hplanar : ∀ᵐ ω ∂E.model.π,
      ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
        Bornology.IsBounded
          (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p) := by
    apply ae_allPlanarComponents_bounded_of_two_mul_circuit_tail
      (μ := E.model.π) (π := E.model.π)
      (arrows := fun ω : Environment => ω) (height := normalizedHeight)
      measurable_id.aemeasurable (by simp) hheight A.beta_pos
    intro v _hv R hR
    exact noJordanCircuit_tail_of_actualJordanCutArmTails E.model A hK v R hR
  have hradius : ActualRadiusCircuitInterface E.model A :=
    actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  have hall : ∀ᵐ ω ∂E.model.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    ae_allOddFacesFinite_of_crossingArmTails E.model A hradius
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

#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.commonLimit_nativeRealization_of_actualJordanCutArmTails
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.commonLimit_nativeRealization_of_actualJordanCutArmTails
