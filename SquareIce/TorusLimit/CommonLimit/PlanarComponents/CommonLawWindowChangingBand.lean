import SquareIce.Components.Bands.CoherentWindowChangingBand
import SquareIce.Components.Annuli.EnclosingCircuitProbability
import SquareIce.TorusLimit.CommonLimit.PlanarComponents.CommonLawNativeRealization

/-!
# One common law with quantitative changing windows and protection

The existing common rectangular limit supplies one E1 model, native flips,
corrected coherent E3, full marked signs, and the simultaneous native
finiteness/good-seed event.  We add the quantitative dyadic-window estimate
and the literal adjacent-face protective consumer using that same model and
that same finiteness witness.  The uniform positive circuit record remains
an explicit external statistical premise; it is not derived from the radius
tail or from a flat-sector assumption.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawWindowChangingBand

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentWindowChangingBand
open SquareIce.ComponentBandBridge.O1O3ProtectiveBatch
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail

noncomputable section

/-- The full simultaneous AE package attached to one chosen native finiteness
field.  This is a definition of the conclusion, not an input structure. -/
def SimultaneousNativeBandAEPackage (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω) : Prop :=
  ∀ᵐ ω ∂E.model.π,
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
          ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0)

/-- **Simultaneous intended-model realization with quantitative changing
windows.**  Eventually every initial dyadic window contains a level with the
explicit positive second-moment lower bound, uniformly at every odd centre.
The complete AE, covariance, off-diagonal, native-flip, corrected-E3 and
marked-sign representations are retained on one law.  The final protective
clause consumes the actual dyadic bands and the same `hfinite`; `P` is the
only additional premise beyond the established common-native realization. -/
theorem commonLimit_nativeRealization_quantitativeChangingWindows
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (P : ActualUniformPositiveCircuitInput
      (commonLimitCertificate H U).balancedPlaneLimit.model) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    (Tendsto evenTorusProbability atTop (𝓝 E.law)) ∧
    (Tendsto balancedProbability atTop (𝓝 E.law)) ∧
    (Tendsto zeroWindingProbability atTop (𝓝 E.law)) ∧
    (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
    CoherentE3Input E.model ∧
    (∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      SimultaneousNativeBandAEPackage E hfinite ∧
      (∀ i : OddFaceIndex, ∀ᶠ N : ℕ in atTop, ∃ n ≤ N,
        0 < (1 - (2 * (32 : ℝ) ^ A.beta) * ((2 : ℝ) ^ N) ^ (-A.beta)) /
            (N + 1 : ℝ) ∧
        (1 - (2 * (32 : ℝ) ^ A.beta) * ((2 : ℝ) ^ N) ^ (-A.beta)) /
            (N + 1 : ℝ) ≤
          ∫ ω, (AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite n) i.1 ω) ^ 2 ∂E.model.π) ∧
      (∀ (n : ℕ) {a x : Lattice} {q : ℕ} (L : ℝ) (_hL : 512 ≤ L)
        (_hax : Adjacent a x)
        (_hxq : x ∈ centeredFaceBox a q) (_hq : q < 4)
        (_haR : a ∈ centeredFaceBox a ⌊L / 8⌋₊)
        (_hxR : x ∈ centeredFaceBox a ⌊L / 8⌋₊)
        (_hscale : 1 + 4 * (⌊L / 8⌋₊ : ℝ) ≤
          (AEActualBandData.dyadicBand E.model hfinite n).scale),
        P.mass ≤ E.model.π {ω | ShellConstantBetween
          (AEActualBandData.dyadicBand E.model hfinite n) a x ω}) ∧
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
  have hradius : ActualRadiusCircuitInterface E.model A :=
    actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  have hwindow : ∀ i : OddFaceIndex, ∀ᶠ N : ℕ in atTop, ∃ n ≤ N,
      0 < (1 - (2 * (32 : ℝ) ^ A.beta) * ((2 : ℝ) ^ N) ^ (-A.beta)) /
          (N + 1 : ℝ) ∧
      (1 - (2 * (32 : ℝ) ^ A.beta) * ((2 : ℝ) ^ N) ^ (-A.beta)) /
          (N + 1 : ℝ) ≤
        ∫ ω, (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand E.model hfinite n) i.1 ω) ^ 2 ∂E.model.π := by
    intro i
    exact eventually_exists_normalizedValue_sq_window_pos hE3 hfinite A hradius i
  have hprotect : ∀ (n : ℕ) {a x : Lattice} {q : ℕ} (L : ℝ) (hL : 512 ≤ L)
      (hax : Adjacent a x)
      (hxq : x ∈ centeredFaceBox a q) (hq : q < 4)
      (haR : a ∈ centeredFaceBox a ⌊L / 8⌋₊)
      (hxR : x ∈ centeredFaceBox a ⌊L / 8⌋₊)
      (hscale : 1 + 4 * (⌊L / 8⌋₊ : ℝ) ≤
        (AEActualBandData.dyadicBand E.model hfinite n).scale),
      P.mass ≤ E.model.π {ω | ShellConstantBetween
        (AEActualBandData.dyadicBand E.model hfinite n) a x ω} := by
    intro n a x q L hL hax hxq hq haR hxR hscale
    exact measure_protective_ge_of_uniformPositiveInput_adjacent
      (AEActualBandData.dyadicBand E.model hfinite n) P L hL
      hax hxq hq haR hxR hscale
  exact ⟨hraw, hbal, hzero, hflip, hE3,
    ⟨hfinite, hAE, hwindow, hprotect, hcov, horth⟩, hsign⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawWindowChangingBand
