import SquareIce.TorusLimit.CommonLawCanonicalE135
import SquareIce.Components.O1CommonPlanePhysicalInterface
import SquareIce.Components.O1SmallExponentIncrementTail

/-!
# Coherent common-plane statistics from an AE crossing comparison

The physical common-plane construction upgrades the same-scale count comparison
from an additional pointwise premise to an almost-everywhere consequence of
component finiteness.  This module intersects that comparison with the native
finite geometry, canonical exhaustive exterior circuits and selected-interface
certificates.  On the same event, every root and every real scale `t ≥ 32` has
an ordered alternating family of exactly the duplicate-free source count.

The statistical conclusions use only the resulting AE interface: the actual
count tail, all source-energy moments, and summability of the actual dyadic
increments.  No pointwise `ActualSameScaleCrossingInterface` or positive
protective-circuit record is assumed.  The rectangular common-limit and
maximal-entropy uniqueness inputs, the literal Jordan cut-arm identity, the
canonical DKKLM nesting/alternation input, and the two-orientation enclosure
probability remain explicit hypotheses.
-/

set_option warningAsError true

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Classical Set
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit
open SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.OrderedRectangleCrossings

namespace SquareIce.TorusLimit.O1CoherentCommonPlaneStatistics

open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135
open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4

noncomputable section

/-- One conull event with native finite geometry, canonical exterior geometry,
and exact physical ordered crossing families at every root and real scale. -/
def CoherentCommonPlaneEvent
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (ω : Environment) : Prop :=
  CanonicalE135Event E hfinite ω ∧
    ∀ (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t)

/-- The common-plane E1/E3/E4/E5 statistical package.  The tail constants are
computed by the AE representative `O1AECount.countData`; the random variable
in the event and in every integral is nevertheless the original source field. -/
structure CoherentCommonPlaneStatistics
    (E : E1.BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice E.model.π)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω) : Prop where
  raw_limit : Tendsto evenTorusProbability atTop (𝓝 E.law)
  balanced_limit : Tendsto balancedProbability atTop (𝓝 E.law)
  zeroWinding_limit : Tendsto zeroWindingProbability atTop (𝓝 E.law)
  native_flip : ∀ i : OddFaceIndex,
    MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π
  coherentE3 : CoherentE3Input E.model
  ae_event : ∀ᵐ ω ∂E.model.π, CoherentCommonPlaneEvent E hfinite ω
  radius_tail : ∀ (i : OddFaceIndex) (L : ℝ), 64 ≤ L →
    E.model.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) i.1} ≤
      ENNReal.ofReal ((2 * (32 : ℝ) ^ A.beta) * L ^ (-A.beta))
  count_tail : ∀ (x : Lattice) {t : ℝ}, 1 ≤ t → ∀ m : ℕ,
    E.model.π {ω | m ≤ sourceSameScaleCount (normalizedHeight ω) x t} ≤
      ENNReal.ofReal (ComponentCountData.uniformTailPrefactor
          (O1AECount.countData E.model A) *
        Real.exp (-ComponentCountData.countRate
          (O1AECount.countData E.model A) * (m : ℝ)))
  source_moments : ∀ p : ℕ, ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
    (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂E.model.π) ≤ Cp
  increment_l2 : ∀ x : Lattice,
    Summable (fun j => ∫ ω, dyadicIncrement E.model hfinite j x ω ^ 2 ∂E.model.π)
  increment_l4 : ∀ x : Lattice,
    Summable (fun j => ‖dyadicIncrementLp4 E.model hfinite j x‖)

/-- Construct the coherent package without a pointwise crossing premise or a
uniform positive-circuit input.  `hZ` is only the literal identity of the four
rectangle counters; it is not an independence or source-tail assertion. -/
theorem commonLimit_coherentCommonPlaneStatistics
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      A.Z ω x t d = actualOrderedCrossingZ ω x t d) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∀ (_hX : ∀ n : ℕ, DKKLMFullPlaneInterface
      (canonicalDyadicExternalBoundaries E hfinite n)),
      (∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
        E.model.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
          ENNReal.ofReal (2 * (r / R) ^ A.beta)) →
      CoherentCommonPlaneStatistics E A hfinite := by
  dsimp only
  intro hX hfirst
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  obtain ⟨hraw, hbal, hzero, hflip, hE3, hcanonical, hAE, _hcov, _horth, _hsign⟩ :=
    commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  have hfield : hfinite = hcanonical := Subsingleton.elim _ _
  subst hfinite
  have hcross : O1AECount.AEInterface E.model A :=
    O1PhysicalNesting.CommonPlane.aeInterface_of_Z_eq E.model A hZ hcanonical
  have hparents : ∀ᵐ ω ∂E.model.π, DyadicExteriorOrderEvent E hcanonical
      (fun n => canonicalDyadicExternalBoundaries E hcanonical n) ω := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [AEActualBandData.ae_sameScale_boundarySign_succ
      (canonicalDyadicExternalBoundaries E hcanonical n) (hX n)] with ω hω
    obtain ⟨hf, N, hN⟩ := hω
    exact ⟨hf, (canonicalDyadicExternalBoundaries E hcanonical n).geometry_planarSupport hf,
      (canonicalDyadicExternalBoundaries E hcanonical n).signedCircuit ω hf, N, hN⟩
  have hcommon : ∀ᵐ ω ∂E.model.π, CommonDyadicExteriorEvent E hcanonical
      (fun n => canonicalDyadicExternalBoundaries E hcanonical n) ω := by
    filter_upwards [hAE, hparents] with ω hω hp
    refine ⟨hω, ?_, ?_, hp⟩
    · intro i
      let hC : FiniteComponentAt i.1 ω := hω.2.1 i
      let C := BoundedOddComponent.ofSeed i.1 i.2 hC
      refine ⟨hC, ?_⟩
      simpa only [C] using (canonicalExteriorInterfaceSeed_client C)
    · intro i
      let hC : FiniteComponentAt i.1 ω := hω.2.1 i
      refine ⟨hC, ?_⟩
      intro v hv he
      exact ⟨oddCellCut_of_mem_planarExternalBoundary_northeast i.2 hv he,
        mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northeast i.2 hv he⟩
  have hinterfaces : ∀ᵐ ω ∂E.model.π, ∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorInterfaceCertificate
        (AEActualBandData.dyadicBand E.model hcanonical n) ω i := by
    apply ae_all_iff.mpr
    intro n
    exact ae_all_nativeExteriorInterfaceCertificates
      (AEActualBandData.dyadicBand E.model hcanonical n)
  have hae : ∀ᵐ ω ∂E.model.π, CoherentCommonPlaneEvent E hcanonical ω := by
    filter_upwards [hcommon, ae_all_canonicalDyadicExteriorCircuits E hcanonical,
      hinterfaces, O1PhysicalNesting.CommonPlane.ae_exact_orderedCrossingFamily
        E.model hcanonical] with ω hnative hcycles hseeds hfamilies
    exact ⟨⟨hnative, hcycles, hseeds⟩, hfamilies⟩
  exact {
    raw_limit := hraw
    balanced_limit := hbal
    zeroWinding_limit := hzero
    native_flip := hflip
    coherentE3 := hE3
    ae_event := hae
    radius_tail := by
      intro i L hL
      exact componentRadiusTop_tail_of_crossingArmTails E.model A R i.1 L hL
    count_tail := O1AECount.measure_sourceSameScaleCount_ge_le_exp E.model A hcross
    source_moments := O1AECount.exists_uniform_sourceDyadicEnergy_momentBound
      E.model A hcross
    increment_l2 := fun x =>
      summable_integral_dyadicIncrement_sq_of_small_arm_exponent
        E.model A R hcross hE3 x A.beta_pos hfirst
    increment_l4 := fun x =>
      summable_norm_dyadicIncrementLp4_of_small_arm_exponent
        E.model A R hcross hE3 x A.beta_pos hfirst }

end

end SquareIce.TorusLimit.O1CoherentCommonPlaneStatistics
