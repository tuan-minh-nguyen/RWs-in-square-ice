/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane
import SquareIce.Components.O1UnpinnedContinuousNestingClient
import SquareIce.Components.O1FirstDefect

set_option autoImplicit false
set_option warningAsError true

/-!
# Common-law realization transported from a genuine unpinned source

The native positive Jordan circuit used by planar boundedness has inner
support `4`, whereas the continuous source circuit has inner support `5` at
real inner radius `4`.  The positive source witness is retained throughout;
it is not replaced by the union of the two orientations.
-/

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.TorusLimit SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.OrderedRectangleCrossings

namespace SquareIce.UnpinnedDKKLM

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

/-- Widen a positive signed Jordan pair while preserving its orientation.
This is the positive-orientation specialization of the geometry in
`O1FirstDefect.twoOrientation_widen_inner`; retaining that orientation is
necessary before applying `JordanNestedSignedCircuits.toLegacy`. -/
private def widenInnerPositive
    {h : Lattice → ℤ} {seed : Lattice} {q r R : ℕ}
    (A : JordanNestedSignedCircuits h seed r R 1 (-1)) (hqr : q ≤ r) :
    JordanNestedSignedCircuits h seed q R 1 (-1) where
  outer := A.outer
  inner := A.inner
  outer_ann := by
    have ho := A.outer_ann
    rw [CircuitInAnnulus] at ho ⊢
    exact ho.imp fun _ hz => ⟨hz.1, hqr.trans hz.2⟩
  inner_ann := by
    have hi := A.inner_ann
    rw [CircuitInAnnulus] at hi ⊢
    exact hi.imp fun _ hz => ⟨hz.1, hqr.trans hz.2⟩
  outer_signed := A.outer_signed
  inner_signed := A.inner_signed
  inner_inside := A.inner_inside
  nested := A.nested

/-- The first defect of the real-radius continuous source counter controls
planar boundedness' literal positive Jordan event at inner radius four. -/
theorem noJordanCircuit_tail_of_source
    (S : SourceInput D μ arrows height)
    (v : Lattice) (R : ℕ) (hR : 8 ≤ R) :
    D.π {ω | ¬ Nonempty (JordanNestedAlternatingCircuits
      (normalizedHeight ω) v 4 R)} ≤
        ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ S.beta) := by
  have hRreal : (8 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hrR : (4 : ℝ) ≤ (R : ℝ) / 2 := by linarith
  have hshift : (4 : ℝ) + 1 ≤ (R : ℝ) - 1 := by linarith
  calc
    D.π {ω | ¬ Nonempty (JordanNestedAlternatingCircuits
        (normalizedHeight ω) v 4 R)} ≤
        D.π {ω | 1 ≤ (toCrossingArmTails S).K ω v (R : ℝ) 4} := by
      apply measure_mono
      intro ω hω
      change 1 ≤ (toCrossingArmTails S).K ω v (R : ℝ) 4
      by_contra hn
      have hzero : (toCrossingArmTails S).K ω v (R : ℝ) 4 = 0 := by omega
      rw [toCrossingArmTails_K_valid S ω v hshift] at hzero
      have hc := (actualContinuousK_eq_zero_iff ω (Pick.toReal v) hshift).mp hzero
      obtain ⟨A⟩ := nonempty_jordanNestedSignedCircuits_of_continuousNestedCircuit
        (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ (R : ℝ)) hc.1
      norm_num at A
      exact hω ⟨(widenInnerPositive A (by decide : 4 ≤ 5)).toLegacy⟩
    _ ≤ ENNReal.ofReal
        (2 * (4 / (R : ℝ)) ^ (S.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
      (toCrossingArmTails S).quadratic_arm_tail v (R : ℝ) 4 1 (by norm_num) hrR
    _ = ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ S.beta) := by norm_num

end

end SquareIce.UnpinnedDKKLM

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSourceRealization

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open UnsignedCovariance SquareIce.EnvironmentCompact
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.UnpinnedDKKLM

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

/-- One common rectangular limit with native geometry and signs, transported
from a genuine source on that model's own arrow law.  `S` is not an assertion
that the continuous and fixed-angle Jordan counters coincide. -/
theorem commonLimit_nativeRealization_of_source
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (S : SourceInput (commonLimitCertificate H U).balancedPlaneLimit.model
      μ arrows height) :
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
  have hraw : Tendsto evenTorusProbability atTop (𝓝 E.law) := H.evenTorus_tendsto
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
      measurable_id.aemeasurable (by simp) hheight S.beta_pos
    intro v _hv R hR
    exact noJordanCircuit_tail_of_source S v R hR
  have hradius : ActualRadiusCircuitInterface E.model (toCrossingArmTails S) :=
    actualRadiusCircuitInterface_of_source S
  have hall : ∀ᵐ ω ∂E.model.π, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
    ae_allOddFacesFinite_of_crossingArmTails E.model (toCrossingArmTails S) hradius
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

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSourceRealization

namespace SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane

open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSourceRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitInvariantAEPackage
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135
open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.UnpinnedDKKLM

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

/-- Physical common-plane statistics on the same common law, with only the
rectangular-limit, uniqueness and genuine-source premises.  The finite field,
AE crossing interface, first-defect estimate and all tail conclusions are
proved from `S`; no ordered-path or seed-indexed nesting premise is added. -/
theorem commonLimit_physicalCoherentCommonPlaneStatistics_of_source
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (S : SourceInput (commonLimitCertificate H U).balancedPlaneLimit.model
      μ arrows height) :
    PhysicalCoherentCommonPlaneStatistics
      (commonLimitCertificate H U).balancedPlaneLimit (toCrossingArmTails S)
      (actualOddFiniteField (commonLimitCertificate H U).balancedPlaneLimit.model
        (toCrossingArmTails S) (actualRadiusCircuitInterface_of_source S)) := by
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_source S
  let hfinite := actualOddFiniteField E.model (toCrossingArmTails S) R
  obtain ⟨hraw, hbal, hzero, hflip, hE3, hcanonical, hAE, _hcov, _horth, _hsign⟩ :=
    commonLimit_nativeRealization_of_source H U S
  have hfield : hfinite = hcanonical := Subsingleton.elim _ _
  subst hfinite
  have hcross : O1AECount.AEInterface E.model (toCrossingArmTails S) :=
    O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hcanonical
  have hphysical : ∀ᵐ ω ∂E.model.π, PhysicalDyadicOrderEvent E hcanonical ω := by
    filter_upwards [ae_exists_physicalGeometry_dkklm E.model hcanonical,
      ae_all_iff.mpr hcanonical] with ω hgeometry hfin
    obtain ⟨X, N, hplanar⟩ := hgeometry
    intro n
    refine ⟨hfin, X, N, hplanar,
      (canonicalDyadicExternalBoundaries E hcanonical n).geometry_planarSupport hfin,
      (canonicalDyadicExternalBoundaries E hcanonical n).signedCircuit ω hfin,
      fun x => ?_⟩
    exact physicalSameScaleGeometryAt _ _ _ X N x
  have hinterfaces : ∀ᵐ ω ∂E.model.π, ∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorInterfaceCertificate
        (AEActualBandData.dyadicBand E.model hcanonical n) ω i := by
    apply ae_all_iff.mpr
    intro n
    exact ae_all_nativeExteriorInterfaceCertificates
      (AEActualBandData.dyadicBand E.model hcanonical n)
  have hae : ∀ᵐ ω ∂E.model.π,
      PhysicalCoherentCommonPlaneEvent E hcanonical ω := by
    filter_upwards [hAE, hphysical, ae_all_canonicalDyadicExteriorCircuits E hcanonical,
      hinterfaces,
      O1PhysicalNesting.CommonPlane.ae_exact_orderedCrossingFamily E.model hcanonical]
      with ω hnative hp hcycles hseeds hfamilies
    refine ⟨hnative, ?_, ?_, hp, hcycles, hseeds, hfamilies⟩
    · intro i
      let hC : FiniteComponentAt i.1 ω := hnative.2.1 i
      let C := BoundedOddComponent.ofSeed i.1 i.2 hC
      refine ⟨hC, ?_⟩
      simpa only [C] using (canonicalExteriorInterfaceSeed_client C)
    · intro i
      let hC : FiniteComponentAt i.1 ω := hnative.2.1 i
      refine ⟨hC, ?_⟩
      intro v hv he
      exact ⟨oddCellCut_of_mem_planarExternalBoundary_northeast i.2 hv he,
        mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northeast i.2 hv he⟩
  exact {
    raw_limit := hraw
    balanced_limit := hbal
    zeroWinding_limit := hzero
    native_flip := hflip
    coherentE3 := hE3
    ae_event := hae
    radius_tail := by
      intro i L hL
      exact componentRadiusTop_tail_of_crossingArmTails E.model (toCrossingArmTails S)
        R i.1 L hL
    count_tail := O1AECount.measure_sourceSameScaleCount_ge_le_exp
      E.model (toCrossingArmTails S) hcross
    source_moments := O1AECount.exists_uniform_sourceDyadicEnergy_momentBound
      E.model (toCrossingArmTails S) hcross
    increment_l2 := fun x =>
      summable_integral_dyadicIncrement_sq_of_source S hcross hE3 x
    increment_l4 := fun x =>
      summable_norm_dyadicIncrementLp4_of_source S hcross hE3 x }

end

end SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane

#check @SquareIce.UnpinnedDKKLM.noJordanCircuit_tail_of_source
#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSourceRealization.commonLimit_nativeRealization_of_source
#check @SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane.commonLimit_physicalCoherentCommonPlaneStatistics_of_source
#print axioms SquareIce.UnpinnedDKKLM.noJordanCircuit_tail_of_source
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSourceRealization.commonLimit_nativeRealization_of_source
#print axioms SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane.commonLimit_physicalCoherentCommonPlaneStatistics_of_source
