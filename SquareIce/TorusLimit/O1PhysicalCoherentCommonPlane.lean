/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.O1CoherentCommonPlaneStatistics

set_option warningAsError true

/-!
# Coherent common-plane statistics on physical components

The old seed-indexed `DKKLMFullPlaneInterface` is not assumed here. Its
same-scale geometric clause is replaced by the native quotient by physical
odd components. The replacement keeps the exact source-count normalization,
strict physical nesting and alternating signs, and intersects them with the
canonical exterior certificates and exact ordered crossing families on one
conull event.

The probability inputs and the two-orientation enclosure estimate remain
explicit hypotheses. This is an intended-input statistical assembly, not a
construction of the balanced limit, a source-law realization, or O1.
-/

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit
open SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.OrderedRectangleCrossings
open SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane

open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitInvariantAEPackage
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135
open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4

noncomputable section

/-- Exact normalized same-scale geometry after quotienting duplicate marks to
physical components. The enumeration is innermost-to-outermost in the native
strict Jordan order; its consecutive boundary signs reverse. -/
def PhysicalSameScaleGeometryAt
    {D : StationaryModel} {ω : Environment}
    (B : AEActualBandData D OddFaceIndex)
    (hf : B.AllFiniteAt ω) (hcomplete : B.SeedComplete)
    (X : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry X)) (x : Lattice) : Prop :=
  let G := physicalGeometry X
  let s := B.physicalBand hf x
  let hs := B.physicalBand_finiteActive hf hcomplete X x
  letI := G.intervalLinearOrder N x s hs
  s.card = sourceSameScaleCount (normalizedHeight ω) x B.scale ∧
    ∀ (i : ℕ) (hi : i + 1 < Fintype.card s),
      G.boundarySign (G.intervalEnumeration N x s hs ⟨i + 1, hi⟩).1 =
        -G.boundarySign (G.intervalEnumeration N x s hs ⟨i, by omega⟩).1

/-- Native physical nesting proves the repaired same-scale clause; no
seed-indexed nesting interface is involved. -/
theorem physicalSameScaleGeometryAt
    {D : StationaryModel} {ω : Environment}
    (B : AEActualBandData D OddFaceIndex)
    (hf : B.AllFiniteAt ω) (hcomplete : B.SeedComplete)
    (X : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C)
    (N : DKKLMInput (physicalGeometry X)) (x : Lattice) :
    PhysicalSameScaleGeometryAt B hf hcomplete X N x := by
  unfold PhysicalSameScaleGeometryAt
  dsimp only
  exact ⟨B.physicalBand_card_eq_source hf hcomplete x,
    (physicalGeometry X).intervalEnumeration_boundarySign_succ N x _ _
      (B.physicalBand_intervalClosed hf hcomplete X N x)⟩

/-- At every dyadic scale, one choice of native physical exterior circuits
supplies strict nesting, planar support, exact source-count normalization and
sign alternation at every root. -/
def PhysicalDyadicOrderEvent
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (ω : Environment) : Prop :=
  ∀ n : ℕ,
    ∃ hf : (AEActualBandData.dyadicBand E.model hfinite n).AllFiniteAt ω,
      ∃ X : ∀ C : Comp (normalizedHeight ω), NativeExteriorEnclosure C,
        ∃ N : DKKLMInput (physicalGeometry X),
          PlanarSupportInput (physicalGeometry X) ∧
          PlanarSupportInput
            ((canonicalDyadicExternalBoundaries E hfinite n).geometry hf) ∧
          (∀ i : OddFaceIndex, SignedAgreementCircuit (normalizedHeight ω)
            ((canonicalDyadicExternalBoundaries E hfinite n).boundarySign ω i)
            ((canonicalDyadicExternalBoundaries E hfinite n).circuit ω i)) ∧
          ∀ x : Lattice, PhysicalSameScaleGeometryAt
            (AEActualBandData.dyadicBand E.model hfinite n) hf
            (AEActualBandData.seedComplete_of_isSeedSaturated _
              (AEActualBandData.saturated_isSeedSaturated E.model
                (dyadicScale n) hfinite)) X N x

/-- The common event retains the native finite geometry and canonical
certificates, but its nesting/alternation clause is indexed by actual physical
components. It also contains the exact ordered-crossing theorem at every root
and every real scale `t ≥ 32`. -/
def PhysicalCoherentCommonPlaneEvent
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (ω : Environment) : Prop :=
  NativeFiniteGeometryEvent E hfinite ω ∧
    (∀ i : OddFaceIndex, CanonicalExteriorSeedAt i ω) ∧
    (∀ i : OddFaceIndex, NortheastExternalEdgesAt i ω) ∧
    PhysicalDyadicOrderEvent E hfinite ω ∧
    (∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorCircuitCertificate
        (AEActualBandData.dyadicBand E.model hfinite n) ω i) ∧
    (∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorInterfaceCertificate
        (AEActualBandData.dyadicBand E.model hfinite n) ω i) ∧
    ∀ (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t)

/-- Common-plane statistics with the physically indexed geometric event.
All random variables are the original normalized source fields. -/
structure PhysicalCoherentCommonPlaneStatistics
    (E : E1.BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice E.model.π)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω) : Prop where
  raw_limit : Tendsto evenTorusProbability atTop (𝓝 E.law)
  balanced_limit : Tendsto balancedProbability atTop (𝓝 E.law)
  zeroWinding_limit : Tendsto zeroWindingProbability atTop (𝓝 E.law)
  native_flip : ∀ i : OddFaceIndex,
    MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π
  coherentE3 : CoherentE3Input E.model
  ae_event : ∀ᵐ ω ∂E.model.π, PhysicalCoherentCommonPlaneEvent E hfinite ω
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

/-- The repaired common-plane package needs no `_hX` premise. Physical
nesting and alternation are constructed from component finiteness, while the
ordered crossing comparison supplies the same statistical consequences as
before. -/
theorem commonLimit_physicalCoherentCommonPlaneStatistics
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      A.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      (commonLimitCertificate H U).balancedPlaneLimit.model.π
        (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ A.beta)) :
    PhysicalCoherentCommonPlaneStatistics
      (commonLimitCertificate H U).balancedPlaneLimit A
      (actualOddFiniteField (commonLimitCertificate H U).balancedPlaneLimit.model A
        (actualRadiusCircuitInterface_of_jordanCutArmK_eq
          (commonLimitCertificate H U).balancedPlaneLimit.model A hK)) := by
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  obtain ⟨hraw, hbal, hzero, hflip, hE3, hcanonical, hAE, _hcov, _horth, _hsign⟩ :=
    commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  have hfield : hfinite = hcanonical := Subsingleton.elim _ _
  subst hfinite
  have hcross : O1AECount.AEInterface E.model A :=
    O1PhysicalNesting.CommonPlane.aeInterface_of_Z_eq E.model A hZ hcanonical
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

end SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane
