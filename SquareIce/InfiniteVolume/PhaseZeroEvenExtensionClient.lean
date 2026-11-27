/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.PhaseZeroEvenExtension
import SquareIce.Components.OriginalCellAnisotropy
import SquareIce.Components.ComponentNormalizedProtectiveTailClient

/-!
# A charged finite-orbit obstruction to scalar phase-zero promotion

The literal `Unit`-indexed normalized actual band at scale `1/2` supplies the
values at the origin and the odd anchor `(1,0)`.  Its canonical even and phase
extensions are genuine bounded covariant fields.  No claim is made that these
extensions equal the whole fixed-seed band or the all-seed cumulative native
field.

On the sixteen-sample orbit, phase zero at the odd anchor is nonzero on the
singleton samples, whereas phase one at that anchor vanishes on every sample.
The singleton atom `(0,1)` has positive uniform measure.  Therefore the exact
`PhaseZeroScalarFaceAgreement` interface has no finite-range scalar promoter
for this constructed covariant phase field.  This is an actual obstruction to
applying the scalar bridge to this charged two-phase field, not an impossibility
statement for every other model or field.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTailClient
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel SquareIce.TorusLimit
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.FiniteOrbitExample
open SquareIce.FiniteOrbitExample.OriginalCell
open SquareIce.Environment.Torus
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The native even-covariant extension of the normalized actual band's two
anchor values.  Its scale and all band geometry remain those of `actualBand`. -/
noncomputable def finiteOrbitNormalizedEvenField : BoundedEvenCovariantFaceField :=
  evenAnchorExtensionField oddFace_phaseOneAnchor
    (fun ω => AEActualBandData.normalizedValue actualBand 0 ω)
    (fun ω => AEActualBandData.normalizedValue actualBand phaseOneAnchor ω)
    (AEActualBandData.measurable_normalizedValue actualBand 0)
    (AEActualBandData.measurable_normalizedValue actualBand phaseOneAnchor)
    (fun ω => AEActualBandData.norm_normalizedValue_le_sameScaleValueBound
      actualBand 0 ω)
    (fun ω => AEActualBandData.norm_normalizedValue_le_sameScaleValueBound
      actualBand phaseOneAnchor ω)

/-- The associated genuinely covariant two-phase field. -/
noncomputable def finiteOrbitNormalizedPhaseField : BoundedCovariantPhaseFaceField :=
  phaseFieldOfEven finiteOrbitNormalizedEvenField

@[simp] theorem finiteOrbitNormalizedEvenField_zero (ω : Environment) :
    finiteOrbitNormalizedEvenField.toFun ω 0 =
      AEActualBandData.normalizedValue actualBand 0 ω := by
  apply evenAnchorExtensionField_zero

@[simp] theorem finiteOrbitNormalizedEvenField_anchor (ω : Environment) :
    finiteOrbitNormalizedEvenField.toFun ω phaseOneAnchor =
      AEActualBandData.normalizedValue actualBand phaseOneAnchor ω := by
  apply evenAnchorExtensionField_self

@[simp] theorem finiteOrbitNormalizedPhaseField_zero_anchor (ω : Environment) :
    finiteOrbitNormalizedPhaseField.toFun 0 ω phaseOneAnchor =
      AEActualBandData.normalizedValue actualBand phaseOneAnchor ω := by
  unfold finiteOrbitNormalizedPhaseField
  rw [phaseFieldOfEven_zero_apply, finiteOrbitNormalizedEvenField_anchor]

/-- At the odd anchor, phase one evaluates the normalized band at its origin
in the anchor-translated environment. -/
theorem finiteOrbitNormalizedPhaseField_one_anchor (ω : Environment) :
    finiteOrbitNormalizedPhaseField.toFun 1 ω phaseOneAnchor =
      AEActualBandData.normalizedValue actualBand 0 (translate phaseOneAnchor ω) := by
  unfold finiteOrbitNormalizedPhaseField
  rw [phaseFieldOfEven_one_apply, sub_self, finiteOrbitNormalizedEvenField_zero]

/-- Translation on the actual four-torus sample orbit, with the representative
computed modulo four. -/
theorem translate_sampleEnv_mod (w : Lattice) (z : Vertex 4) :
    translate w (sampleEnv z) = sampleEnv (vertexMod 4 w + z) := by
  simpa only [sampleEnv, add_vadd] using
    (periodicLift_translate 4 (z +ᵥ torusHeightIceEnvironment 4 defectHeight) w).symm

/-- On the four exceptional samples the only marked component is too large for
the strict band.  Hence its normalized value vanishes at every face. -/
lemma normalizedValue_eq_zero_of_nonSingleton_at {z : Vertex 4}
    (hz : nonSingleton z) (x : Lattice) :
    AEActualBandData.normalizedValue actualBand x (sampleEnv z) = 0 := by
  obtain ⟨w, hw, hne⟩ := exists_ne_mem_of_nonSingleton hz
  have hnot : ¬ actualBand.IsActiveAt () x (sampleEnv z) := by
    rintro ⟨hC, hp, hlow, hupp⟩
    change dualRadius (normalizedHeight (sampleEnv z)) seed hC ≤
      2 * (1 / 2 : ℝ) at hupp
    have hr : 1 < dualRadius (normalizedHeight (sampleEnv z)) seed hC := by
      apply SingletonComponent.one_lt_dualRadius_of_mem_ne odd_seed hC
      · rwa [normalizedHeight_sampleEnv]
      · exact hne
    norm_num at hupp
    linarith
  have hempty : actualBand.components x (sampleEnv z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hnot (actualBand.mem_components.mp hi)
  rw [AEActualBandData.normalizedValue, hempty]
  simp

/-- The normalized actual band has zero origin value on every sample. -/
theorem normalizedValue_origin_sampleEnv (z : Vertex 4) :
    AEActualBandData.normalizedValue actualBand 0 (sampleEnv z) = 0 := by
  by_cases hz : nonSingleton z
  · exact normalizedValue_eq_zero_of_nonSingleton_at hz 0
  · exact normalizedValue_sample_origin hz

/-- At `(0,1)`, the marked component is a singleton and its normalized value
at the odd anchor is genuinely nonzero. -/
theorem normalizedValue_anchor_sample01_ne_zero :
    AEActualBandData.normalizedValue actualBand phaseOneAnchor
      (sampleEnv ((0, 1) : Vertex 4)) ≠ 0 := by
  have hz : ¬ nonSingleton ((0, 1) : Vertex 4) := by decide +kernel
  intro hzero
  have hi := normalizedIncrement_explicitSample_ne_zero
  apply hi
  unfold normalizedIncrement
  rw [normalizedValue_origin_sampleEnv, sub_zero]
  exact hzero

/-- The charged sample has nonzero mass under the finite uniform orbit law. -/
theorem orbitUniform_sample01_singleton_ne_zero :
    orbitUniform {((0, 1) : Vertex 4)} ≠ 0 := by
  rw [orbitUniform, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp [PMF.uniformOfFintype_apply]

/-- Phase one and phase zero do not agree almost everywhere at the odd anchor.
The eventual equality fails at the explicit positive-mass charged atom. -/
theorem not_ae_phaseOne_eq_phaseZero_anchor :
    ¬ (∀ᵐ ω ∂model.π,
      finiteOrbitNormalizedPhaseField.toFun 1 ω phaseOneAnchor =
        finiteOrbitNormalizedPhaseField.toFun 0 ω phaseOneAnchor) := by
  intro h
  have hms : MeasurableSet {ω |
      finiteOrbitNormalizedPhaseField.toFun 1 ω phaseOneAnchor =
        finiteOrbitNormalizedPhaseField.toFun 0 ω phaseOneAnchor} :=
    measurableSet_eq_fun
      (finiteOrbitNormalizedPhaseField.measurable_toFun 1 phaseOneAnchor)
      (finiteOrbitNormalizedPhaseField.measurable_toFun 0 phaseOneAnchor)
  change ∀ᵐ ω ∂orbitMeasure,
    finiteOrbitNormalizedPhaseField.toFun 1 ω phaseOneAnchor =
      finiteOrbitNormalizedPhaseField.toFun 0 ω phaseOneAnchor at h
  rw [orbitMeasure, ae_map_iff measurable_sampleEnv.aemeasurable hms] at h
  have heq := (ae_iff_of_countable.mp h) ((0, 1) : Vertex 4)
    orbitUniform_sample01_singleton_ne_zero
  rw [finiteOrbitNormalizedPhaseField_one_anchor,
    finiteOrbitNormalizedPhaseField_zero_anchor, translate_sampleEnv_mod,
    normalizedValue_origin_sampleEnv] at heq
  exact normalizedValue_anchor_sample01_ne_zero heq.symm

/-- **No scalar promoter for this charged covariant phase field.**  The four
origin/negative-face agreements cannot be repaired by changing only off-orbit
values: the general phase-blindness theorem contradicts the charged atom. -/
theorem no_finiteRangeScalarFaceAgreement (G : FiniteRangeFaceField) :
    IsEmpty (PhaseZeroScalarFaceAgreement model G finiteOrbitNormalizedPhaseField) where
  false A :=
    not_ae_phaseOne_eq_phaseZero_anchor
      (ae_phaseOne_eq_phaseZero_of_faceAgreement model G
        finiteOrbitNormalizedPhaseField A phaseOneAnchor)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.finiteOrbitNormalizedEvenField
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.finiteOrbitNormalizedPhaseField
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.normalizedValue_origin_sampleEnv
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.normalizedValue_anchor_sample01_ne_zero
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.not_ae_phaseOne_eq_phaseZero_anchor
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.no_finiteRangeScalarFaceAgreement
