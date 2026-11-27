/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCumulativePhaseOddRecovery
import SquareIce.InfiniteVolume.PhaseZeroEvenExtensionClient

/-!
# Nonzero actual-band client of the odd residual

The canonical covariant two-phase extension of the actual normalized band has
zero values at both origins. At the odd anchor on the square-ice sample `(0,1)`,
phase zero is nonzero while phase one vanishes. Hence the omitted mean-to-
unphased residual at that anchor is genuinely nonzero. This is the same
sixteen-environment orbit used by the reviewed finite nonvacuity clients, not a
Gaussian sign model or an asymptotic plane-law assertion.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery
open SquareIce.FiniteOrbitExample
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- Phase zero at the origin of the actual-band covariant extension. -/
theorem finiteOrbitNormalizedPhaseField_zero_origin (ω : Environment) :
    finiteOrbitNormalizedPhaseField.toFun 0 ω 0 =
      AEActualBandData.normalizedValue actualBand 0 ω := by
  unfold finiteOrbitNormalizedPhaseField
  rw [phaseFieldOfEven_zero_apply, finiteOrbitNormalizedEvenField_zero]

/-- Phase one at the origin evaluates the odd branch of the even extension at
`-phaseOneAnchor`; in particular it is not the phase-zero origin value. -/
theorem finiteOrbitNormalizedPhaseField_one_origin (ω : Environment) :
    finiteOrbitNormalizedPhaseField.toFun 1 ω 0 =
      AEActualBandData.normalizedValue actualBand phaseOneAnchor
        (translate (-phaseOneAnchor) ω) := by
  unfold finiteOrbitNormalizedPhaseField
  rw [phaseFieldOfEven_one_apply, zero_sub]
  change evenAnchorExtension phaseOneAnchor _ _ (translate phaseOneAnchor ω)
    (-phaseOneAnchor) = _
  rw [evenAnchorExtension]
  have ho : OddFace (-phaseOneAnchor) :=
    oddFace_neg_of_odd oddFace_phaseOneAnchor
  simp only [not_evenFace_of_oddFace ho, if_false]
  rw [translate_translate]
  congr 2

/-- Phase zero at twice the odd anchor uses the even, origin branch. -/
theorem finiteOrbitNormalizedPhaseField_zero_twoAnchor (ω : Environment) :
    finiteOrbitNormalizedPhaseField.toFun 0 ω (phaseOneAnchor + phaseOneAnchor) =
      AEActualBandData.normalizedValue actualBand 0
        (translate (phaseOneAnchor + phaseOneAnchor) ω) := by
  unfold finiteOrbitNormalizedPhaseField
  rw [phaseFieldOfEven_zero_apply]
  change evenAnchorExtension phaseOneAnchor _ _ ω
    (phaseOneAnchor + phaseOneAnchor) = _
  rw [evenAnchorExtension]
  have he : EvenFace (phaseOneAnchor + phaseOneAnchor) :=
    ComponentTranslation.evenFace_add_of_odd_of_odd
      oddFace_phaseOneAnchor oddFace_phaseOneAnchor
  simp only [he, if_true]

/-- Phase one at twice the anchor returns to the odd branch of the even
extension after the mandatory anchor translation. -/
theorem finiteOrbitNormalizedPhaseField_one_twoAnchor (ω : Environment) :
    finiteOrbitNormalizedPhaseField.toFun 1 ω (phaseOneAnchor + phaseOneAnchor) =
      AEActualBandData.normalizedValue actualBand phaseOneAnchor
        (translate phaseOneAnchor ω) := by
  unfold finiteOrbitNormalizedPhaseField
  rw [phaseFieldOfEven_one_apply]
  have hx : phaseOneAnchor + phaseOneAnchor - phaseOneAnchor = phaseOneAnchor := by
    abel
  rw [hx, finiteOrbitNormalizedEvenField_anchor]

/-- The exact charged normalized value needed by the odd-residual client. -/
theorem normalizedValue_anchor_sample31 :
    AEActualBandData.normalizedValue actualBand phaseOneAnchor
      (sampleEnv ((3, 1) : Vertex 4)) = -1 := by
  have hz : ¬ nonSingleton ((3, 1) : Vertex 4) := by decide +kernel
  change AEActualBandData.normalizedValue actualBand seed (sampleEnv ((3, 1) : Vertex 4)) = -1
  rw [SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTailClient.normalizedValue_sample_singleton hz,
    FiniteOrbitExample.value_sampleEnv_eq_heightEdge]
  simp only [hz, if_false]
  have hv : sampleHeight ((3, 1) : Vertex 4) seed -
      sampleHeight ((3, 1) : Vertex 4) (eastFace seed) = -1 := by
    decide +kernel
  exact_mod_cast hv

/-- The actual mean-to-unphased gradient residual is nonzero at twice the odd
anchor on the charged sample. No vanishing-mean or sign cancellation is used. -/
theorem phaseOddResidual_finiteOrbit_twoAnchor_sample01_ne_zero :
    (phaseOddResidualFace FiniteOrbitExample.model finiteOrbitNormalizedPhaseField
      (phaseOneAnchor + phaseOneAnchor)).toFun (sampleEnv ((0, 1) : Vertex 4)) ≠ 0 := by
  intro hzero
  simp only [phaseOddResidualFace, phaseOddField_apply] at hzero
  rw [finiteOrbitNormalizedPhaseField_zero_origin,
    finiteOrbitNormalizedPhaseField_one_origin,
    finiteOrbitNormalizedPhaseField_zero_twoAnchor,
    finiteOrbitNormalizedPhaseField_one_twoAnchor] at hzero
  have hplus : translate phaseOneAnchor (sampleEnv ((0, 1) : Vertex 4)) =
      sampleEnv ((1, 1) : Vertex 4) := by
    rw [translate_sampleEnv_mod,
      show vertexMod 4 phaseOneAnchor + ((0, 1) : Vertex 4) = (1, 1) by decide +kernel]
  have hminus : translate (-phaseOneAnchor) (sampleEnv ((0, 1) : Vertex 4)) =
      sampleEnv ((3, 1) : Vertex 4) := by
    rw [translate_sampleEnv_mod,
      show vertexMod 4 (-phaseOneAnchor) + ((0, 1) : Vertex 4) = (3, 1) by decide +kernel]
  have htwo : translate (phaseOneAnchor + phaseOneAnchor)
      (sampleEnv ((0, 1) : Vertex 4)) = sampleEnv ((2, 1) : Vertex 4) := by
    rw [translate_sampleEnv_mod,
      show vertexMod 4 (phaseOneAnchor + phaseOneAnchor) + ((0, 1) : Vertex 4) = (2, 1) by
        decide +kernel]
  rw [hplus, hminus, htwo, normalizedValue_origin_sampleEnv,
    normalizedValue_eq_zero_of_nonSingleton_at (by decide +kernel),
    normalizedValue_anchor_sample31] at hzero
  rw [normalizedValue_origin_sampleEnv] at hzero
  norm_num at hzero

/-- The direct recovery construction is therefore genuinely outside the old
four-face scalar-agreement regime on the same actual square-ice model. -/
theorem no_scalarAgreement_and_nonzero_phaseOddResidual
    (G : FiniteRangeFaceField) :
    IsEmpty (PhaseZeroScalarFaceAgreement FiniteOrbitExample.model G
      finiteOrbitNormalizedPhaseField) ∧
    (phaseOddResidualFace FiniteOrbitExample.model finiteOrbitNormalizedPhaseField
      (phaseOneAnchor + phaseOneAnchor)).toFun (sampleEnv ((0, 1) : Vertex 4)) ≠ 0 := by
  exact ⟨no_finiteRangeScalarFaceAgreement G,
    phaseOddResidual_finiteOrbit_twoAnchor_sample01_ne_zero⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client.finiteOrbitNormalizedPhaseField_zero_origin
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client.finiteOrbitNormalizedPhaseField_one_origin
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client.finiteOrbitNormalizedPhaseField_zero_twoAnchor
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client.finiteOrbitNormalizedPhaseField_one_twoAnchor
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client.normalizedValue_anchor_sample31
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client.phaseOddResidual_finiteOrbit_twoAnchor_sample01_ne_zero
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.Client.no_scalarAgreement_and_nonzero_phaseOddResidual
