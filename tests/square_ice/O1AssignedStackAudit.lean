import SquareIce.TorusLimit.PeriodicLocalReplacement
import SquareIce.Components.BoxedComponentFlip
import SquareIce.Components.NativeJointComponentDLR
import SquareIce.Components.FullPlaneCoherentSignLaw
import SquareIce.TorusLimit.CommonLimitConstruction
import SquareIce.TorusLimit.BalancedDiagonalUniformity
import SquareIce.TorusLimit.BalancedPlaneE1
import SquareIce.Components.PositiveConditionalSignLaw
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/- Exact assigned-module inventory in the full imported environment.  Every
public, generated and canonical compiler-private declaration receives a full
signature, a literal axiom report and an independent recursive axiom guard. -/
run_cmd do
  let env ← getEnv
  let specs : Array (Name × Array String × Array String) := #[
    (`SquareIce.TorusLimit.PeriodicLocalReplacement,
     #[
      "SquareIce.TorusLimit.eventually_exists_periodicLocalInvolution",
      "SquareIce.TorusLimit.eventually_exists_periodicLocalReplacement",
      "SquareIce.TorusLimit.eventually_exists_periodicLocalReplacement._proof_1_1",
      "SquareIce.TorusLimit.eventually_exists_periodicLocalReplacement._proof_1_2",
      "SquareIce.TorusLimit.eventually_exists_periodicLocalReplacement._proof_1_3",
      "SquareIce.TorusLimit.eventually_exists_periodicLocalReplacement._simp_1_5",
      "SquareIce.TorusLimit.eventually_exists_periodicLocalReplacement._simp_1_6",
      "SquareIce.TorusLimit.eventually_finiteVolumeMeasure_preimage_eq_of_localInvolution",
      "SquareIce.TorusLimit.exists_arrowSites_for_normalizedHeight"],
     #[
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.arrowIntValue_arrowOfInt",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.arrowIntValue_injective",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.arrowOfInt",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.arrowOfInt.eq_1",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.heightArrowSites",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.intSumIndices",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.intSumIndices.match_1",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.intSum_eq_of_agree",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.localReplacementSites",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.localReplacementSites._proof_1",
      "_private.SquareIce.TorusLimit.PeriodicLocalReplacement.0.SquareIce.TorusLimit.localReplacementSites.eq_1"]),
    (`SquareIce.Components.BoxedComponentFlip,
     #[
      "SquareIce.Components.arrow_boxedComponentFlip_of_not_mem",
      "SquareIce.Components.arrow_boxedComponentFlip_of_not_mem._proof_1_4",
      "SquareIce.Components.arrow_boxedComponentFlip_of_not_mem._simp_1_2",
      "SquareIce.Components.arrow_boxedComponentFlip_of_not_mem._simp_1_3",
      "SquareIce.Components.boxedComponentFlip",
      "SquareIce.Components.boxedComponentFlip._proof_1",
      "SquareIce.Components.boxedComponentFlip.congr_simp",
      "SquareIce.Components.boxedComponentFlip.eq_1",
      "SquareIce.Components.boxedComponentFlip_involutive",
      "SquareIce.Components.continuous_boxedComponentFlip",
      "SquareIce.Components.continuous_boxedComponentFlip._simp_1_1",
      "SquareIce.Components.exists_arrowSites_boxedComponentFlip",
      "SquareIce.Components.measurePreserving_boxedComponentFlip_of_evenTorusLimit",
      "SquareIce.Components.measurePreserving_boxedComponentFlip_of_evenTorusLimit._proof_1_1",
      "SquareIce.Components.measurePreserving_componentFlip_of_evenTorusLimit",
      "SquareIce.Components.measurePreserving_componentFlip_of_evenTorusLimit._simp_1_3",
      "SquareIce.environmentComponentFlip.congr_simp"],
     #[
      "_private.SquareIce.Components.BoxedComponentFlip.0.SquareIce.Components.exists_arrowSites_of_mem_finiteArrowCylinders",
      "_private.SquareIce.Components.BoxedComponentFlip.0.SquareIce.Components.exists_arrowSites_of_mem_finiteArrowCylinders._simp_1_1",
      "_private.SquareIce.Components.BoxedComponentFlip.0.SquareIce.Components.exists_arrowSites_of_mem_finiteArrowCylinders._simp_1_2",
      "_private.SquareIce.Components.BoxedComponentFlip.0.SquareIce.Components.flip_difference_of_outside",
      "_private.SquareIce.Components.BoxedComponentFlip.0.SquareIce.Components.not_mem_boxFaces_of_sub_step",
      "_private.SquareIce.Components.BoxedComponentFlip.0.SquareIce.Components.tendsto_measureReal_of_clopen"]),
    (`SquareIce.Components.NativeJointComponentDLR,
     #[
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.actualSelectedSignObservable",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.actualSelectedSignObservable.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.actualSelectedSignObservable_nativeWord",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv._proof_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv._proof_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv._proof_3",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv._proof_4",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv._proof_5",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv._proof_6",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv._proof_7",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv._proof_8",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.addGroupFiberEquiv.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.card_addGroupFiber_eq",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.card_groupFiber_eq",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.coherentE3Input_of_all_native_flips",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.componentIndex_eq_iff_complementComponent_eq_of_good",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.componentParity",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.componentParity._proof_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.componentParity._proof_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.componentParity._simp_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.componentParity_apply",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.componentSeeds_eq_of_complementComponent_eq_of_good",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_actualSelectedSignObservable_nativeWord",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_add_comp_surjective",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_addMonoidHom",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_groupHom",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_groupHom._simp_1_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_groupHom._simp_1_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_groupHom._simp_1_3",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_groupHom._simp_1_4",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_groupHom._simp_1_5",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_groupHom._simp_1_6",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_comp_surjective_groupHom._simp_1_7",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.expect_indicator_actualSelectedSignObservable_nativeWord",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.fairSelectedSignObservable",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.fairSelectedSignObservable._proof_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.fairSelectedSignObservable.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.fair_sign_observable_of_all_native_flips",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.goodSeeds_nativeWordEquiv_iff",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._proof_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._proof_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._proof_3",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._proof_4",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._proof_5",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._proof_6",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._proof_7",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._proof_8",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._simp_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._simp_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._simp_3",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._simp_4",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._simp_5",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._simp_6",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv._simp_7",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.groupFiberEquiv.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.integrable_expect",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.integrable_fair_and_integral_of_surjective_wordAction",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.integral_expect",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.markedParity",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.markedParity.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.markedParity_univ_eq_componentParity",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.measurePreserving_nativeWordEquiv",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeOddSign_boundedComponentFlip_of_good",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeOddSign_nativeWordEquiv",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeOddSign_nativeWordEquiv._abel_1_3",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeSeedEquiv",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeSeedEquiv._proof_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeSeedEquiv._proof_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeSeedEquiv._proof_3",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeSeedEquiv.congr_simp",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeSeedEquiv_apply",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeWordEquiv",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeWordEquiv._f",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeWordEquiv._sunfold",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeWordEquiv.congr_simp",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeWordEquiv.match_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeWordEquiv_cons",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.nativeWordEquiv_nil",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.selectedField_nativeWordEquiv",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.selectedSignObservable_apply_nativeWordEquiv",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.surjective_componentParity",
      "SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.transportSigns_actual_nativeWordEquiv"],
     #[]),
    (`SquareIce.Components.FullPlaneCoherentSignLaw,
     #[
      "SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3.SelectedSignObservable.mk.congr_simp",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.ActualMarkSigns",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.ActualMarkSigns.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.FairStratum",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.FairStratum.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.MarkSignCompatible",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.MarkSignCompatible.congr_simp",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.MarkSignMatch",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.MarkSignMatch_unique",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.MarkedSignEvent",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.abs_markSignFairAverage_le_one",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.actual_markSignObservable",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.ae_allFinite_goodSeeds_of_crossingArmTails",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.componentIndex_eq_iff_of_complement_eq",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.componentIndex_surjective",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.exists_markSignMatch_iff",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.expect_markSignObservable",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.goodSeeds_and_complement_eq_of_agree_markedBox",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.heightLocallyPersistent_fairStratum",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.integrable_actual_markSignObservable",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.integrable_markSignFairAverage",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.integral_markedSignEvent_eq_fair",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.integral_marked_sign_fiber_nonvacuous",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignCompatible_iff_of_complement_eq",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignFairAverage",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignFairAverage._proof_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignFairAverage.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignFairAverage_eq_tsum",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignObservable",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignObservable._proof_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignObservable._proof_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markSignObservable.eq_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markedComponentRadius",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markedComponentRadius._proof_1",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.markedComponentRadius.congr_simp",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.measurableSet_fairStratum",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.measurableSet_goodSeeds_fullPlane",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.measurableSet_goodSeeds_fullPlane._simp_1_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.measurableSet_markedSignEvent",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.measurableSet_markedSignEvent._simp_1_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.measurable_markSignFairAverage",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.physicalComponent_eq_of_complement_eq",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.physicalComponent_eq_of_complement_eq_of_marks",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.physicalComponents_eq_of_complement_eq",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.physicalComponents_eq_of_complement_eq._simp_1_2",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.physicalComponents_eq_of_complement_eq._simp_1_3",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.simultaneous_fullPlane_marked_sign_law",
      "SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality.physicalComponents.eq_1"],
     #[]),
    (`SquareIce.TorusLimit.CommonLimitConstruction,
     #[
      "SquareIce.TorusLimit.CommonLimitConstruction.balanced_zeroWinding_tendsto_of_evenTorus",
      "SquareIce.TorusLimit.CommonLimitConstruction.boxLaw_shifted_balancedProbability",
      "SquareIce.TorusLimit.CommonLimitConstruction.boxLaw_shifted_eq_map_uniform_of_source",
      "SquareIce.TorusLimit.CommonLimitConstruction.boxLaw_shifted_zeroWindingProbability",
      "SquareIce.TorusLimit.CommonLimitConstruction.card_sectorShiftedBoxMap_fiber_le",
      "SquareIce.TorusLimit.CommonLimitConstruction.exists_balancedPlaneLimit_log_heightVariance",
      "SquareIce.TorusLimit.CommonLimitConstruction.exists_commonEvenSquareLimit",
      "SquareIce.TorusLimit.CommonLimitConstruction.logEuclideanFaceDistance",
      "SquareIce.TorusLimit.CommonLimitConstruction.log_card_sub_boundary_le_balancedBoxEntropy",
      "SquareIce.TorusLimit.CommonLimitConstruction.log_card_sub_boundary_le_balancedBoxEntropy._proof_1_1",
      "SquareIce.TorusLimit.CommonLimitConstruction.log_card_sub_boundary_le_zeroWindingBoxEntropy",
      "SquareIce.TorusLimit.CommonLimitConstruction.log_card_sub_boundary_le_zeroWindingBoxEntropy._proof_1_1",
      "SquareIce.TorusLimit.CommonLimitConstruction.measureMass_boxLaw_shifted_balancedProbability_le",
      "SquareIce.TorusLimit.CommonLimitConstruction.measureMass_boxLaw_shifted_balancedProbability_le._proof_1_1",
      "SquareIce.TorusLimit.CommonLimitConstruction.measureMass_boxLaw_shifted_zeroWindingProbability_le",
      "SquareIce.TorusLimit.CommonLimitConstruction.measureMass_boxLaw_shifted_zeroWindingProbability_le._proof_1_1",
      "SquareIce.TorusLimit.CommonLimitConstruction.paperHeightVariance",
      "SquareIce.TorusLimit.CommonLimitConstruction.sectorShiftedBoxMap",
      "SquareIce.TorusLimit.CommonLimitConstruction.sectorShiftedBoxMap.congr_simp",
      "SquareIce.TorusLimit.CommonLimitConstruction.sectorShiftedBoxMap_eq_boxRestriction",
      "SquareIce.TorusLimit.CommonLimitConstruction.tendsto_boxEntropy_of_isMaxEntropyColoringLaw",
      "SquareIce.TorusLimit.M7.uniformShiftMeasure.eq_1"],
     #[
      "_private.SquareIce.TorusLimit.CommonLimitConstruction.0.SquareIce.TorusLimit.CommonLimitConstruction.logEuclideanFaceDistance_bounds",
      "_private.SquareIce.TorusLimit.CommonLimitConstruction.0.SquareIce.TorusLimit.CommonLimitConstruction.tendsto_normalizedEntropyLower"]),
    (`SquareIce.TorusLimit.BalancedDiagonalUniformity,
     #[
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_rectangularLimit_of_uniform_slice_floor",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_rectangularLimit_of_uniform_slice_floor._proof_1",
      "SquareIce.TorusLimit.balanced_tendsto_of_rectangularLimit_of_uniform_slice_floor",
      "SquareIce.TorusLimit.exists_accelerated_diagonal_balancedLimit",
      "SquareIce.TorusLimit.exists_accelerated_diagonal_balancedLimit._proof_1_1",
      "SquareIce.TorusLimit.exists_accelerated_diagonal_balancedLimit._proof_1_2",
      "SquareIce.TorusLimit.exists_accelerated_diagonal_rectBalancedProbability",
      "SquareIce.TorusLimit.one_sub_pow_le_evenTorusVerticalPeriodProbability_of_uniform_slice_floor",
      "SquareIce.TorusLimit.rectBalancedProbability_evenSquare",
      "SquareIce.TorusLimit.rectBalancedProbability_square_finiteVolume",
      "SquareIce.TorusLimit.tendsto_evenTorusVerticalPeriodProbability_of_uniform_slice_floor",
      "SquareIce.TorusLimit.tendsto_evenTorusVerticalPeriodProbability_of_uniform_slice_floor._proof_1_1",
      "SquareIce.TorusLimit.tendsto_rectBalancedProbabilityMeasure_of_probability_tendsto_one"],
     #[
      "_private.SquareIce.TorusLimit.BalancedDiagonalUniformity.0.SquareIce.TorusLimit.exists_divergent_diagonal_tendsto_one"]),
    (`SquareIce.TorusLimit.BalancedPlaneE1,
     #[
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator._sizeOf_1",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator._sizeOf_inst",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.casesOn",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.ctorElim",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.ctorElimType",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.ctorIdx",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.noConfusion",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.noConfusionType",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.ofNat",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.ofNat_ctorIdx",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.rec",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.recOn",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.reflect",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.reflect.elim",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.reflect.sizeOf_spec",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.toCtorIdx",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.transpose",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.transpose.elim",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.transpose.sizeOf_spec",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit._sizeOf_1",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit._sizeOf_inst",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.ae_phase_of_ae",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.arrowCovariance_transpose",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.balanced_tendsto",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.casesOn",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.ctorIdx",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.generatedIsometry",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.generatedIsometry_cons",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.generatedIsometry_nil",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.generatorMap",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.generatorMap.match_1",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.heightGradientProductMoment_transpose",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.instDecidableEqIsometryGenerator",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.instDecidableEqIsometryGenerator._proof_1",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.instDecidableEqIsometryGenerator._proof_2",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.integral_arrow_eq_zero",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.integral_arrow_test",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.integral_arrow_test₂",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.law",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.law_unique",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.limit",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_generatedIsometry",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_generator",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_phaseFst",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_phaseGeneratedIsometry",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_phaseReverse",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_phaseTranslate",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_reflect",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_reverse",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_translate_generatedIsometry",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.measurePreserving_transpose",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.mk",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.mk._flat_ctor",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.mk.inj",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.mk.injEq",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.mk.noConfusion",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.mk.sizeOf_spec",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.model",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.model._proof_1",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.model._proof_2",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.model_pi",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.noConfusion",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.noConfusionType",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.normalizedHeightEquiv",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.normalizedHeight_reconstruction",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.normalizedHeight_reflect",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.normalizedHeight_reverse",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.normalizedHeight_translate",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.normalizedHeight_transpose",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.phaseGeneratedIsometry",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.phaseLaw",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.phaseReverse",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.rec",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.recOn",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.reflect_invariant",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.tendsto_balancedHeightSecondMoment",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.tendsto_integral_boundedContinuous",
      "SquareIce.TorusLimit.E1.BalancedPlaneLimit.transpose_invariant"],
     #[]),
    (`SquareIce.Components.PositiveConditionalSignLaw,
     #[
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.PositiveConditioning.conditional_markedSignProbability_of_fixedStratum",
      "SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.PositiveConditioning.measureReal_markedSignEvent_inter_of_fixedStratum"],
     #[])
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let fullEnv := env.setExporting false
  let mut total := 0
  let mut publicTotal := 0
  let mut privateTotal := 0
  for (modName, expectedPublic, expectedPrivate) in specs do
    let some index := env.getModuleIdx? modName
      | throwError "Module is not imported: {modName}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index && fullEnv.constants.contains name then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "Module has no declarations: {modName}"
    let publicDeclarations := declarations.filter fun name =>
      !name.toString.startsWith "_private."
    let privateDeclarations := declarations.filter fun name =>
      name.toString.startsWith "_private."
    let actualPublic := publicDeclarations.map fun name => name.toString
    let actualPrivate := privateDeclarations.map fun name => name.toString
    unless actualPublic == expectedPublic do
      throwError "Unexpected public/generated inventory in {modName}: {actualPublic}"
    unless actualPrivate == expectedPrivate do
      throwError "Unexpected canonical-private inventory in {modName}: {actualPrivate}"
    let privatePrefix := "_private." ++ modName.toString ++ "."
    for declaration in privateDeclarations do
      unless declaration.toString.startsWith privatePrefix do
        throwError "Noncanonical private declaration name: {declaration}"
    for declaration in declarations do
      let some info := fullEnv.find? declaration
        | throwError "Declaration hidden from full environment: {declaration}"
      logInfo m!"O1_SIGNATURE @{declaration} : {info.type}"
      let stx := mkIdent declaration
      unless declaration ==
          `SquareIce.TorusLimit.E1.BalancedPlaneLimit.IsometryGenerator.toCtorIdx do
        elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "{declaration} has disallowed axioms: {axioms.toList}"
      logInfo m!"O1_AXIOM_GUARD @{declaration}: {axioms.toList}"
    total := total + declarations.size
    publicTotal := publicTotal + publicDeclarations.size
    privateTotal := privateTotal + privateDeclarations.size
    logInfo m!"O1_AUDIT_MODULE {modName} declarations={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size}"
  logInfo m!"O1_AUDIT_OK modules={specs.size} declarations={total} public_generated={publicTotal} canonical_private={privateTotal}"
