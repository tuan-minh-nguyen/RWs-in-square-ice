import SquareIce.TorusLimit.MeasurablePlanarExteriorSelectionClient
import SquareIce.TorusLimit.MeasurablePlanarExteriorCellMomentsClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed inventory for the measurable planar exterior
selector and its native common-model client. Generated, private and
metadata-only entries are retained and receive individual axiom checks. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.MeasurablePlanarExteriorSelection, #[
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.RightmostComponentFace,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.measurable_rightmostComponentFace,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.exists_rightmostComponentFace,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.FiniteComponentEnvironment,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.rightmostCodePredicate,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.exists_rightmostCode,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.rightmostComponentFaceCode,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedRightmostComponentFace,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedRightmostComponentFace_spec,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.measurableSet_rightmostCodePredicate,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.measurable_selectedRightmostComponentFace,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedPlanarExteriorInterfaceSeed,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedRightmostComponentFaceOrZero,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedRightmostComponentFaceOrZero_of_finite,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.measurable_selectedRightmostComponentFaceOrZero,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedPlanarExteriorInterfaceSeed_v,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedPlanarExteriorInterfaceSeed_u,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedPlanarExteriorInterfaceSeed_z,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedPlanarExteriorInterfaceSeed_w,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.measurable_selectedPlanarExteriorInterfaceSeed_vertices,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedPlanarExteriorInterfaceSeed_external,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.selectedPlanarExteriorInterfaceSeed_potential,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.ae_all_selectedPlanarExteriorInterface,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.commonDyadicExterior_ae_all_selectedPlanarExteriorInterface]),
    (`SquareIce.TorusLimit.MeasurablePlanarExteriorSelectionClient, #[
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.Client.commonLimit_native_measurablePlanarExteriorSelection,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.Client.commonLimit_measurable_selectedRightmostComponentFaceOrZero]),
    (`SquareIce.TorusLimit.MeasurablePlanarExteriorCellMomentsClient, #[
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.CellMomentsClient.commonDyadicCellMoments_measurablePlanarExteriorSelection])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactAxiomInfoUnavailable : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "private" else "publicGenerated"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"PLANSELECT-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"PLANSELECT-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms in {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomInfoUnavailable := artifactAxiomInfoUnavailable + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"PLANSELECT-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"PLANSELECT-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
