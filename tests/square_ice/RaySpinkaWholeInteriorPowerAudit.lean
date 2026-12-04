/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellProperInteriorCovariance
import SquareIce.Probability.RaySpinkaProtectedWholeInteriorLimitClient
import tests.square_ice.RaySpinkaWholeInteriorPowerClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for the protected
whole-interior power/covariance fragment. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaWholeInteriorPower
  let limitClient := `SquareIce.Probability.RaySpinkaProtectedWholeInteriorLimitClient
  let cells := `SquareIce.Analysis.O3ContiguousCellProperInteriorCovariance
  let client := `tests.square_ice.RaySpinkaWholeInteriorPowerClient
  let sourceRequired : Array Name := #[
    `SquareIce.RaySpinka.WholeInteriorPower.finiteColoringDisagreement_eq_properInteriorDisagreement,
    `SquareIce.RaySpinka.WholeInteriorPower.protectedArrowSupportDisagreement_eq_preimage,
    `SquareIce.RaySpinka.WholeInteriorPower.measureReal_map_protectedColoringOutput_properInteriorDisagreement_le,
    `SquareIce.RaySpinka.WholeInteriorPower.finiteProtectedColors,
    `SquareIce.RaySpinka.WholeInteriorPower.protectedArrowSupportDisagreement_finite_eq,
    `SquareIce.RaySpinka.WholeInteriorPower.couplingProbability_finiteProtected_eq,
    `SquareIce.RaySpinka.WholeInteriorPower.rawSecondResampling_real_protected_le_two_power,
    `SquareIce.RaySpinka.WholeInteriorPower.abs_covariance_le_of_nativeInteriorExteriorCoupling_q,
    `SquareIce.RaySpinka.WholeInteriorPower.abs_covariance_le_of_nativeInteriorExteriorCoupling_q_power,
    `SquareIce.RaySpinka.WholeInteriorPower.abs_covariance_le_of_properInteriorExteriorCoupling_q_power,
    `SquareIce.RaySpinka.WholeInteriorPower.wholeSupport_hsep_of_arrowBases_outsideColorCube,
    `SquareIce.RaySpinka.WholeInteriorPower.normalizedCumulativeCell_signedCovariance_le_of_properInterior_whole]
  let limitRequired : Array Name := #[
    `SquareIce.RaySpinka.WholeInteriorPower.nonempty_properInteriorExteriorCoupling_of_protected_secondResampling,
    `SquareIce.RaySpinka.WholeInteriorPower.abs_covariance_le_of_properInteriorExteriorCoupling_balanced_q_power]
  let cellRequired : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ContiguousCellProperInteriorCovariance.not_mem_colorCube_of_far_coordinates,
    `SquareIce.ComponentBandBridge.O3ContiguousCellProperInteriorCovariance.far_coordinates_of_contiguousCells,
    `SquareIce.ComponentBandBridge.O3ContiguousCellProperInteriorCovariance.arrowBases_outsideColorCube_of_contiguousCells,
    `SquareIce.ComponentBandBridge.O3ContiguousCellProperInteriorCovariance.coherent_contiguous_signedCovariance_le_of_properInterior_whole_far,
    `SquareIce.ComponentBandBridge.O3ContiguousCellProperInteriorCovariance.coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_properInterior_whole]
  let noRequired : Array Name := #[]
  let targets : Array (Name × Array Name) := #[
    (source, sourceRequired), (limitClient, limitRequired),
    (cells, cellRequired), (client, noRequired)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if target != client && indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"M4POWER-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"M4POWER-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"M4POWER-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"M4POWER-AUDIT-OK|{target}"
    logInfo m!"M4POWER-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"M4POWER-AUDIT-OK|all-modules"
  logInfo m!"M4POWER-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
