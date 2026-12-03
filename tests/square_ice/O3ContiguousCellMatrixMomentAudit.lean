/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import tests.square_ice.O3ContiguousCellChangedMatrixClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit for the contiguous
native matrix/covariance/old-average package. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let matrix := `SquareIce.Analysis.O3ContiguousCellMatrixMoment
  let covariance := `SquareIce.Analysis.O3ContiguousCellNativeCovariance
  let changed := `SquareIce.Analysis.O3ContiguousCellChangedMatrix
  let client := `tests.square_ice.O3ContiguousCellChangedMatrixClient
  let targets : Array Name := #[matrix, covariance, changed, client]
  let required : Array (Name × Name) := #[
    (matrix, `SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment.normalizedCellCoarse_contiguousGridAverage),
    (matrix, `SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment.integral_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_le),
    (matrix, `SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment.coherent_native_normalizedCellQuadratic_contiguous_centered_uniform_unit_bound),
    (matrix, `SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment.coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_far),
    (covariance, `SquareIce.ComponentBandBridge.O3ContiguousCellNativeCovariance.integral_cumulativeCellObservable_comp_contiguousGrid),
    (covariance, `SquareIce.ComponentBandBridge.O3ContiguousCellNativeCovariance.coherent_native_normalizedCellQuadratic_contiguous_fourth_uniform_unit_bound),
    (covariance, `SquareIce.ComponentBandBridge.O3ContiguousCellNativeCovariance.coherent_contiguous_signedCovariance_le_of_nativeColoring_whole),
    (covariance, `SquareIce.ComponentBandBridge.O3ContiguousCellNativeCovariance.coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_nativeColoring_whole),
    (changed, `SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix.cumulativeChangedCellTileData_oldTile_eq_contiguousCell),
    (changed, `SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix.cumulativeChangedCell_oldAverage_eq_contiguousAverage),
    (changed, `SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix.integrable_cumulativeChanged_contiguousAverage_sub_id_sq),
    (changed, `SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix.coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq),
    (client, `SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrixClient.triadic_oldAverage_eq_contiguousAverage)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut unavailableAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration {name} is not attributed to {target}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactAxiomFailures : Nat := 0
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
        logInfo m!"M4CELNEWL2-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"M4CELNEWL2-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomFailures := artifactAxiomFailures + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"M4CELNEWL2-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"M4CELNEWL2-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"M4CELNEWL2-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
  logInfo m!"M4CELNEWL2-AUDIT-OK|three production modules and one native triadic client"
