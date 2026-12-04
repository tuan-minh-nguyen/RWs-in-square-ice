import SquareIce.Analysis.O3ContiguousCellChangedL2Client
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Analysis.O3ContiguousCellChangedL2,
    `SquareIce.Analysis.O3ContiguousCellChangedL2Client]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O3ContiguousCellChangedL2,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2.cumulativeChangedCellPairMap),
    (`SquareIce.Analysis.O3ContiguousCellChangedL2,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2.integrable_cumulativeChangedCell_comp),
    (`SquareIce.Analysis.O3ContiguousCellChangedL2,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2.integral_cumulativeChangedCell_comp_eq_phase),
    (`SquareIce.Analysis.O3ContiguousCellChangedL2,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2.integral_cumulativeChangedCell_normalizedMatrix_sub_one_sq_le),
    (`SquareIce.Analysis.O3ContiguousCellChangedL2,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2.integral_cumulativeChangedCell_normalizedCoarse_sub_one_sq_le_of_oldAverage),
    (`SquareIce.Analysis.O3ContiguousCellChangedL2,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2.integral_cumulativeChangedCell_residualError_sq_le_of_tile_cap),
    (`SquareIce.Analysis.O3ContiguousCellChangedL2,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2.integral_sum_outerTile_changedCell_normalizedCoarse_sq_le_of_base),
    (`SquareIce.Analysis.O3ContiguousCellChangedL2Client,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Client.coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq_phaseIntegrated),
    (`SquareIce.Analysis.O3ContiguousCellChangedL2Client,
      `SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2Client.coherent_native_cumulativeChangedCell_normalizedCoarse_herror)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut metadataOnly : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
    if indexed.isEmpty then throwError "empty module inventory: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration absent: {name}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    for name in indexed do
      total := total + 1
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
        logInfo m!"CHANGED-L2-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
        | _ => pure ()
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        logInfo m!"CHANGED-L2-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
        metadataOnly := metadataOnly + 1
        logInfo m!"CHANGED-L2-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
    logInfo m!"CHANGED-L2-MODULE-OK|{target}|declarations={indexed.size}"
  logInfo m!"CHANGED-L2-AUDIT-OK|declarations={total}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={metadataOnly}"
