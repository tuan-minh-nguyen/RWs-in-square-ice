import SquareIce.Analysis.O3CelnewRegularizedMaximumClient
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
    `SquareIce.Analysis.O3CelnewRegularizedMaximum,
    `SquareIce.Analysis.O3CelnewRegularizedMaximumClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O3CelnewRegularizedMaximum,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.exists_originalRegularizedValue_factorial_bound),
    (`SquareIce.Analysis.O3CelnewRegularizedMaximum,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.exists_originalRegularizedValue_finiteSetMaxSq_pow_bound),
    (`SquareIce.Analysis.O3CelnewRegularizedMaximum,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.originalRegularizedHeight),
    (`SquareIce.Analysis.O3CelnewRegularizedMaximum,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.measurable_originalRegularizedHeight),
    (`SquareIce.Analysis.O3CelnewRegularizedMaximum,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.exists_originalRegularizedHeight_exp_log_sq_tail),
    (`SquareIce.Analysis.O3CelnewRegularizedMaximum,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.phaseRegularizedHeight),
    (`SquareIce.Analysis.O3CelnewRegularizedMaximum,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.exists_phaseRegularizedHeight_exp_log_sq_tail),
    (`SquareIce.Analysis.O3CelnewRegularizedMaximum,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client.actualNested_phaseRegularized_cutoffHeight_le),
    (`SquareIce.Analysis.O3CelnewRegularizedMaximumClient,
      `SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client.actualNested_hAfine_phaseRegularized_of_mem_good)]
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
        logInfo m!"REGMAX-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
        | _ => pure ()
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        logInfo m!"REGMAX-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
        metadataOnly := metadataOnly + 1
        logInfo m!"REGMAX-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
    logInfo m!"REGMAX-MODULE-OK|{target}|declarations={indexed.size}"
  logInfo m!"REGMAX-AUDIT-OK|declarations={total}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={metadataOnly}"
