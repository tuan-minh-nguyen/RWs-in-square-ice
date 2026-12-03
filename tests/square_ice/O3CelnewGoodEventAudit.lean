import SquareIce.Analysis.O3CelnewGoodEventClient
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
    `SquareIce.Analysis.O3CelnewGoodEvent,
    `SquareIce.Analysis.O3CelnewGoodEventClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O3CelnewGoodEvent,
      `SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.celnewGoodEvent),
    (`SquareIce.Analysis.O3CelnewGoodEvent,
      `SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.normalizedCellMatrix4_le_four_of_mem_good),
    (`SquareIce.Analysis.O3CelnewGoodEvent,
      `SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.measureReal_good_compl_le_union_budget),
    (`SquareIce.Analysis.O3CelnewGoodEvent,
      `SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.measureReal_good_compl_le_const_inv_pow_twelve),
    (`SquareIce.Analysis.O3CelnewGoodEventClient,
      `SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client.actualNestedChangedCellFamily),
    (`SquareIce.Analysis.O3CelnewGoodEventClient,
      `SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client.actualNestedCelnewGoodEvent),
    (`SquareIce.Analysis.O3CelnewGoodEventClient,
      `SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client.actualNested_hAfine_of_mem_good),
    (`SquareIce.Analysis.O3CelnewGoodEventClient,
      `SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client.actualNested_good_compl_le_const_inv_pow_twelve)]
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
        logInfo m!"CELNEW-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
        | _ => pure ()
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        logInfo m!"CELNEW-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
        metadataOnly := metadataOnly + 1
        logInfo m!"CELNEW-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
    logInfo m!"CELNEW-MODULE-OK|{target}|declarations={indexed.size}"
  logInfo m!"CELNEW-AUDIT-OK|declarations={total}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={metadataOnly}"
