/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.O3FairCelstartManuscriptScaleClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom audit for every public,
generated and private declaration in the new C1 source and client modules. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.celstart_sourceTerm_le_log
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.celstart_sourceTerm_le_log
#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.celstart_roughTerm_le_inv_sq
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.celstart_roughTerm_le_inv_sq
#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.div_le_mul_rpow_neg_of_div_ratio_lower
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.div_le_mul_rpow_neg_of_div_ratio_lower
#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.exists_fairCelstart_dualCellEnergy_logWidth_manuscriptScale
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.exists_fairCelstart_dualCellEnergy_logWidth_manuscriptScale
#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.exists_fairCelstart_dualCellEnergy_logarithmicBand_manuscriptScale
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.exists_fairCelstart_dualCellEnergy_logarithmicBand_manuscriptScale

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Components.O3FairCelstartManuscriptScale
  let client := `SquareIce.Components.O3FairCelstartManuscriptScaleClient
  let required : Array Name := #[
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.celstart_sourceTerm_le_log,
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.celstart_roughTerm_le_inv_sq,
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.div_le_mul_rpow_neg_of_div_ratio_lower,
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.exists_fairCelstart_dualCellEnergy_logWidth_manuscriptScale,
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.exists_fairCelstart_dualCellEnergy_logarithmicBand_manuscriptScale]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for target in #[source, client] do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if target == source then
      if indexed.isEmpty then
        throwError "candidate module has no attributed entries: {target}"
      for name in required do
        unless indexed.contains name do
          throwError "required declaration {name} is not attributed to {target}"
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
        logInfo m!"FAIRC1-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"FAIRC1-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"FAIRC1-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    if target == source then
      let namedPresent := required.countP fun name => indexed.contains name
      unless namedPresent == required.size do
        throwError "source named-public inventory mismatch: {namedPresent} != {required.size}"
      unless publicGenerated ≥ required.size do
        throwError "source public/generated inventory is incomplete: {publicGenerated} < {required.size}"
    logInfo m!"FAIRC1-AUDIT-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"FAIRC1-AUDIT-OK|five named declarations and every compiler-generated declaration; full client included"
