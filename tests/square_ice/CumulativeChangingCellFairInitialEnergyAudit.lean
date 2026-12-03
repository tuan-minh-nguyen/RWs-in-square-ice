/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellFairInitialEnergyClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom audit.  Public,
generated, private and index-only metadata entries are all retained. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform
#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_integral_fair_cumulativeNativeCoarseResponse_sub_le
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_integral_fair_cumulativeNativeCoarseResponse_sub_le
#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Components.CumulativeChangingCellFairInitialEnergy
  let required : Array Name := #[
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform,
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_integral_fair_cumulativeNativeCoarseResponse_sub_le,
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  for name in required do
    unless indexed.contains name do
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
      logInfo m!"FAIRSTART-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    | none =>
      artifacts := artifacts + 1
      logInfo m!"FAIRSTART-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
    logInfo m!"FAIRSTART-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
  logInfo m!"FAIRSTART-AUDIT-COUNTS|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"FAIRSTART-AUDIT-OK|three required public declarations"
