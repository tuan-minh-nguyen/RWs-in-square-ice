/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaProperLimitIdentificationClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for native exterior
coupling from a raw proper-colouring coupling.  Public, generated, private and
metadata-only entries are retained; unavailable axiom attribution is rejected. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaProperLimitIdentification
  let client := `SquareIce.Probability.RaySpinkaProperLimitIdentificationClient
  let required : Array Name := #[
    `SquareIce.RaySpinka.ProperLimitIdentification.exists_properColoringLimit_of_tendsto_map_val,
    `SquareIce.RaySpinka.ProperLimitIdentification.exists_properColoringLimit_of_tendsto_paddedLaw,
    `SquareIce.RaySpinka.ProperLimitIdentification.tendsto_of_tendsto_paddedLaw_of_marginal_compat,
    `SquareIce.RaySpinka.ProperLimitIdentification.coloringPermutation,
    `SquareIce.RaySpinka.ProperLimitIdentification.boxColoringPermutation,
    `SquareIce.RaySpinka.ProperLimitIdentification.coloringPermutationLaw,
    `SquareIce.RaySpinka.ProperLimitIdentification.probabilityEntropy_marginal_equiv,
    `SquareIce.RaySpinka.ProperLimitIdentification.isMaxEntropyColoringLaw_coloringPermutationLaw,
    `SquareIce.RaySpinka.ProperLimitIdentification.measurePreserving_coloringPermutation_of_maxEntropy,
    `SquareIce.RaySpinka.ProperLimitIdentification.balancedLaw_eq_rectangularLaw,
    `SquareIce.RaySpinka.ProperLimitIdentification.coloringLaw_eq_shifted_balancedLaw_of_maxEntropy,
    `SquareIce.RaySpinka.ProperLimitIdentification.disintegratedColoringLaw_eq_balancedModel_prod_uniform,
    `SquareIce.RaySpinka.ProperLimitIdentification.map_environmentOfColoring_eq_balancedModel,
    `SquareIce.RaySpinka.ProperLimitIdentification.nativeExteriorCouplingOfRaySpinkaProperLaw]
  let emptyRequired : Array Name := #[]
  let targets : Array (Name × Array Name) := #[(source, required), (client, emptyRequired)]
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
    if target == source && indexed.isEmpty then
      throwError "source module has no attributed entries: {target}"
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
        logInfo m!"PROPERLIMIT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"PROPERLIMIT-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"PROPERLIMIT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"PROPERLIMIT-AUDIT-OK|{target}"
    logInfo m!"PROPERLIMIT-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"PROPERLIMIT-AUDIT-OK|source+client"
  logInfo m!"PROPERLIMIT-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
