import SquareIce.Components.O1UnpinnedContinuousNestingClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic audit of both new modules.  Every
module-index entry is inspected with its full type and recursive axioms,
including generated/private declarations and metadata without ConstantInfo. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let core := `SquareIce.Components.O1UnpinnedContinuousNesting
  let client := `SquareIce.Components.O1UnpinnedContinuousNestingClient
  let ns := `SquareIce.UnpinnedDKKLM
  let coreExpected : Array Name := #[
    ns ++ `circuitInAnnulus_floor_add_one_floor_of_polygon_boundary_subset,
    ns ++ `nonempty_jordanNestedSignedCircuits_of_continuousNestedCircuit,
    ns ++ `twoOrientation_compl_subset_continuousK,
    ns ++ `measure_twoOrientationNestedCircuit_compl_le_of_source,
    ns ++ `actualRadiusCircuitInterface_of_source,
    ns ++ `componentRadiusTop_tail_of_source]
  let clientExpected : Array Name := #[
    ns ++ `exists_geometric_dyadicProtection_tail_of_source,
    ns ++ `summable_integral_dyadicIncrement_sq_of_source,
    ns ++ `summable_norm_dyadicIncrementLp4_of_source]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for target in #[core, client] do
    let some index := env.getModuleIdx? target
      | throwError "new module is not imported: {target}"
    let expected := if target == core then coreExpected else clientExpected
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "no compiler-attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let sourcePrivatePrefix := "_private.src." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut signatures : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix ||
            name.toString.startsWith sourcePrivatePrefix do
          throwError "unexpected private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      match fullEnv.find? name with
      | some info =>
          signatures := signatures + 1
          logInfo m!"G-SIGNATURE|{target}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in new module: {name}"
          | _ => pure ()
      | none =>
          artifacts := artifacts + 1
          logInfo m!"G-METADATA-NO-CONSTANT-INFO|{target}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom data for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"G-AXIOMS|{target}|{name}|{axioms.toList}"
    logInfo m!"G-DYNAMIC-AUDIT-OK|module={target}|total={indexed.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|expected={expected.size}"
