import SquareIce.Components.O1UnpinnedConditionalFirstDefect
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic audit of all three new modules.  Every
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
  let core := `SquareIce.Components.O1FirstDefect
  let client := `SquareIce.Components.O1UnpinnedFirstDefectClient
  let conditional := `SquareIce.Components.O1UnpinnedConditionalFirstDefect
  let coreNS := `SquareIce.O1FirstDefect
  let sourceNS := `SquareIce.UnpinnedDKKLM
  let coreExpected : Array Name := #[
    coreNS ++ `circuitFailure,
    coreNS ++ `circuitFailure_eq_zero_iff,
    coreNS ++ `one_le_circuitFailure_set,
    coreNS ++ `circuitFailure_le_one,
    coreNS ++ `measurable_circuitFailure,
    coreNS ++ `Inputs,
    coreNS ++ `Inputs.toAuxiliaryTails,
    coreNS ++ `twoOrientation_widen_inner,
    coreNS ++ `Inputs.radiusInterface,
    coreNS ++ `Inputs.radiusTail,
    coreNS ++ `Inputs.rootedProtection,
    coreNS ++ `Inputs.countMoments,
    coreNS ++ `Inputs.summable_increment_sq,
    coreNS ++ `Inputs.summable_increment_L4]
  let clientExpected : Array Name := #[
    sourceNS ++ `SourceInput.toFirstDefectInputs,
    sourceNS ++ `SourceInput.toFirstDefectInputs_beta,
    sourceNS ++ `SourceInput.toFirstDefectInputs_q,
    sourceNS ++ `measure_circuitFailure_one_le_of_source,
    sourceNS ++ `measure_circuitFailure_two_eq_zero,
    sourceNS ++ `SourceInput.firstDefectRadiusInterface,
    sourceNS ++ `rootedProtection_of_source]
  let conditionalExpected : Array Name := #[
    sourceNS ++ `phaseLaw_singleton,
    sourceNS ++ `measure_prod_phase_compl_div_le_of_fiber,
    sourceNS ++ `measure_translated_twoOrientation_compl_le_of_source,
    sourceNS ++ `phaseTranslatedTwoOrientationCircuitEvent,
    sourceNS ++ `measurableSet_phaseTranslatedTwoOrientationCircuitEvent,
    sourceNS ++ `preimage_phaseTranslatedTwoOrientationCircuitEvent_compl,
    sourceNS ++ `measure_phaseConditional_twoOrientation_compl_le_of_source]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in #[(core, coreExpected), (client, clientExpected),
      (conditional, conditionalExpected)] do
    let some index := env.getModuleIdx? target
      | throwError "new module is not imported: {target}"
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
