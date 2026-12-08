import SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed audit of the scoped small-exponent phase-tail
module. Every module-index entry receives a signature/axiom census, including
private and generated entries and metadata without `ConstantInfo`. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let ns := `SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Analysis.CumulativePhaseTailEstimates, #[
      ns ++ `exists_uniform_phaseTailEnergy_east_log,
      ns ++ `exists_uniform_nonperiodic_qhcomp_east_nat,
      ns ++ `inputs_exists_uniform_phaseTailEnergy_east_log,
      ns ++ `inputs_exists_uniform_nonperiodic_qhcomp_east_nat]),
    (`SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail, #[
      ns ++ `source_exists_uniform_phaseTailEnergy_east_log])]
  for (target, expected) in targets do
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
    let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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
          logInfo m!"SPT-SIGNATURE|{target}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in new module: {name}"
          | _ => pure ()
      | none =>
          artifacts := artifacts + 1
          logInfo m!"SPT-METADATA-NO-CONSTANT-INFO|{target}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom data for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      if (fullEnv.find? name).isNone then
        logInfo m!"SPT-METADATA-ACTUAL-AXIOMS|{target}|{name}|{axioms.toList}"
      else
        logInfo m!"SPT-AXIOMS|{target}|{name}|{axioms.toList}"
    logInfo m!"SPT-AUDIT-OK|module={target}|total={indexed.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|expected={expected.size}"
