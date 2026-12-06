import SquareIce.Probability.SourceStrictTerminalBridgeClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and recursive axiom audit for the
strict terminal bridge and its concrete client. Private, generated, and
metadata-only entries are not filtered out. -/

set_option warningAsError true
set_option autoImplicit false
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets := #[
    `SquareIce.Probability.SourceStrictTerminalBridge,
    `SquareIce.Probability.SourceStrictTerminalBridgeClient]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "target module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "target module has no attributed declarations: {target}"
    let mut privateCount : Nat := 0
    let mut metadataCount : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      logInfo m!"DECL|{target}|{visibility}|{name}"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"FULL_SIGNATURE_AT|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          logInfo m!"COLLECT_AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
          metadataCount := metadataCount + 1
          logInfo m!"METADATA_NO_CONSTANT_INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
          let axiomReport ← try
            let axioms ← Lean.collectAxioms name
            unless axioms.all allowed.contains do
              throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
            pure m!"{axioms.toList}"
          catch err =>
            pure m!"COLLECT_AXIOMS_UNAVAILABLE: {err.toMessageData}"
          logInfo m!"COLLECT_AXIOMS_METADATA|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"DECLARATION_COUNT|{target}|{declarations.size}"
    logInfo m!"PRIVATE_COUNT|{target}|{privateCount}"
    logInfo m!"METADATA_ONLY_COUNT|{target}|{metadataCount}"
    logInfo m!"AUDIT_OK|{target}|total={declarations.size}|private={privateCount}|metadataOnly={metadataCount}"
