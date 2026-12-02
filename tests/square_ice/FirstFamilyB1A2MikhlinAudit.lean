import SquareIce.Analysis.FirstFamilyB1A2Mikhlin
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit for
`SquareIce.Analysis.FirstFamilyB1A2Mikhlin`. Public, generated,
canonical-private and metadata-only entries are enumerated. Every available
entry receives a full signature and both kernel-printed and collected axiom
reports. An index entry without `ConstantInfo` is labelled, not filtered. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Analysis.FirstFamilyB1A2Mikhlin
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  let expected : Array Name := #[
    `SquareIce.MassiveMultiplier.MikhlinComparator.periodicB1A2Dxxx,
    `SquareIce.MassiveMultiplier.MikhlinComparator.periodicB1A2Dyyy,
    `SquareIce.MassiveMultiplier.MikhlinComparator.periodicB1A2Dxxy,
    `SquareIce.MassiveMultiplier.MikhlinComparator.periodicB1A2Dyyx,
    `SquareIce.MassiveMultiplier.MikhlinComparator.smoothPeriodicLow_periodicB1A2,
    `SquareIce.MassiveMultiplier.MikhlinComparator.periodicB1A2TorusConstants,
    `SquareIce.MassiveMultiplier.MikhlinComparator.periodicB1A2_orderedTorusMikhlin3]
  unless expected.all indexed.contains do
    throwError "a required literal-symbol Mikhlin declaration is missing from {target}"
  let privatePrefix := "_private." ++ target.toString ++ "."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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
        logInfo m!"B1A2-MIKHLIN-SIGNATURE|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"B1A2-MIKHLIN-METADATA-ONLY-NO-CONSTANT-INFO|{visibility}|{name}|signatureUnavailable=true"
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
    logInfo m!"B1A2-MIKHLIN-COLLECT-AXIOMS|{visibility}|{name}|{axiomReport}"
  logInfo m!"B1A2-MIKHLIN-AUDIT-OK|{target}"
  logInfo m!"B1A2-MIKHLIN-AUDIT-COUNTS|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInformationUnavailable={artifactAxiomFailures}"
