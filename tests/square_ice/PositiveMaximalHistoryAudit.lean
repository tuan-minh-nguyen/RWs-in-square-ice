import SquareIce.Probability.PositiveMaximalHistoryClient
import SquareIce.Probability.PositiveCommonInteriorClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.RaySpinka.PositiveMaximalHistory.exists_positive_firstSearchChargedHistory_commonCap
#check @SquareIce.RaySpinka.PositiveMaximalHistory.exists_positive_actualSource_firstSearchChargedHistory_commonCap
#check @SquareIce.RaySpinka.PositiveMaximalHistory.alternatingFiber_commonInteriorSplice_sourceMarginals

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.PositiveMaximalHistory, `SquareIce.Probability.PositiveMaximalHistoryClient, `SquareIce.Probability.PositiveCommonInteriorClient]
  let expectedMain : Array Name := #[
    `SquareIce.RaySpinka.PositiveMaximalHistory.exists_positive_firstSearchChargedHistory_commonCap,
    `SquareIce.RaySpinka.PositiveMaximalHistory.positiveMaximalHistoryPropDecidable]
  let expectedClient : Array Name := #[
    `SquareIce.RaySpinka.PositiveMaximalHistory.exists_positive_actualSource_firstSearchChargedHistory_commonCap,
    `SquareIce.RaySpinka.PositiveMaximalHistory.positiveMaximalHistoryClientPropDecidable]
  let expectedInterior : Array Name := #[
    `SquareIce.RaySpinka.PositiveMaximalHistory.alternatingFiber_commonInteriorSplice_sourceMarginals,
    `SquareIce.RaySpinka.PositiveMaximalHistory.positiveCommonInteriorClientPropDecidable]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut grandTotal : Nat := 0
  let mut grandPrivate : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed declarations: {target}"
    let expected := if target == targets[0]! then expectedMain else
      if target == targets[1]! then expectedClient else expectedInterior
    let actualPublic := indexed.filter fun name => !name.toString.startsWith "_private."
    unless actualPublic == expected do
      throwError "unexpected public inventory in {target}: {actualPublic}"
    unless expected.all indexed.contains do
      throwError "missing required declaration in {target}: {expected}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut privateCount : Nat := 0
    let mut metadataCount : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"POSITIVE-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          logInfo m!"POSITIVE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
          metadataCount := metadataCount + 1
          logInfo m!"POSITIVE-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
          let axiomReport ← try
            let axioms ← Lean.collectAxioms name
            unless axioms.all allowed.contains do
              throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
            pure m!"{axioms.toList}"
          catch err =>
            pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
          logInfo m!"POSITIVE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    logInfo m!"POSITIVE-MODULE-OK|{target}|total={indexed.size}|private={privateCount}|public={indexed.size-privateCount}|metadataOnly={metadataCount}"
  logInfo m!"POSITIVE-AUDIT-OK|total={grandTotal}|private={grandPrivate}"
