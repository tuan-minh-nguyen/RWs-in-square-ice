import SquareIce.TorusLimit.NativeRectangularCommonLawSourceTailClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for the native
rectangular common-law package. Public, generated, canonical-private and
metadata-only entries are retained without filtering. Any unavailable axiom
attribution is fatal. -/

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
    `SquareIce.TorusLimit.NativeRectangularCommonLawSourceTail,
    `SquareIce.TorusLimit.NativeRectangularCommonLawSourceTailClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.TorusLimit.NativeRectangularCommonLawSourceTail,
      `SquareIce.TorusLimit.NativeRectangularCommonLawSourceTail.coherentPlane_nativeCommonLaw_of_two_mul_circuit_tail),
    (`SquareIce.TorusLimit.NativeRectangularCommonLawSourceTail,
      `SquareIce.TorusLimit.NativeRectangularCommonLawSourceTail.coherentPlane_nativeCommonLaw_of_actualJordanCutArmTails),
    (`SquareIce.TorusLimit.NativeRectangularCommonLawSourceTailClient,
      `SquareIce.TorusLimit.NativeRectangularCommonLawSourceTail.Client.coherentPlane_nativeCommonLaw_sourceTail_antipodal_client)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut unavailableAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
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
        logInfo m!"NATIVE-RECTANGULAR-COMMON-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"NATIVE-RECTANGULAR-COMMON-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ← try
        Lean.collectAxioms name
      catch err =>
        unavailableAll := unavailableAll + 1
        throwError "UNAVAILABLE-AXIOM-ATTRIBUTION for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"NATIVE-RECTANGULAR-COMMON-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"NATIVE-RECTANGULAR-COMMON-AUDIT-OK|{target}"
    logInfo m!"NATIVE-RECTANGULAR-COMMON-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={unavailableAll}"
  logInfo m!"NATIVE-RECTANGULAR-COMMON-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
