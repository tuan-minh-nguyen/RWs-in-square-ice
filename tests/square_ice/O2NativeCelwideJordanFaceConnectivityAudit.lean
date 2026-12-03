import SquareIce.Analysis.O2NativeCelwideJordanFaceConnectivity
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Analysis.O2NativeCelwideJordanFaceConnectivity
  let B := `SquareIce.Analysis.O2NativeCelwideTwoCircuit
  let expected : Array Name := #[
    B ++ `JordanInside,
    B ++ `JordanOutside,
    B ++ `JordanInsideStep,
    B ++ `JordanOutsideStep,
    B ++ `componentFacePathCarrier,
    B ++ `componentFacePathCarrier_refl,
    B ++ `componentFacePathCarrier_tail,
    B ++ `exists_componentFacePath_carrier_of_reflTransGen,
    B ++ `jordanOutside_of_mem_circuit,
    B ++ `insidePath_two_of_circuitDiagonal,
    B ++ `outsidePath_two_of_circuitDiagonal,
    B ++ `insidePath_of_mem_circuit,
    B ++ `outsidePath_of_mem_circuit,
    B ++ `insidePath_of_jordanInside,
    B ++ `outsidePath_of_jordanOutside,
    B ++ `exists_outsidePath_beyond_centeredFaceBox,
    B ++ `exists_componentFacePath_jordanInside,
    B ++ `exists_componentFacePath_jordanOutside,
    B ++ `exists_componentFacePath_jordanOutside_beyond_centeredFaceBox]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  unless expected.all indexed.contains do
    let missing := expected.filter (fun name => !indexed.contains name)
    throwError "required declarations missing: {missing.toList}"
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  for name in indexed do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
    else
      publicGenerated := publicGenerated + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"JORDAN-PATH-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"JORDAN-PATH-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms.toList}"
    logInfo m!"JORDAN-PATH-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"JORDAN-PATH-DYNAMIC-AUDIT-OK|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
