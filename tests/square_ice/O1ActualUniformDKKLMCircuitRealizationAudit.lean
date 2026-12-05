import SquareIce.Analysis.O1ActualUniformDKKLMCircuitRealization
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
  let target := `SquareIce.Analysis.O1ActualUniformDKKLMCircuitRealization
  let B := `SquareIce.Analysis.O1ActualUniformDKKLMCircuitRealization
  let required : Array Name := #[
    B ++ `actualRealAnnularSignedCircuitEvent,
    B ++ `measurableSet_actualRealAnnularSignedCircuitEvent,
    B ++ `realExteriorSelectedSpinField,
    B ++ `realExteriorSelectedSpinSigma,
    B ++ `NormalizedRealAnnulusCircuitSource,
    B ++ `NormalizedRealAnnulusCircuitSource.circuit_intersection_mass_le,
    B ++ `cast_latticeRadius,
    B ++ `toReal_mem_realSquareAnnulus_iff,
    B ++ `toReal_mem_realSquareClosedBall_nat_iff,
    B ++ `realExteriorSelectedSpinField_nat,
    B ++ `realExteriorSelectedSpinSigma_nat,
    B ++ `actualRealAnnularSignedCircuitEvent_nat_subset,
    B ++ `toActualUniformDKKLMCircuitInput,
    B ++ `balancedPlane_exists_dyadicScale_measure_positive_sourceCount_and_orderedCrossings]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "circuit realization module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "circuit realization module has no attributed entries: {target}"
  unless required.all indexed.contains do
    let missing := required.filter (fun name => !indexed.contains name)
    throwError "required circuit realization declarations missing: {missing.toList}"
  let privatePrefix := "_private." ++ target.toString ++ "."
  let sourcePrivatePrefix := "_private.src." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  for name in indexed do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix ||
          name.toString.startsWith sourcePrivatePrefix do
        throwError "unexpected private circuit realization declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"O1-CIRCUIT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in circuit realization module: {name}"
        | _ => pure ()
    | none =>
        artifacts := artifacts + 1
        logInfo m!"O1-CIRCUIT-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable circuit realization axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden circuit realization axioms for {name}: {axioms.toList}"
    logInfo m!"O1-CIRCUIT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"O1-CIRCUIT-REALIZATION-AUDIT-OK|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
