import SquareIce.Probability.RaySpinkaEquation48GlobalMassClient

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-! Complete declaration/axiom audit, selected by module index so generated and
canonical-private constants cannot be omitted. -/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let sourceModule := `SquareIce.Probability.RaySpinkaEquation48GlobalMass
  let clientModule := `SquareIce.Probability.RaySpinkaEquation48GlobalMassClient
  let some sourceIndex := env.getModuleIdx? sourceModule
    | throwError "Source module is not imported: {sourceModule}"
  let some clientIndex := env.getModuleIdx? clientModule
    | throwError "Client module is not imported: {clientModule}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, origin) =>
    if origin == sourceIndex || origin == clientIndex then some name else none).qsort
      (fun a b => a.toString < b.toString)
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut metadataOnly : Nat := 0
  for declaration in declarations do
    logInfo m! "DECL {declaration}"
    match fullEnv.find? declaration with
    | some info =>
      logInfo m! "FULL_SIGNATURE_AT {declaration} : {info.type}"
      let stx := mkIdent declaration
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
      logInfo m! "COLLECT_AXIOMS {axioms.toList}"
    | none =>
      metadataOnly := metadataOnly + 1
      logInfo m! "METADATA_NO_CONSTANT_INFO {declaration}"
  logInfo m! "DECLARATION_COUNT {declarations.size}"
  logInfo m! "METADATA_ONLY_COUNT {metadataOnly}"
  logInfo m! "AUDIT_OK RaySpinkaEquation48GlobalMass"
