import SquareIce.Probability.RaySpinkaExactProposition41GlobalMass

set_option warningAsError true

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-! Complete declaration/axiom audit, selected by the return theorem's module
index so generated and canonical-private constants cannot be omitted. -/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let anchor := ``SquareIce.RaySpinka.ExactProposition41GlobalMass.exists_sourceDomain_returnDepth_exactZero_of_exactSource
  let some sourceIndex := env.const2ModIdx.get? anchor
    | throwError "Source theorem is absent from the replay module"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, origin) =>
    if origin == sourceIndex then some name else none).qsort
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
  logInfo m! "AUDIT_OK RaySpinkaExactProposition41GlobalMass"
