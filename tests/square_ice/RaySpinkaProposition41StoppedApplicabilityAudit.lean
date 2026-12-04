import SquareIce.Probability.RaySpinkaProposition41StoppedApplicabilityClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-! Complete declaration/axiom audit, selected by module index so public,
generated and canonical-private constants cannot be omitted. Compiler metadata
which has no constant value available is reported separately. -/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let sourceModule := `SquareIce.Probability.RaySpinkaProposition41StoppedApplicability
  let clientModule := `SquareIce.Probability.RaySpinkaProposition41StoppedApplicabilityClient
  let some sourceIndex := env.getModuleIdx? sourceModule
    | throwError "Source module is not imported: {sourceModule}"
  let some clientIndex := env.getModuleIdx? clientModule
    | throwError "Client module is not imported: {clientModule}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, origin) =>
    if origin == sourceIndex || origin == clientIndex then some name else none).qsort
      (fun a b => a.toString < b.toString)
  let required : Array Name := #[
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.SourceProposition41OnStoppedLaw,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.OutsideCountLeAnnulusIntersection,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.annulusContainedCount_le_insideCount,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.sourceCounts_eq_of_isStoppedTrace_of_le,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.probability_uniformOfFintype_eq_natCard_div,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.proposition41OnStoppedLaw_of_source,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.probability_sourceDomain_insideCount_tail,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.probability_sourceDomain_outsideCount_tail,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.sourceProposition41_initialInteriorEquiv,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.proposition41_initialInterior_of_source,
    `SquareIce.RaySpinka.Proposition41StoppedApplicability.sourceDomain_proposition41Input]
  for name in required do
    unless declarations.contains name do
      throwError "Required declaration missing from dynamic inventory: {name}"
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut metadataOnly : Nat := 0
  let mut signatures : Nat := 0
  let mut privateEntries : Nat := 0
  for declaration in declarations do
    if declaration.toString.startsWith "_private." then
      privateEntries := privateEntries + 1
    logInfo m! "DECL {declaration}"
    match fullEnv.find? declaration with
    | some info =>
      signatures := signatures + 1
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
  logInfo m! "AVAILABLE_SIGNATURE_COUNT {signatures}"
  logInfo m! "PRIVATE_ENTRY_COUNT {privateEntries}"
  logInfo m! "METADATA_ONLY_COUNT {metadataOnly}"
  logInfo m! "AUDIT_OK RaySpinkaProposition41StoppedApplicability"
