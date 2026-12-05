import SquareIce.Probability.PositiveRetainedTwoSearchClient
import Lean.Util.CollectAxioms
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.retainedTwoSearchChargedHistory
#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.retainedTwoSearchChargedHistory_marginals
#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveFlatState_twoSearch_commonCap
#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveFlatState_retainedTwoSearch_atom
#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveFlatState_atom_preserves_observations
#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveFlatState_exactPosteriorLaws
#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveObservations_commonLargestActual
#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveBranchCommonInterior_sourceMarginals
#check @SquareIce.RaySpinka.PositiveRetainedTwoSearch.exists_positive_actualSource_entireRetainedTwoSearchBranch

/-- Complete compiler-attributed signature and recursive axiom inventory for
one requested module, including public, generated/private and metadata entries. -/
elab "audit_retained_two_search_module " mod:ident : command => do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := mod.getId
  let some index := env.getModuleIdx? target
    | throwError "module is not imported: {target}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "module has no attributed declarations: {target}"
  let mainRequired : Array Name := #[
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.retainedTwoSearchChargedHistory,
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.retainedTwoSearchChargedHistory_marginals,
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveFlatState_twoSearch_commonCap,
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveFlatState_retainedTwoSearch_atom,
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveFlatState_atom_preserves_observations,
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveFlatState_exactPosteriorLaws,
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveObservations_commonLargestActual,
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.positiveBranchCommonInterior_sourceMarginals]
  let clientRequired : Array Name := #[
    `SquareIce.RaySpinka.PositiveRetainedTwoSearch.exists_positive_actualSource_entireRetainedTwoSearchBranch]
  let required := if target == `SquareIce.Probability.PositiveRetainedTwoSearchClient
    then clientRequired else mainRequired
  unless required.all declarations.contains do
    throwError "missing required declaration in {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut privateCount : Nat := 0
  let mut metadataCount : Nat := 0
  for name in declarations do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then privateCount := privateCount + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "FORBIDDEN AXIOMS|{name}|{axioms.toList}"
        logInfo m!"AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    | none =>
        metadataCount := metadataCount + 1
        logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
        let axiomReport ← try
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "FORBIDDEN AXIOMS|{name}|{axioms.toList}"
          pure m!"{axioms.toList}"
        catch err =>
          pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
        logInfo m!"AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
  logInfo m!"AUDITED_MODULE|{target}|DECLARATIONS={declarations.size}|PRIVATE={privateCount}|PUBLIC_OR_GENERATED={declarations.size-privateCount}|METADATA_ONLY={metadataCount}"

audit_retained_two_search_module SquareIce.Probability.PositiveRetainedTwoSearch
audit_retained_two_search_module SquareIce.Probability.PositiveRetainedTwoSearchClient
