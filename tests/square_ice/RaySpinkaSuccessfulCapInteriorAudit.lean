import SquareIce.Probability.RaySpinkaSuccessfulCapInteriorClient
import Lean.Util.CollectAxioms
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior
#check @SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior_marginals
#check @SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior_map_exterior
#check @SquareIce.RaySpinka.SuccessfulCapInterior.mem_support_retainedTwoSearchCommonInterior_agree_of_success
#check @SquareIce.RaySpinka.SuccessfulCapInteriorClient.successful_cap_step3_package

/-- Complete compiler-attributed signature and recursive axiom inventory for
one requested module, including generated/private and metadata-only entries. -/
elab "audit_successful_cap_module " mod:ident : command => do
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
    `SquareIce.RaySpinka.SuccessfulCapInterior.sharedInteriorKernel,
    `SquareIce.RaySpinka.SuccessfulCapInterior.sharedInteriorKernel_fst,
    `SquareIce.RaySpinka.SuccessfulCapInterior.sharedInteriorKernel_snd,
    `SquareIce.RaySpinka.SuccessfulCapInterior.mem_support_sharedInteriorKernel_agree,
    `SquareIce.RaySpinka.SuccessfulCapInterior.signedExteriorPair,
    `SquareIce.RaySpinka.SuccessfulCapInterior.sharedInteriorKernel_exterior,
    `SquareIce.RaySpinka.SuccessfulCapInterior.low_selected_of_successfulCap,
    `SquareIce.RaySpinka.SuccessfulCapInterior.high_selected_of_successfulCap,
    `SquareIce.RaySpinka.SuccessfulCapInterior.level_zero_of_selected,
    `SquareIce.RaySpinka.SuccessfulCapInterior.OuterBoundaryObserved,
    `SquareIce.RaySpinka.SuccessfulCapInterior.successfulCapHeightKernel,
    `SquareIce.RaySpinka.SuccessfulCapInterior.successfulCapAmbientKernel,
    `SquareIce.RaySpinka.SuccessfulCapInterior.successfulCapAmbientKernel_fst,
    `SquareIce.RaySpinka.SuccessfulCapInterior.successfulCapAmbientKernel_snd,
    `SquareIce.RaySpinka.SuccessfulCapInterior.ambientSignedExteriorPair,
    `SquareIce.RaySpinka.SuccessfulCapInterior.successfulCapAmbientKernel_exterior,
    `SquareIce.RaySpinka.SuccessfulCapInterior.mem_support_successfulCapAmbientKernel_agree,
    `SquareIce.RaySpinka.SuccessfulCapInterior.explore_observed_mem_or_mem_cap,
    `SquareIce.RaySpinka.SuccessfulCapInterior.secondOutsideInSearch_retained_of_stopped,
    `SquareIce.RaySpinka.SuccessfulCapInterior.highLaw_first_of_second_support,
    `SquareIce.RaySpinka.SuccessfulCapInterior.outerBoundary_of_twoSearch_support,
    `SquareIce.RaySpinka.SuccessfulCapInterior.possible_first_of_final_cap,
    `SquareIce.RaySpinka.SuccessfulCapInterior.firstSearch_observed_retained,
    `SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearch_observed_retained,
    `SquareIce.RaySpinka.SuccessfulCapInterior.successfulCapHistory,
    `SquareIce.RaySpinka.SuccessfulCapInterior.successfulCapHistory_iff_sample,
    `SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior,
    `SquareIce.RaySpinka.SuccessfulCapInterior.mem_support_retainedTwoSearchCommonInterior_agree,
    `SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior_map_history,
    `SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior_map_low,
    `SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior_map_high,
    `SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior_marginals,
    `SquareIce.RaySpinka.SuccessfulCapInterior.historyExteriorPair,
    `SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior_map_exterior,
    `SquareIce.RaySpinka.SuccessfulCapInterior.mem_support_retainedTwoSearchCommonInterior_agree_of_success,
    `SquareIce.RaySpinka.SuccessfulCapInterior.retainedTwoSearchCommonInterior_success_disagreement_eq_zero]
  let clientRequired : Array Name := #[
    `SquareIce.RaySpinka.SuccessfulCapInteriorClient.successful_cap_step3_package]
  let required := if target == `SquareIce.Probability.RaySpinkaSuccessfulCapInteriorClient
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

audit_successful_cap_module SquareIce.Probability.RaySpinkaSuccessfulCapInterior
audit_successful_cap_module SquareIce.Probability.RaySpinkaSuccessfulCapInteriorClient
