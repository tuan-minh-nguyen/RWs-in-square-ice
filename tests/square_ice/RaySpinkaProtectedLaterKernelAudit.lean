import SquareIce.Probability.RaySpinkaProtectedLaterKernel
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-!
Complete dynamic module-index signature and recursive axiom audit of the
retained-history later-block kernel.  Public, generated, canonical-private and
metadata-only entries are retained; unavailable axiom attribution is rejected.
-/

open Lean Elab Command

#check @SquareIce.RaySpinka.ProtectedIteration.LaterKernel.ae_condExpKernel_retainedIndependentLaw
#check @SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterStop_section_of_old
#check @SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterNonSuccessEvent_shift
#check @SquareIce.RaySpinka.ProtectedIteration.LaterKernel.exists_later_hstop_of_exactSource
#check @SquareIce.RaySpinka.ProtectedIteration.LaterKernel.exists_later_twoAttempt_shape_of_exactSource

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Probability.RaySpinkaProtectedLaterKernel
  let required : Array Name := #[
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.retainedIndependentLaw,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.retainedIndependentLaw_toMeasure,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.ae_condExpKernel_retainedIndependentLaw,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterPrime,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterSuccess,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterNonSuccessEvent,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterStop_section_of_old,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterSecond_success_spec,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterDomainBridge,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.later_nestedDomains_of_bridge,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.laterNonSuccessEvent_shift,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.retainedFiltration,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.exists_later_hstop_of_exactSource,
    `SquareIce.RaySpinka.ProtectedIteration.LaterKernel.exists_later_twoAttempt_shape_of_exactSource]
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  unless required.all indexed.contains do
    let missing := required.filter (fun name => !indexed.contains name)
    throwError "required declarations missing from {target}: {missing.toList}"
  let privatePrefix := "_private." ++ target.toString ++ "."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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
      logInfo m!"LATER-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    | none =>
      artifacts := artifacts + 1
      logInfo m!"LATER-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
    logInfo m!"LATER-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"LATER-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"LATER-AUDIT-OK|{target}|total={indexed.size}|private={privateCount}|metadataOnly={artifacts}"
