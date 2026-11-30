import SquareIce.TorusLimit.DiagonalUpperEnvelope
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"{declaration} does not depend on any axioms"
    else
      logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.toList_crossesFromOnPath
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.toList_selfAvoidingPathCrossingAtStartIndex
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.upper
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.exists_greatest_monotoneSignedTrace
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.globalUpper
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.le_globalUpper
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.globalUpper_eq
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.globalUpper_selfAvoiding
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.sharedVertexSplice
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.isChain_sharedVertexSplice
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.nodup_sharedVertexSplice
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.signed_nodup_sharedVertexSplice
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.backtrackingPath_signed
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.backtrackingPath_selfAvoiding
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.backtrackingPath_selfAvoiding_normalized
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.normalizedHeight_backtrackingState
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.no_positive_monotone_trace_backtrackingHeight
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.no_positive_monotone_trace_normalized

audit_module_axioms SquareIce.TorusLimit.DiagonalUpperEnvelope
