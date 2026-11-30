import SquareIce.TorusLimit.DiagonalFirstContactSpliceClient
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

#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.braidHeight_zero
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.braidHeight_oneLipschitz
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.normalizedHeight_braidState
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.upperBraid_crosses
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.lowerBraid_crosses
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.braided_tail_contact
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.braided_firstTailContact_data
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.exists_braided_firstTailContact_crossing
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.braidedSplice_signed_nodup
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.braidedSplice_getLast
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.braided_firstContact_prefix_disjoint
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.exists_braided_complementaryContact_crossing
#check @SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.FirstContactTest.exists_braided_firstTailContact_crossing_normalized

audit_module_axioms SquareIce.TorusLimit.DiagonalFirstContactSpliceClient
