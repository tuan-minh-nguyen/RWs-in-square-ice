import SquareIce.TorusLimit.SignedLowHeightObstruction
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

/-- Audit every public, private, and generated declaration assigned to the
named module, rather than maintaining a name list which can become stale. -/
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
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"{declaration} does not depend on any axioms"
    else
      logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction.twoLevelPlanarCompletion
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction.lowReflection_mem_lowHeightFamily
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction.mixedLow_mem_lowHeightFamily
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction.mixedLow_not_positive_innerCircuit
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction.mixedLow_not_negative_innerCircuit
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction.lowHeightFamily_not_subset_fixedSignedCircuitEitherEvent_of_two_vertices
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction.lowHeightFamily_not_subset_fixedSignedCircuitEitherEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction.inv_two_pow_32_le_innerCircuit_lowHeight_ratio

audit_module_axioms SquareIce.TorusLimit.SignedLowHeightObstruction
