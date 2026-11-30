import SquareIce.TorusLimit.ProtectiveFiniteFibre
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

#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.finiteState_mem_both
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.innerCircuit_support
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.finite_homogeneous_circuit_ratio_lower_bound
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.finite_exterior_fibre_circuit_ratio_lower_bound
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.finite_exterior_fibre_circuit_mul_le
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.finite_planar_count_ratio_lower_bound
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.finite_partialNegativeCircuit_fibre_mul_le
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.finiteDelta_eq_inverse_two_mul_card
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre.finiteDeltaNN_pos

audit_module_axioms SquareIce.TorusLimit.ProtectiveFiniteFibre
