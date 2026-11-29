import SquareIce.TorusLimit.DKKLMIsingPositivity
import Lean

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
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}; only permitted axioms occur"

#check @SquareIce.TorusLimit.DKKLMAuxiliary.constantSpinCount_pos
#check @SquareIce.TorusLimit.DKKLMAuxiliary.isingEdgeFactor_pos
#check @SquareIce.TorusLimit.DKKLMAuxiliary.dualIsingWeight_pos
#check @SquareIce.TorusLimit.DKKLMAuxiliary.dualIsingWeight_pos_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.sum_prod_dualIsingWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.sum_prod_dualIsingWeight_mul
#check @SquareIce.TorusLimit.DKKLMAuxiliary.dualIsingWeight_div_mul_div
#check @SquareIce.TorusLimit.DKKLMAuxiliary.isingPartition_mul_pos
#check @SquareIce.TorusLimit.DKKLMAuxiliary.sum_dualIsingWeight_div_isingPartition
#check @SquareIce.TorusLimit.DKKLMAuxiliary.torusSignedIsingPartition_pos
#check @SquareIce.TorusLimit.DKKLMAuxiliary.torusFactorizedEvenSpinWeight_nonneg
#check @SquareIce.TorusLimit.DKKLMAuxiliary.torusFactorizedEvenSpinWeight_pos_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.sum_torusFactorizedEvenSpinWeight_pos
#check @SquareIce.TorusLimit.DKKLMAuxiliary.sum_torusFactorizedEvenSpinWeight_div
#check @SquareIce.TorusLimit.DKKLMAuxiliary.torusFactorizedEvenSpinWeight_div_sum_mul_sum

#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.constantSpinCount_pos
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.isingEdgeFactor_pos
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.dualIsingWeight_pos
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.dualIsingWeight_pos_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.sum_prod_dualIsingWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.sum_prod_dualIsingWeight_mul
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.dualIsingWeight_div_mul_div
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.isingPartition_mul_pos
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.sum_dualIsingWeight_div_isingPartition
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.torusSignedIsingPartition_pos
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.torusFactorizedEvenSpinWeight_nonneg
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.torusFactorizedEvenSpinWeight_pos_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.sum_torusFactorizedEvenSpinWeight_pos
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.sum_torusFactorizedEvenSpinWeight_div
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.torusFactorizedEvenSpinWeight_div_sum_mul_sum

audit_module_axioms SquareIce.TorusLimit.DKKLMIsingPositivity
