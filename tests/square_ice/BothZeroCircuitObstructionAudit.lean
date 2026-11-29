import SquareIce.TorusLimit.BothZeroCircuitObstruction
import Lean

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.ValidBothZeroSpinCompletion
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.ValidBothZeroSpinCompletion

#check @SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.validOddSpinCompletion_of_validBothZero
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.validOddSpinCompletion_of_validBothZero

#check @SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.admissible_of_stateWeight_one_eq_one
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.admissible_of_stateWeight_one_eq_one

#check @SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.validOddSpinCompletion_toSpinState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.validOddSpinCompletion_toSpinState

#check @SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.validBothZeroSpinCompletion_toSpinState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.validBothZeroSpinCompletion_toSpinState

#check @SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.exists_fixed_fibre_zero_lt_e8_completionCount
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.exists_fixed_fibre_zero_lt_e8_completionCount

#check @SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.exists_fixed_fibre_raw_mass_ne_bothZero_count
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.BothZeroCircuitObstruction.exists_fixed_fibre_raw_mass_ne_bothZero_count

open Lean Elab Command

elab "audit_both_zero_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let decls := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if decls.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for d in decls do
    let axioms ← collectAxioms d
    unless axioms.all allowed.contains do
      throwError "{d} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {decls.size} declarations in {mod.getId}; only permitted axioms occur"

audit_both_zero_module SquareIce.TorusLimit.BothZeroCircuitObstruction
