import SquareIce.TorusLimit.ChargedFrozenFibre

#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedTorusHeight
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedTorusHeight
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedState
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedState
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedNonempty
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedNonempty
#check @SquareIce.TorusLimit.ChargedFrozenFibre.normalizedHeight_chargedState
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.normalizedHeight_chargedState
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedPlusPath
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedPlusPath
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedMinusPath
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedMinusPath
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedPlusPath_signed
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedPlusPath_signed
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedMinusPath_signed
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedMinusPath_signed
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedPlusPath_crosses
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedPlusPath_crosses
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedMinusPath_crosses
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedMinusPath_crosses
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedHeight_hasOrderedCrossings_two
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedHeight_hasOrderedCrossings_two
#check @SquareIce.TorusLimit.ChargedFrozenFibre.chargedState_mem_next
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.chargedState_mem_next
#check @SquareIce.TorusLimit.ChargedFrozenFibre.delta_nonpos_of_chargedState_emptyDomain
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.delta_nonpos_of_chargedState_emptyDomain
#check @SquareIce.TorusLimit.ChargedFrozenFibre.no_positive_emptyDomain_startSideBlock_fiberwise
#print axioms SquareIce.TorusLimit.ChargedFrozenFibre.no_positive_emptyDomain_startSideBlock_fiberwise

open Lean Elab Command

elab "audit_charged_frozen_module " mod:ident : command => do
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
    logInfo m!"module declaration {declaration} axioms {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

audit_charged_frozen_module SquareIce.TorusLimit.ChargedFrozenFibre
