import SquareIce.Analysis.CellJoinedMoserDoubling
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.joinedMoser_successor_of_generator
#print axioms SquareIce.CellGrid.Rect.joinedMoser_successor_of_generator

#check @SquareIce.CellGrid.Rect.joinedMoser_doubling_of_generator
#print axioms SquareIce.CellGrid.Rect.joinedMoser_doubling_of_generator

open Lean Elab Command

/-- Audit every declaration attributed to the canonical module, including
compiler-private and generated declarations. -/
elab "audit_smx438ojv_m3_doubling_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if declaration.toString.startsWith "_private..ultramath" then
      throwError "Noncanonical private declaration name: {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"{declaration} axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

audit_smx438ojv_m3_doubling_module SquareIce.Analysis.CellJoinedMoserDoubling
