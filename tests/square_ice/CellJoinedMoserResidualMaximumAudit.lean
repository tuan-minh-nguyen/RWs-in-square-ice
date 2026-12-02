import SquareIce.Analysis.CellJoinedMoserResidualMaximum
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.CellGrid.Rect.joinedMoser_shift_sq_le_base_add_source_normalizedLeftRowResidual
#print axioms SquareIce.CellGrid.Rect.joinedMoser_shift_sq_le_base_add_source_normalizedLeftRowResidual

#check @SquareIce.CellGrid.Rect.joinedMoser_shift_sq_le_base_add_source_meanExcess_oscillation
#print axioms SquareIce.CellGrid.Rect.joinedMoser_shift_sq_le_base_add_source_meanExcess_oscillation

open Lean Elab Command

/-- Audit every declaration attributed to the new canonical module, including
compiler-generated and compiler-private declarations.  A module with no source
`private` declaration legitimately reports `private=0`. -/
elab "audit_m4_moser_residual_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let visibleDecls := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDecls := declarations.filter isCompilerPrivate
  if visibleDecls.isEmpty then
    throwError "Module has no public/generated declarations: {mod.getId}"
  let expected : Array Name := #[
    `SquareIce.CellGrid.Rect.joinedMoser_shift_sq_le_base_add_source_normalizedLeftRowResidual,
    `SquareIce.CellGrid.Rect.joinedMoser_shift_sq_le_base_add_source_meanExcess_oscillation
  ]
  unless expected.all declarations.contains do
    throwError "The two new public theorems are missing from the module inventory"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if isCompilerPrivate declaration &&
        !declaration.toString.startsWith "_private.SquareIce." then
      throwError "Noncanonical private declaration name: {declaration}"
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"FULL-@ SIGNATURE @{declaration} : {info.type}"
    match info with
    | .defnInfo value => logInfo m!"@{declaration} value: {value.value}"
    | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"PRINT AXIOMS {declaration}: {axioms.toList}"
  logInfo m!"AUDIT_MODULE_OK module={mod.getId} declarations={declarations.size} publicGenerated={visibleDecls.size} private={privateDecls.size}"

audit_m4_moser_residual_module SquareIce.Analysis.CellJoinedMoserResidualMaximum
