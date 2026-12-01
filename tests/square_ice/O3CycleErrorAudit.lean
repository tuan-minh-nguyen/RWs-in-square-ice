import SquareIce.Analysis.O3CycleError
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.Analysis.CutoffComparison.power_seven_fourths_increment
#print axioms SquareIce.Analysis.CutoffComparison.power_seven_fourths_increment

#check @SquareIce.Analysis.CutoffComparison.sum_cycle_errors_le
#print axioms SquareIce.Analysis.CutoffComparison.sum_cycle_errors_le

#check @SquareIce.Analysis.CutoffComparison.cycle_identification_error_le
#print axioms SquareIce.Analysis.CutoffComparison.cycle_identification_error_le

open Lean Elab Command

/- Guard the complete source-module inventory, including compiler-private and
generated declarations.  Print every declaration with a fully explicit type
and reject every nonstandard logical axiom dependency. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3CycleError
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let visibleDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expected := #[
    `SquareIce.Analysis.CutoffComparison.power_seven_fourths_increment,
    `SquareIce.Analysis.CutoffComparison.sum_cycle_errors_le,
    `SquareIce.Analysis.CutoffComparison.cycle_identification_error_le,
    `SquareIce.Analysis.CutoffComparison.cycle_identification_error_le._simp_1_1,
    `SquareIce.Analysis.CutoffComparison.cycle_identification_error_le._simp_1_2,
    `SquareIce.Analysis.CutoffComparison.cycle_identification_error_le._simp_1_3,
    `SquareIce.Analysis.CutoffComparison.cycle_identification_error_le._simp_1_4,
    `SquareIce.Analysis.CutoffComparison.cycle_identification_error_le._simp_1_5,
    `SquareIce.Analysis.CutoffComparison.cycle_identification_error_le._simp_1_6,
    `SquareIce.Analysis.CutoffComparison.cycle_identification_error_le._simp_1_7].qsort
      (fun a b => a.toString < b.toString)
  unless visibleDeclarations == expected do
    throwError "Unexpected public/generated inventory: {visibleDeclarations}"
  unless privateDeclarations.isEmpty do
    throwError "Unexpected private inventory: {privateDeclarations}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"MODULE DECLARATION @{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"MODULE AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"O3_CYCLE_ERROR_AUDIT_OK declarations={declarations.size} publicGenerated={visibleDeclarations.size} private={privateDeclarations.size}"
