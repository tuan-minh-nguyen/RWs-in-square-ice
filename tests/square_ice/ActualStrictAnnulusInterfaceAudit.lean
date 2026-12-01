import SquareIce.Components.ActualStrictAnnulusInterface
import Lean

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-! Full declaration discovery for the candidate, including compiler-generated
and canonical-private declarations. -/
elab "audit_o1_strict_annulus" : command => do
  let env ← getEnv
  let mod := `SquareIce.Components.ActualStrictAnnulusInterface
  let some index := env.getModuleIdx? mod
    | throwError "Candidate module is not imported: {mod}"
  let indexedDeclarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  let declarations := indexedDeclarations.filter fun name => env.contains name
  let indexOnly := indexedDeclarations.filter fun name => !env.contains name
  for name in indexOnly do
    logInfo m!"O1_STRICT_INDEX_ONLY {name}"
  if declarations.isEmpty then
    throwError "Candidate module has no declarations: {mod}"
  let privatePrefix := "_private." ++ mod.toString ++ "."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Uncategorized declaration in {mod}"
  let expectedPublic : Array String := #[
    "SquareIce.CircuitInAnnulus.eq_1",
    "SquareIce.actualRadiusCircuitInterface_of_strictJordanCutArmK_eq",
    "SquareIce.actualStrictJordanCutArmK",
    "SquareIce.actualStrictJordanCutArmK_eq_zero_iff",
    "SquareIce.actualTwoOrientation_compl_subset_strictJordanCutArm_failure",
    "SquareIce.actualTwoOrientation_compl_subset_strictJordanCutArm_failure._proof_1_1",
    "SquareIce.circuitInAnnulus_floor_add_one_floor_iff",
    "SquareIce.circuitInAnnulus_floor_add_one_floor_iff._proof_1_2",
    "SquareIce.circuitInAnnulus_floor_add_one_floor_iff._proof_1_3",
    "SquareIce.componentRadiusTop_tail_of_strictJordanCutArmTails",
    "SquareIce.filledPlanarComponent_radius_le_of_strictJordanNested",
    "SquareIce.measure_protective_compl_le_of_strictJordanCutArmTails",
    "SquareIce.measure_twoOrientation_compl_le_of_strictJordanCutArmTails"]
  let expectedPrivate : Array String := #[
    "_private.SquareIce.Components.ActualStrictAnnulusInterface.0.SquareIce.JordanNestedAlternatingCircuits.widenInner",
    "_private.SquareIce.Components.ActualStrictAnnulusInterface.0.SquareIce.JordanNestedAlternatingCircuits.widenInner._proof_1",
    "_private.SquareIce.Components.ActualStrictAnnulusInterface.0.SquareIce.JordanNestedAlternatingCircuits.widenInner._proof_2",
    "_private.SquareIce.Components.ActualStrictAnnulusInterface.0.SquareIce.circuitInAnnulus_widen_inner",
    "_private.SquareIce.Components.ActualStrictAnnulusInterface.0.SquareIce.mem_centeredFaceBox_iff_latticeRadius_le"]
  let expectedIndexOnly : Array String := #[
    "_private.SquareIce.Components.ActualStrictAnnulusInterface.0.SquareIce.JordanNestedAlternatingCircuits.widenInner._boxed",
    "_private.SquareIce.Components.ActualStrictAnnulusInterface.0.SquareIce.JordanNestedAlternatingCircuits.widenInner._redArg"]
  unless publicDeclarations.map (fun n => n.toString) == expectedPublic do
    throwError "Unexpected public/generated inventory: {publicDeclarations.map (fun n => n.toString)}"
  unless privateDeclarations.map (fun n => n.toString) == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {privateDeclarations.map (fun n => n.toString)}"
  unless indexOnly.map (fun n => n.toString) == expectedIndexOnly do
    throwError "Unexpected index-only inventory: {indexOnly.map (fun n => n.toString)}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
  for name in publicDeclarations do
    logInfo m!"O1_STRICT_PUBLIC {name}"
  for name in privateDeclarations do
    logInfo m!"O1_STRICT_PRIVATE {name}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"O1_STRICT_SIGNATURE @{declaration} : {info.type}"
    let stx := mkIdent declaration
    elabCommand (← `(command| #check @$stx))
    elabCommand (← `(command| #print axioms $stx))
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"O1_STRICT_AXIOM_GUARD @{declaration}: {axioms.toList}"
  logInfo m!"O1_STRICT_COUNTS total={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size} indexOnly={indexOnly.size}"

audit_o1_strict_annulus
