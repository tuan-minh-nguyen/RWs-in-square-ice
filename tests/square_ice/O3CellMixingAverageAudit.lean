import SquareIce.Analysis.O3CellMixingAverage
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellAveraging.nearbyCells
#print axioms SquareIce.CellAveraging.nearbyCells

#check @SquareIce.CellAveraging.card_nearbyCells_le
#print axioms SquareIce.CellAveraging.card_nearbyCells_le

#check @SquareIce.CellAveraging.integral_gridAverage_sq_eq
#print axioms SquareIce.CellAveraging.integral_gridAverage_sq_eq

#check @SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance
#print axioms SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance

#check @SquareIce.CellAveraging.near_far_scale_bound
#print axioms SquareIce.CellAveraging.near_far_scale_bound

open Lean Elab Command

/- Enumerate the exact imported module, including generated and canonical
compiler-private declarations. Every available full signature and axiom set is
checked; entries occurring only in the compiler module index are reported apart. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3CellMixingAverage
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  let declarations := (indexed.filter fun name =>
    fullEnv.constants.contains name)
  let compilerIndexOnly := indexed.filter fun name =>
    !fullEnv.constants.contains name
  let expectedCompilerIndexOnly := #[
    `SquareIce.CellAveraging.nearbyCells._lam_0,
    `SquareIce.CellAveraging.nearbyCells._lam_0._boxed].qsort
      (fun a b => a.toString < b.toString)
  unless compilerIndexOnly == expectedCompilerIndexOnly do
    throwError "Unexpected compiler-index-only inventory: {compilerIndexOnly}"
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let requiredPublic := #[
    `SquareIce.CellAveraging.nearbyCells,
    `SquareIce.CellAveraging.card_nearbyCells_le,
    `SquareIce.CellAveraging.integral_gridAverage_sq_eq,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance,
    `SquareIce.CellAveraging.near_far_scale_bound]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedPublic := #[
    `SquareIce.CellAveraging.card_nearbyCells_le,
    `SquareIce.CellAveraging.card_nearbyCells_le._proof_1_6,
    `SquareIce.CellAveraging.card_nearbyCells_le._proof_1_7,
    `SquareIce.CellAveraging.card_nearbyCells_le._proof_1_8,
    `SquareIce.CellAveraging.card_nearbyCells_le._simp_1_2,
    `SquareIce.CellAveraging.card_nearbyCells_le._simp_1_3,
    `SquareIce.CellAveraging.card_nearbyCells_le._simp_1_4,
    `SquareIce.CellAveraging.card_nearbyCells_le._simp_1_5,
    `SquareIce.CellAveraging.integral_gridAverage_sq_eq,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance._simp_1_1,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance._simp_1_2,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance._simp_1_3,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance._simp_1_4,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance._simp_1_5,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance._simp_1_6,
    `SquareIce.CellAveraging.integral_gridAverage_sq_le_of_covariance._simp_1_7,
    `SquareIce.CellAveraging.near_far_scale_bound,
    `SquareIce.CellAveraging.nearbyCells,
    `SquareIce.CellAveraging.nearbyCells.eq_1].qsort
      (fun a b => a.toString < b.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate : Array String := #[]
  unless publicDeclarations == expectedPublic do
    throwError "Unexpected public/generated declaration inventory: {publicDeclarations}"
  unless privateNames == expectedPrivate do
    throwError "Unexpected canonical-private declaration inventory: {privateNames}"
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    let kind := if isCompilerPrivate declaration then "AUDITED_PRIVATE" else "AUDITED_PUBLIC"
    logInfo m!"{kind} @{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"{kind}_AXIOMS @{declaration}: {axioms.toList}"
  for declaration in compilerIndexOnly do
    logInfo m!"COMPILER_INDEX_ONLY @{declaration}: no environment declaration; no axiom-free claim"
  logInfo m!"AUDIT_COUNTS indexed={indexed.size} declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} private={privateDeclarations.size} compilerIndexOnly={compilerIndexOnly.size}"
