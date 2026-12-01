import SquareIce.Analysis.O3ActualCellPoincare
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.FiniteCell.Grid.weighted_tile_sum_mul_le
#print axioms SquareIce.FiniteCell.Grid.weighted_tile_sum_mul_le

#check @SquareIce.FiniteCell.Grid.sum_tileMean_centered_pairing
#print axioms SquareIce.FiniteCell.Grid.sum_tileMean_centered_pairing

#check @SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare
#print axioms SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare

open Lean Elab Command

/- Independently enumerate the imported module, including compiler-private and
generated declarations. Each full signature and axiom set is checked here. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3ActualCellPoincare
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let requiredPublic := #[
    `SquareIce.FiniteCell.Grid.weighted_tile_sum_mul_le,
    `SquareIce.FiniteCell.Grid.sum_tileMean_centered_pairing,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedPublic := #[
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare._simp_1_1,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare._simp_1_2,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare._simp_1_3,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare._simp_1_4,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare._simp_1_5,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare._simp_1_6,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare._simp_1_7,
    `SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare._simp_1_8,
    `SquareIce.FiniteCell.Grid.sum_tileMean_centered_pairing,
    `SquareIce.FiniteCell.Grid.weighted_tile_sum_mul_le].qsort
      (fun a b => a.toString < b.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate := #[
    "_private.SquareIce.Analysis.O3ActualCellPoincare.0.SquareIce.FiniteCell.Grid.weighted_sum_sq_nonneg"]
  unless publicDeclarations == expectedPublic do
    throwError "Unexpected public/generated declaration inventory: {publicDeclarations}"
  unless privateNames == expectedPrivate do
    throwError "Unexpected canonical-private declaration inventory: {privateNames}"
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    let kind := if declaration.toString.startsWith "_private."
      then "AUDITED_PRIVATE" else "AUDITED_PUBLIC"
    logInfo m!"{kind} @{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"{kind}_AXIOMS @{declaration}: {axioms.toList}"
  let privateCount := declarations.countP fun name =>
    name.toString.startsWith "_private.SquareIce.Analysis.O3ActualCellPoincare."
  unless privateCount > 0 do
    throwError "Empty canonical-private declaration inventory"
  logInfo m!"AUDIT_COUNTS declarations={declarations.size} requiredPublic={requiredPublic.size} private={privateCount}"
