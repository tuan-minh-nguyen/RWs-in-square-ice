import SquareIce.Analysis.O3CutoffEnergyComparisonClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise
#print axioms SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise

#check @SquareIce.CellGrid.Rect.sum_tileVertexMean
#print axioms SquareIce.CellGrid.Rect.sum_tileVertexMean

#check @SquareIce.CellGrid.Rect.abs_sum_tileCutoffValue_sub_one_le
#print axioms SquareIce.CellGrid.Rect.abs_sum_tileCutoffValue_sub_one_le

#check @SquareIce.FiniteCell.Grid.localizedEdgeEnergy
#print axioms SquareIce.FiniteCell.Grid.localizedEdgeEnergy

#check @SquareIce.FiniteCell.Grid.localizedEdgeEnergy_eq
#print axioms SquareIce.FiniteCell.Grid.localizedEdgeEnergy_eq

#check @SquareIce.FiniteCell.Grid.localizedEdgeEnergy_nonneg
#print axioms SquareIce.FiniteCell.Grid.localizedEdgeEnergy_nonneg

#check @SquareIce.FiniteCell.Grid.localizedEdgeEnergy_le
#print axioms SquareIce.FiniteCell.Grid.localizedEdgeEnergy_le

#check @SquareIce.FiniteCell.Grid.localizedEdgeEnergy_compare
#print axioms SquareIce.FiniteCell.Grid.localizedEdgeEnergy_compare

#check @SquareIce.FiniteCell.Grid.const_mul_edgeEnergy_le_localized_add
#print axioms SquareIce.FiniteCell.Grid.const_mul_edgeEnergy_le_localized_add

#check @SquareIce.FiniteCell.Grid.sum_tileLocalizedEdgeEnergy
#print axioms SquareIce.FiniteCell.Grid.sum_tileLocalizedEdgeEnergy

#check @SquareIce.FiniteCell.Grid.polynomial_cutoff_localization_compare
#print axioms SquareIce.FiniteCell.Grid.polynomial_cutoff_localization_compare

open Lean Elab Command

/- Enumerate the exact imported module, including generated and canonical
compiler-private declarations. Every full signature and axiom set is checked. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3CutoffEnergyComparison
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
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise,
    `SquareIce.CellGrid.Rect.sum_tileVertexMean,
    `SquareIce.CellGrid.Rect.abs_sum_tileCutoffValue_sub_one_le,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy_eq,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy_nonneg,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy_le,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy_compare,
    `SquareIce.FiniteCell.Grid.const_mul_edgeEnergy_le_localized_add,
    `SquareIce.FiniteCell.Grid.sum_tileLocalizedEdgeEnergy,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localization_compare]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedPublic := #[
    `SquareIce.CellGrid.Rect.abs_sum_tileCutoffValue_sub_one_le,
    `SquareIce.CellGrid.Rect.abs_sum_tileCutoffValue_sub_one_le._simp_1_1,
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise,
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise._simp_1_1,
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise._simp_1_2,
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise._simp_1_3,
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise._simp_1_4,
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise._simp_1_5,
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise._simp_1_6,
    `SquareIce.CellGrid.Rect.abs_vertexMean_sub_le_of_pointwise._simp_1_7,
    `SquareIce.CellGrid.Rect.sum_tileVertexMean,
    `SquareIce.FiniteCell.Grid.const_mul_edgeEnergy_le_localized_add,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy_compare,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy_eq,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy_le,
    `SquareIce.FiniteCell.Grid.localizedEdgeEnergy_nonneg,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localization_compare,
    `SquareIce.FiniteCell.Grid.sum_tileLocalizedEdgeEnergy]
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate := #[
    "_private.SquareIce.Analysis.O3CutoffEnergyComparison.0.SquareIce.FiniteCell.Grid.edgeAverage_nonneg_le"]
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
  logInfo m!"AUDIT_COUNTS declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} private={privateDeclarations.size}"
