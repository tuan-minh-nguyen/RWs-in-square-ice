import SquareIce.Analysis.O3CutoffOscillation
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.cellAverageMul_norm_sq_le_vertex
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_norm_sq_le_vertex

#check @SquareIce.CellGrid.Rect.centeredEdge_sq_le_constant
#print axioms SquareIce.CellGrid.Rect.centeredEdge_sq_le_constant

#check @SquareIce.CellGrid.Rect.vertexMean_sq_le_vertexInner
#print axioms SquareIce.CellGrid.Rect.vertexMean_sq_le_vertexInner

#check @SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le

#check @SquareIce.CellGrid.Rect.restrictTile_cellAverageMul
#print axioms SquareIce.CellGrid.Rect.restrictTile_cellAverageMul

#check @SquareIce.CellGrid.Rect.sum_tileVertexMean_sq_le
#print axioms SquareIce.CellGrid.Rect.sum_tileVertexMean_sq_le

#check @SquareIce.CellGrid.Rect.sum_tileCutoff_oscillation_le
#print axioms SquareIce.CellGrid.Rect.sum_tileCutoff_oscillation_le

open Lean Elab Command

/- Enumerate the exact imported module, including generated and canonical
compiler-private declarations. Every full signature and axiom set is checked. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3CutoffOscillation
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
    `SquareIce.CellGrid.Rect.cellAverageMul_norm_sq_le_vertex,
    `SquareIce.CellGrid.Rect.centeredEdge_sq_le_constant,
    `SquareIce.CellGrid.Rect.vertexMean_sq_le_vertexInner,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le,
    `SquareIce.CellGrid.Rect.restrictTile_cellAverageMul,
    `SquareIce.CellGrid.Rect.sum_tileVertexMean_sq_le,
    `SquareIce.CellGrid.Rect.sum_tileCutoff_oscillation_le]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  if publicDeclarations.isEmpty then
    throwError "Empty public declaration inventory"
  if privateDeclarations.isEmpty then
    throwError "Empty canonical-private declaration inventory"
  let expectedPublic := #[
    `SquareIce.CellGrid.Rect.cellAverageMul_norm_sq_le_vertex,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le._simp_1_1,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le._simp_1_2,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le._simp_1_3,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le._simp_1_4,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le._simp_1_5,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le._simp_1_6,
    `SquareIce.CellGrid.Rect.cellAverageMul_oscillation_le._simp_1_7,
    `SquareIce.CellGrid.Rect.centeredEdge_sq_le_constant,
    `SquareIce.CellGrid.Rect.centeredEdge_sq_le_constant._abel_1_1,
    `SquareIce.CellGrid.Rect.restrictTile_cellAverageMul,
    `SquareIce.CellGrid.Rect.sum_tileCutoff_oscillation_le,
    `SquareIce.CellGrid.Rect.sum_tileCutoff_oscillation_le._simp_1_1,
    `SquareIce.CellGrid.Rect.sum_tileVertexMean_sq_le,
    `SquareIce.CellGrid.Rect.vertexMean_sq_le_vertexInner].qsort
      (fun a b => a.toString < b.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate := #[
    "_private.SquareIce.Analysis.O3CutoffOscillation.0.SquareIce.CellGrid.Rect.restrictTile_cellEdgeAverage"]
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
  let privateCount := declarations.countP fun name =>
    name.toString.startsWith "_private.SquareIce.Analysis.O3CutoffOscillation."
  unless privateCount > 0 do
    throwError "Empty canonical-private declaration inventory"
  logInfo m!"AUDIT_COUNTS declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} private={privateCount}"
