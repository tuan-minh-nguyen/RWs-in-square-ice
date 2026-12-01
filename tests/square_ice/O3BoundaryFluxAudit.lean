import SquareIce.Analysis.O3BoundaryFluxClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.datumMean_boundary_sq_le
#print axioms SquareIce.CellGrid.Rect.datumMean_boundary_sq_le

#check @SquareIce.CellGrid.Rect.restrictTile_stream_horizontal_interior
#print axioms SquareIce.CellGrid.Rect.restrictTile_stream_horizontal_interior

#check @SquareIce.CellGrid.Rect.restrictTile_stream_vertical_interior
#print axioms SquareIce.CellGrid.Rect.restrictTile_stream_vertical_interior

#check @SquareIce.CellGrid.Rect.sum_tileStream_mean_discrepancy_sq_le
#print axioms SquareIce.CellGrid.Rect.sum_tileStream_mean_discrepancy_sq_le

#check @SquareIce.FiniteCell.Grid.tileMeanPairing_increment
#print axioms SquareIce.FiniteCell.Grid.tileMeanPairing_increment

#check @SquareIce.FiniteCell.Grid.sum_tileMean_increment_sq_le
#print axioms SquareIce.FiniteCell.Grid.sum_tileMean_increment_sq_le

#check @SquareIce.FiniteCell.Grid.abs_tileMean_pairing_le
#print axioms SquareIce.FiniteCell.Grid.abs_tileMean_pairing_le

#check @SquareIce.FiniteCell.Grid.tileAdjointMean_sub_eq_stream
#print axioms SquareIce.FiniteCell.Grid.tileAdjointMean_sub_eq_stream

#check @SquareIce.FiniteCell.Grid.sum_tileAdjointMean_discrepancy_sq_le
#print axioms SquareIce.FiniteCell.Grid.sum_tileAdjointMean_discrepancy_sq_le

#check @SquareIce.FiniteCell.Grid.abs_tileAdjointMean_pairing_le
#print axioms SquareIce.FiniteCell.Grid.abs_tileAdjointMean_pairing_le

open Lean Elab Command

/- Enumerate the exact imported module, including generated and canonical
compiler-private declarations. Every full signature and axiom set is checked. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3BoundaryFlux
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
    `SquareIce.CellGrid.Rect.datumMean_boundary_sq_le,
    `SquareIce.CellGrid.Rect.restrictTile_stream_horizontal_interior,
    `SquareIce.CellGrid.Rect.restrictTile_stream_vertical_interior,
    `SquareIce.CellGrid.Rect.sum_tileStream_mean_discrepancy_sq_le]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedPublic := #[
    `SquareIce.CellGrid.Rect.datumMean_boundary_sq_le,
    `SquareIce.CellGrid.Rect.mk.congr_simp,
    `SquareIce.CellGrid.Rect.partitionSquare.eq_1,
    `SquareIce.CellGrid.Rect.restrictTile_stream_horizontal_interior,
    `SquareIce.CellGrid.Rect.restrictTile_stream_horizontal_interior._proof_1_1,
    `SquareIce.CellGrid.Rect.restrictTile_stream_horizontal_interior._proof_1_2,
    `SquareIce.CellGrid.Rect.restrictTile_stream_horizontal_interior._proof_1_3,
    `SquareIce.CellGrid.Rect.restrictTile_stream_horizontal_interior._proof_1_4,
    `SquareIce.CellGrid.Rect.restrictTile_stream_vertical_interior,
    `SquareIce.CellGrid.Rect.restrictTile_stream_vertical_interior._proof_1_1,
    `SquareIce.CellGrid.Rect.restrictTile_stream_vertical_interior._proof_1_2,
    `SquareIce.CellGrid.Rect.restrictTile_stream_vertical_interior._proof_1_3,
    `SquareIce.CellGrid.Rect.restrictTile_stream_vertical_interior._proof_1_4,
    `SquareIce.CellGrid.Rect.sum_tileStream_mean_discrepancy_sq_le,
    `SquareIce.CellGrid.Rect.sum_tileStream_mean_discrepancy_sq_le._simp_1_1].qsort
      (fun a b => a.toString < b.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate := #[
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.boundary_array_mean_sq_le",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.boundary_array_mean_sq_le._simp_1_1",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.boundary_array_mean_sq_le._simp_1_2",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.boundary_array_mean_sq_le._simp_1_3",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.boundary_array_mean_sq_le._simp_1_4",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.boundary_array_mean_sq_le._simp_1_5",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.boundary_array_mean_sq_le._simp_1_6",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.boundary_array_mean_sq_le._simp_1_7",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.endpoint_weight_sum",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.tileIndex_at_vertex",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.tileIndex_before_vertex",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.tileIndex_before_vertex._proof_1_1",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.tileVertexIndex_interior",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.tileVertexIndex_interior._proof_1_1",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.tileVertexIndex_interior._proof_1_2",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.tile_faceA",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.tile_faceB",
    "_private.SquareIce.Analysis.O3BoundaryFlux.0.SquareIce.CellGrid.Rect.weighted_sum_sq_le"]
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

open Lean Elab Command

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let clientDeclarations := #[
    `SquareIce.FiniteCell.Grid.tileMeanPairing_increment,
    `SquareIce.FiniteCell.Grid.sum_tileMean_increment_sq_le,
    `SquareIce.FiniteCell.Grid.abs_tileMean_pairing_le,
    `SquareIce.FiniteCell.Grid.tileAdjointMean_sub_eq_stream,
    `SquareIce.FiniteCell.Grid.sum_tileAdjointMean_discrepancy_sq_le,
    `SquareIce.FiniteCell.Grid.abs_tileAdjointMean_pairing_le]
  for declaration in clientDeclarations do
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"CLIENT_AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"CLIENT_COUNTS declarations={clientDeclarations.size}"
