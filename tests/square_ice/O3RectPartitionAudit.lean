import SquareIce.Analysis.O3RectPartition
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.partitionSquare
#print axioms SquareIce.CellGrid.Rect.partitionSquare

#check @SquareIce.CellGrid.Rect.tileIndex
#print axioms SquareIce.CellGrid.Rect.tileIndex

#check @SquareIce.CellGrid.Rect.tileVertexIndex
#print axioms SquareIce.CellGrid.Rect.tileVertexIndex

#check @SquareIce.CellGrid.Rect.tileVertexIndex_castSucc
#print axioms SquareIce.CellGrid.Rect.tileVertexIndex_castSucc

#check @SquareIce.CellGrid.Rect.tileVertexIndex_succ
#print axioms SquareIce.CellGrid.Rect.tileVertexIndex_succ

#check @SquareIce.CellGrid.Rect.sum_tileIndex
#print axioms SquareIce.CellGrid.Rect.sum_tileIndex

#check @SquareIce.CellGrid.Rect.sum_tileVertexIndex
#print axioms SquareIce.CellGrid.Rect.sum_tileVertexIndex

#check @SquareIce.CellGrid.Rect.smallSquare
#print axioms SquareIce.CellGrid.Rect.smallSquare

#check @SquareIce.CellGrid.Rect.largeSquare
#print axioms SquareIce.CellGrid.Rect.largeSquare

#check @SquareIce.CellGrid.Rect.tileVertex
#print axioms SquareIce.CellGrid.Rect.tileVertex

#check @SquareIce.CellGrid.Rect.tileFace
#print axioms SquareIce.CellGrid.Rect.tileFace

#check @SquareIce.CellGrid.Rect.tileEdge
#print axioms SquareIce.CellGrid.Rect.tileEdge

#check @SquareIce.CellGrid.Rect.restrictTileVertex
#print axioms SquareIce.CellGrid.Rect.restrictTileVertex

#check @SquareIce.CellGrid.Rect.restrictTileFace
#print axioms SquareIce.CellGrid.Rect.restrictTileFace

#check @SquareIce.CellGrid.Rect.restrictTileEdge
#print axioms SquareIce.CellGrid.Rect.restrictTileEdge

#check @SquareIce.CellGrid.Rect.restrictTile_gradient
#print axioms SquareIce.CellGrid.Rect.restrictTile_gradient

#check @SquareIce.CellGrid.Rect.sum_tileFace
#print axioms SquareIce.CellGrid.Rect.sum_tileFace

#check @SquareIce.CellGrid.Rect.sum_tileHorizontal
#print axioms SquareIce.CellGrid.Rect.sum_tileHorizontal

#check @SquareIce.CellGrid.Rect.sum_tileVertical
#print axioms SquareIce.CellGrid.Rect.sum_tileVertical

#check @SquareIce.CellGrid.Rect.sum_tileVertex
#print axioms SquareIce.CellGrid.Rect.sum_tileVertex

#check @SquareIce.CellGrid.Rect.sum_tileEdge
#print axioms SquareIce.CellGrid.Rect.sum_tileEdge

#check @SquareIce.CellGrid.Rect.tileMass
#print axioms SquareIce.CellGrid.Rect.tileMass

#check @SquareIce.CellGrid.Rect.tileMass_nonneg
#print axioms SquareIce.CellGrid.Rect.tileMass_nonneg

#check @SquareIce.CellGrid.Rect.sum_tileInner
#print axioms SquareIce.CellGrid.Rect.sum_tileInner

#check @SquareIce.CellGrid.Rect.sum_tileNormSq
#print axioms SquareIce.CellGrid.Rect.sum_tileNormSq

#check @SquareIce.CellGrid.Rect.sum_tileVertexInner
#print axioms SquareIce.CellGrid.Rect.sum_tileVertexInner

#check @SquareIce.CellGrid.Rect.sum_tileStreamForm
#print axioms SquareIce.CellGrid.Rect.sum_tileStreamForm

open Lean Elab Command

/-- Discover every declaration attributed to the exact module, with nonempty
public/generated and canonical-private inventories.  The literal commands
above check each authored declaration; full signatures and recursive axiom
inventories below cover generated and internal entries as well. -/
elab "audit_o3_rect_partition " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {mod.getId}"
  let privatePrefix := "_private.SquareIce.Analysis.O3RectPartition."
  let privateHelper := "_private.SquareIce.Analysis.O3RectPartition.0.SquareIce.CellGrid.Rect.sum_tile_nat"
  if (declarations.filter fun name => name.toString == privateHelper).size != 1 then
    throwError "Expected exactly one canonical sum_tile_nat helper in {mod.getId}"
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  if publicDeclarations.isEmpty then
    throwError "No public/generated declarations found in {mod.getId}"
  if privateDeclarations.isEmpty then
    throwError "No canonical-private declarations found in {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
      match info with
      | .defnInfo value => logInfo m!"@{declaration} value: {value.value}"
      | _ => pure ()
    if declaration.toString == privateHelper then
      let stx := mkIdent declaration
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"AXIOM_GUARD @{declaration}: {axioms.toList}"
  logInfo m!"INVENTORY_GUARD total={declarations.size} public={publicDeclarations.size} canonicalPrivate={privateDeclarations.size} module={mod.getId}"

audit_o3_rect_partition SquareIce.Analysis.O3RectPartition
