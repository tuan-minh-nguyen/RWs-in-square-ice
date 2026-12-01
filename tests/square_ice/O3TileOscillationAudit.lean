import SquareIce.Analysis.O3TileOscillation
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.centeredEdge
#print axioms SquareIce.CellGrid.Rect.centeredEdge

#check @SquareIce.CellGrid.Rect.datumMean_centeredEdge
#print axioms SquareIce.CellGrid.Rect.datumMean_centeredEdge

#check @SquareIce.CellGrid.Rect.cellInner_mean_centered
#print axioms SquareIce.CellGrid.Rect.cellInner_mean_centered

#check @SquareIce.CellGrid.Rect.cellNormSq_mean_centered
#print axioms SquareIce.CellGrid.Rect.cellNormSq_mean_centered

#check @SquareIce.CellGrid.Rect.cellMean_norm_sq_le
#print axioms SquareIce.CellGrid.Rect.cellMean_norm_sq_le

#check @SquareIce.CellGrid.Rect.centeredEdge_norm_sq_le
#print axioms SquareIce.CellGrid.Rect.centeredEdge_norm_sq_le

#check @SquareIce.CellGrid.Rect.horizontal_centeredEnergy_le
#print axioms SquareIce.CellGrid.Rect.horizontal_centeredEnergy_le

#check @SquareIce.CellGrid.Rect.vertical_centeredEnergy_le
#print axioms SquareIce.CellGrid.Rect.vertical_centeredEnergy_le

#check @SquareIce.CellGrid.Rect.tile_gradient_oscillation_le
#print axioms SquareIce.CellGrid.Rect.tile_gradient_oscillation_le

#check @SquareIce.CellGrid.Rect.sum_tile_gradient_oscillation_le
#print axioms SquareIce.CellGrid.Rect.sum_tile_gradient_oscillation_le

open Lean Elab Command

/- Audit every public root and generated companion, and the complete canonical
compiler-private inventory. Required-name and nonempty guards reject stale
imports or an accidentally empty private selection. -/
run_cmd do
  let env ← getEnv
  let publicRoots : Array String := #[
    "SquareIce.CellGrid.Rect.centeredEdge",
    "SquareIce.CellGrid.Rect.datumMean_centeredEdge",
    "SquareIce.CellGrid.Rect.cellInner_mean_centered",
    "SquareIce.CellGrid.Rect.cellNormSq_mean_centered",
    "SquareIce.CellGrid.Rect.cellMean_norm_sq_le",
    "SquareIce.CellGrid.Rect.centeredEdge_norm_sq_le",
    "SquareIce.CellGrid.Rect.horizontal_centeredEnergy_le",
    "SquareIce.CellGrid.Rect.vertical_centeredEnergy_le",
    "SquareIce.CellGrid.Rect.tile_gradient_oscillation_le",
    "SquareIce.CellGrid.Rect.sum_tile_gradient_oscillation_le"]
  let publicDecls := env.constants.fold (init := #[]) fun decls name info =>
    if publicRoots.contains name.toString || publicRoots.any (fun root =>
        name.toString.startsWith (root ++ ".")) then
      decls.push (name, info)
    else
      decls
  unless publicDecls.size ≥ publicRoots.size do
    throwError "Missing public declarations: found only {publicDecls.size}"
  for root in publicRoots do
    unless publicDecls.any (fun entry => entry.1.toString == root) do
      throwError "Missing required public declaration {root}"
  for (name, info) in publicDecls do
    let axioms ← collectAxioms name
    logInfo m!"AUDITED_PUBLIC @{name} : {info.type}"
    logInfo m!"AUDITED_PUBLIC_AXIOMS {name}: {axioms.toList}"
    for axiomName in axioms do
      unless axiomName == ``propext || axiomName == ``Classical.choice ||
          axiomName == ``Quot.sound do
        throwError "Nonstandard axiom {axiomName} in {name}"
  let privateRoots : Array String := #[
    "tileIndex_next_val",
    "tile_horizontal_longitudinal_sq_le",
    "tile_vertical_longitudinal_sq_le",
    "tile_horizontal_mixed",
    "tile_vertical_mixed"]
  let privateDecls := env.constants.fold (init := #[]) fun decls name info =>
    if name.toString.startsWith
        "_private.SquareIce.Analysis.O3TileOscillation." then
      decls.push (name, info)
    else
      decls
  unless privateDecls.size > 0 do
    throwError "Empty canonical private declaration inventory"
  for root in privateRoots do
    unless privateDecls.any (fun entry => entry.1.toString.contains root) do
      let found := privateDecls.map (fun entry => entry.1)
      throwError "Missing canonical private declaration {root}; found {found}"
  for (name, info) in privateDecls do
    let axioms ← collectAxioms name
    logInfo m!"AUDITED_PRIVATE @{name} : {info.type}"
    logInfo m!"AUDITED_PRIVATE_AXIOMS {name}: {axioms.toList}"
    for axiomName in axioms do
      unless axiomName == ``propext || axiomName == ``Classical.choice ||
          axiomName == ``Quot.sound do
        throwError "Nonstandard axiom {axiomName} in {name}"
  let generatedPublic := publicDecls.filter fun (name, _) =>
    name.toString.contains "._"
  let generatedPrivate := privateDecls.filter fun (name, _) =>
    name.toString.contains "._"
  logInfo m!"AUDIT_COUNTS public={publicDecls.size} requiredPublic={publicRoots.size} private={privateDecls.size} requiredPrivate={privateRoots.size} generatedPublic={generatedPublic.size} generatedPrivate={generatedPrivate.size}"
