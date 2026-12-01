import SquareIce.Analysis.O3CellNeumannHessian
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.lineDifference
#print axioms SquareIce.CellGrid.Rect.lineDifference
#check @SquareIce.CellGrid.Rect.lineIncidence
#print axioms SquareIce.CellGrid.Rect.lineIncidence
#check @SquareIce.CellGrid.Rect.lineNeumann
#print axioms SquareIce.CellGrid.Rect.lineNeumann
#check @SquareIce.CellGrid.Rect.lineNeumann_pairing
#print axioms SquareIce.CellGrid.Rect.lineNeumann_pairing
#check @SquareIce.CellGrid.Rect.lineNeumann_sub
#print axioms SquareIce.CellGrid.Rect.lineNeumann_sub
#check @SquareIce.CellGrid.Rect.horizontalNeumann
#print axioms SquareIce.CellGrid.Rect.horizontalNeumann
#check @SquareIce.CellGrid.Rect.verticalNeumann
#print axioms SquareIce.CellGrid.Rect.verticalNeumann
#check @SquareIce.CellGrid.Rect.mixedCellDifference
#print axioms SquareIce.CellGrid.Rect.mixedCellDifference
#check @SquareIce.CellGrid.Rect.cellNeumann_eq_directional
#print axioms SquareIce.CellGrid.Rect.cellNeumann_eq_directional
#check @SquareIce.CellGrid.Rect.lineDifference_verticalNeumann
#print axioms SquareIce.CellGrid.Rect.lineDifference_verticalNeumann
#check @SquareIce.CellGrid.Rect.directionalNeumann_mixed_pairing
#print axioms SquareIce.CellGrid.Rect.directionalNeumann_mixed_pairing
#check @SquareIce.CellGrid.Rect.weighted_vertex_add_sq
#print axioms SquareIce.CellGrid.Rect.weighted_vertex_add_sq
#check @SquareIce.CellGrid.Rect.cellNeumann_hessian_energy
#print axioms SquareIce.CellGrid.Rect.cellNeumann_hessian_energy
#check @SquareIce.CellGrid.Rect.cellNeumann_mixed_sq_le
#print axioms SquareIce.CellGrid.Rect.cellNeumann_mixed_sq_le
#check @SquareIce.CellGrid.Rect.lineNeumann_interior
#print axioms SquareIce.CellGrid.Rect.lineNeumann_interior
#check @SquareIce.CellGrid.Rect.horizontal_secondDifference_eq
#print axioms SquareIce.CellGrid.Rect.horizontal_secondDifference_eq
#check @SquareIce.CellGrid.Rect.vertical_secondDifference_eq
#print axioms SquareIce.CellGrid.Rect.vertical_secondDifference_eq
#check @SquareIce.CellGrid.Rect.cellNeumann_directional_sq_bounds
#print axioms SquareIce.CellGrid.Rect.cellNeumann_directional_sq_bounds

open Lean Elab Command

/- Independently audit the exact imported module inventory. Both the visible
and canonical-private inventories are guarded by exact names. Every declaration
is printed with its fully explicit type; definitions also have their bodies
printed. Only the three standard logical axioms are admitted. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3CellNeumannHessian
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
  let expectedVisible := #[
    `SquareIce.CellGrid.Rect.cellNeumann_directional_sq_bounds,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional._simp_1_10,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional._simp_1_11,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional._simp_1_3,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional._simp_1_5,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional._simp_1_6,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional._simp_1_7,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional._simp_1_8,
    `SquareIce.CellGrid.Rect.cellNeumann_eq_directional._simp_1_9,
    `SquareIce.CellGrid.Rect.cellNeumann_hessian_energy,
    `SquareIce.CellGrid.Rect.cellNeumann_mixed_sq_le,
    `SquareIce.CellGrid.Rect.directionalNeumann_mixed_pairing,
    `SquareIce.CellGrid.Rect.horizontalNeumann,
    `SquareIce.CellGrid.Rect.horizontalNeumann.eq_1,
    `SquareIce.CellGrid.Rect.horizontal_secondDifference_eq,
    `SquareIce.CellGrid.Rect.lineDifference,
    `SquareIce.CellGrid.Rect.lineDifference.eq_1,
    `SquareIce.CellGrid.Rect.lineDifference_verticalNeumann,
    `SquareIce.CellGrid.Rect.lineIncidence,
    `SquareIce.CellGrid.Rect.lineIncidence.eq_1,
    `SquareIce.CellGrid.Rect.lineNeumann,
    `SquareIce.CellGrid.Rect.lineNeumann_interior,
    `SquareIce.CellGrid.Rect.lineNeumann_interior._proof_1_1,
    `SquareIce.CellGrid.Rect.lineNeumann_interior._proof_1_2,
    `SquareIce.CellGrid.Rect.lineNeumann_pairing,
    `SquareIce.CellGrid.Rect.lineNeumann_pairing._simp_1_1,
    `SquareIce.CellGrid.Rect.lineNeumann_pairing._simp_1_2,
    `SquareIce.CellGrid.Rect.lineNeumann_pairing._simp_1_3,
    `SquareIce.CellGrid.Rect.lineNeumann_pairing._simp_1_4,
    `SquareIce.CellGrid.Rect.lineNeumann_pairing._simp_1_5,
    `SquareIce.CellGrid.Rect.lineNeumann_pairing._simp_1_6,
    `SquareIce.CellGrid.Rect.lineNeumann_pairing._simp_1_7,
    `SquareIce.CellGrid.Rect.lineNeumann_sub,
    `SquareIce.CellGrid.Rect.mixedCellDifference,
    `SquareIce.CellGrid.Rect.mixedCellDifference.eq_1,
    `SquareIce.CellGrid.Rect.verticalNeumann,
    `SquareIce.CellGrid.Rect.verticalNeumann.eq_1,
    `SquareIce.CellGrid.Rect.vertical_secondDifference_eq,
    `SquareIce.CellGrid.Rect.weighted_vertex_add_sq].qsort
      (fun a b => a.toString < b.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate := #[
    "_private.SquareIce.Analysis.O3CellNeumannHessian.0.SquareIce.CellGrid.Rect.edgeWeight.match_1.eq_1",
    "_private.SquareIce.Analysis.O3CellNeumannHessian.0.SquareIce.CellGrid.Rect.edgeWeight.match_1.eq_2",
    "_private.SquareIce.Analysis.O3CellNeumannHessian.0.SquareIce.CellGrid.Rect.edgeWeight.match_1.splitter",
    "_private.SquareIce.Analysis.O3CellNeumannHessian.0.SquareIce.CellGrid.Rect.sum_lineIncidence"].qsort
      (fun a b => a < b)
  unless visibleDeclarations == expectedVisible do
    throwError "Unexpected public/generated inventory: {visibleDeclarations}"
  unless privateNames == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {privateNames}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"MODULE DECLARATION @{declaration} : {info.type}"
    match info with
    | .defnInfo value => logInfo m!"DEFINITION BODY @{declaration} : {value.value}"
    | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"MODULE AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"O3_CELL_NEUMANN_HESSIAN_AUDIT_OK declarations={declarations.size} publicGenerated={visibleDeclarations.size} private={privateDeclarations.size}"
