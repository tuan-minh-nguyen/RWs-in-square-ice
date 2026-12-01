import SquareIce.Analysis.O3CellNeumann
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.weighted_vertex_cauchySchwarz_sq
#print axioms SquareIce.CellGrid.Rect.weighted_vertex_cauchySchwarz_sq

#check @SquareIce.CellGrid.Rect.weighted_vertex_self_nonneg
#print axioms SquareIce.CellGrid.Rect.weighted_vertex_self_nonneg

#check @SquareIce.CellGrid.Rect.weighted_vertex_eq_zero
#print axioms SquareIce.CellGrid.Rect.weighted_vertex_eq_zero

#check @SquareIce.CellGrid.Rect.vertexInner_gradientAdjoint
#print axioms SquareIce.CellGrid.Rect.vertexInner_gradientAdjoint

#check @SquareIce.CellGrid.Rect.cellMeanMap
#print axioms SquareIce.CellGrid.Rect.cellMeanMap

#check @SquareIce.CellGrid.Rect.cellGradientAdjointMap
#print axioms SquareIce.CellGrid.Rect.cellGradientAdjointMap

#check @SquareIce.CellGrid.Rect.cellNeumann
#print axioms SquareIce.CellGrid.Rect.cellNeumann

#check @SquareIce.CellGrid.Rect.cellNeumann_mean_zero
#print axioms SquareIce.CellGrid.Rect.cellNeumann_mean_zero

#check @SquareIce.CellGrid.Rect.cellNeumann_pairing
#print axioms SquareIce.CellGrid.Rect.cellNeumann_pairing

#check @SquareIce.CellGrid.Rect.centeredCellNeumann
#print axioms SquareIce.CellGrid.Rect.centeredCellNeumann

#check @SquareIce.CellGrid.Rect.centeredCellNeumann_injective
#print axioms SquareIce.CellGrid.Rect.centeredCellNeumann_injective

#check @SquareIce.CellGrid.Rect.existsUnique_cellNeumann
#print axioms SquareIce.CellGrid.Rect.existsUnique_cellNeumann

#check @SquareIce.CellGrid.Rect.cellNeumann_gradient_sq_le
#print axioms SquareIce.CellGrid.Rect.cellNeumann_gradient_sq_le

open Lean Elab Command

/- Independently audit the exact imported module inventory.  The visible
inventory is guarded by equality, not merely by a count, and this source has no
private declarations.  Every declaration is printed with its fully explicit
type; definitions also have their bodies printed.  Only the three standard
logical axioms are admitted. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3CellNeumann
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
    `SquareIce.CellGrid.Rect.weighted_vertex_cauchySchwarz_sq,
    `SquareIce.CellGrid.Rect.weighted_vertex_self_nonneg,
    `SquareIce.CellGrid.Rect.weighted_vertex_eq_zero,
    `SquareIce.CellGrid.Rect.vertexInner_gradientAdjoint,
    `SquareIce.CellGrid.Rect.cellMeanMap,
    `SquareIce.CellGrid.Rect.cellMeanMap._proof_1,
    `SquareIce.CellGrid.Rect.cellMeanMap._proof_2,
    `SquareIce.CellGrid.Rect.cellGradientAdjoint.eq_1,
    `SquareIce.CellGrid.Rect.cellGradientAdjointMap,
    `SquareIce.CellGrid.Rect.cellGradientAdjointMap._proof_1,
    `SquareIce.CellGrid.Rect.cellGradientAdjointMap._proof_2,
    `SquareIce.CellGrid.Rect.cellNeumann,
    `SquareIce.CellGrid.Rect.cellNeumann._proof_1,
    `SquareIce.CellGrid.Rect.cellNeumann_mean_zero,
    `SquareIce.CellGrid.Rect.cellNeumann_pairing,
    `SquareIce.CellGrid.Rect.centeredCellNeumann,
    `SquareIce.CellGrid.Rect.centeredCellNeumann._proof_1,
    `SquareIce.CellGrid.Rect.centeredCellNeumann._proof_2,
    `SquareIce.CellGrid.Rect.centeredCellNeumann._proof_3,
    `SquareIce.CellGrid.Rect.centeredCellNeumann._proof_4,
    `SquareIce.CellGrid.Rect.centeredCellNeumann._proof_5,
    `SquareIce.CellGrid.Rect.centeredCellNeumann_injective,
    `SquareIce.CellGrid.Rect.existsUnique_cellNeumann,
    `SquareIce.CellGrid.Rect.vertexMean.eq_1,
    `SquareIce.CellGrid.Rect.cellNeumann_gradient_sq_le].qsort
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
    match info with
    | .defnInfo value => logInfo m!"DEFINITION BODY @{declaration} : {value.value}"
    | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"MODULE AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"O3_CELL_NEUMANN_AUDIT_OK declarations={declarations.size} publicGenerated={visibleDeclarations.size} private={privateDeclarations.size}"
