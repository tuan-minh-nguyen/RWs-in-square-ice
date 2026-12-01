import SquareIce.Analysis.CellMeanZeroPoincare
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.vertexInner_sub_mean_sq_le_directionalEnergy
#print axioms SquareIce.CellGrid.Rect.vertexInner_sub_mean_sq_le_directionalEnergy

#check @SquareIce.CellGrid.Rect.vertexInner_meanZero_le_squareEnergy
#print axioms SquareIce.CellGrid.Rect.vertexInner_meanZero_le_squareEnergy

open Lean Elab Command

/-- Audit exactly the declarations attributed to a canonical module, including
compiler-generated and compiler-private declarations.  A module with no source
`private` declarations legitimately reports private=0; the full and visible
inventories must both be nonempty. -/
elab "audit_smx463c85_m2_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let visibleDecls := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDecls := declarations.filter isCompilerPrivate
  if visibleDecls.isEmpty then
    throwError "Module has no public/generated declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if isCompilerPrivate declaration &&
        !declaration.toString.startsWith "_private.SquareIce." then
      throwError "Noncanonical private declaration name: {declaration}"
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"@{declaration} : {info.type}"
    match info with
    | .defnInfo value => logInfo m!"@{declaration} value: {value.value}"
    | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"{declaration} axioms: {axioms.toList}"
  logInfo m!"AUDIT_MODULE_OK module={mod.getId} declarations={declarations.size} publicGenerated={visibleDecls.size} private={privateDecls.size}"

audit_smx463c85_m2_module SquareIce.Analysis.CellMeanZeroPoincare

namespace SquareIce.CellGrid.Rect

noncomputable section

private def meanAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

example (v : Vertex meanAuditCell → ℝ) (hv : vertexMean meanAuditCell v = 0) :
    vertexInner meanAuditCell v v ≤ (meanAuditCell.m : ℝ) ^ 2 *
      ‖gradient meanAuditCell v‖ ^ 2 :=
  vertexInner_meanZero_le_squareEnergy meanAuditCell rfl v hv

end

end SquareIce.CellGrid.Rect

#check @SquareIce.CellGrid.Rect.nextOrLast
#print axioms SquareIce.CellGrid.Rect.nextOrLast

#check @SquareIce.CellGrid.Rect.square_edge_array_variance_le
#print axioms SquareIce.CellGrid.Rect.square_edge_array_variance_le
