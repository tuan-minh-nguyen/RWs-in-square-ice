import SquareIce.Analysis.CellLocalEnergyMoments
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.cellFaceMeanSq
#print axioms SquareIce.CellGrid.Rect.cellFaceMeanSq

#check @SquareIce.CellGrid.Rect.cellFaceMeanSq_nonneg
#print axioms SquareIce.CellGrid.Rect.cellFaceMeanSq_nonneg

#check @SquareIce.CellGrid.Rect.streamOperator_constant_pairing_sq_le
#print axioms SquareIce.CellGrid.Rect.streamOperator_constant_pairing_sq_le

#check @SquareIce.CellGrid.Rect.streamOperator_constant_norm_sq_le_meanSq
#print axioms SquareIce.CellGrid.Rect.streamOperator_constant_norm_sq_le_meanSq

#check @SquareIce.CellGrid.Rect.localMinimizer_energy_le_faceMeanSq
#print axioms SquareIce.CellGrid.Rect.localMinimizer_energy_le_faceMeanSq

#check @SquareIce.CellGrid.Rect.localMinimizer_primal_norm_sq_split
#print axioms SquareIce.CellGrid.Rect.localMinimizer_primal_norm_sq_split

#check @SquareIce.CellGrid.Rect.localMinimizer_datum_norm_le_primal
#print axioms SquareIce.CellGrid.Rect.localMinimizer_datum_norm_le_primal

#check @SquareIce.CellGrid.Rect.localPotential_residual_vertexInner_le
#print axioms SquareIce.CellGrid.Rect.localPotential_residual_vertexInner_le

#check @SquareIce.CellGrid.Rect.cellFaceMeanSq_pow_le_mean_even
#print axioms SquareIce.CellGrid.Rect.cellFaceMeanSq_pow_le_mean_even

#check @SquareIce.CellGrid.Rect.localCellEnergy
#print axioms SquareIce.CellGrid.Rect.localCellEnergy

#check @SquareIce.CellGrid.Rect.localCellEnergy_nonneg
#print axioms SquareIce.CellGrid.Rect.localCellEnergy_nonneg

#check @SquareIce.CellGrid.Rect.localCellEnergy_pow_le_faceMoments
#print axioms SquareIce.CellGrid.Rect.localCellEnergy_pow_le_faceMoments

#check @SquareIce.CellGrid.Rect.integral_localCellEnergy_pow_le_of_faceMoments
#print axioms SquareIce.CellGrid.Rect.integral_localCellEnergy_pow_le_of_faceMoments

#print SquareIce.CellGrid.Rect.cellFaceMeanSq
#print SquareIce.CellGrid.Rect.localCellEnergy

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

audit_smx463c85_m2_module SquareIce.Analysis.CellLocalEnergyMoments

namespace SquareIce.CellGrid.Rect

noncomputable section

private def localEnergyAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

example : cellFaceMeanSq localEnergyAuditCell (fun _ => 3) = 9 := by
  norm_num [cellFaceMeanSq, localEnergyAuditCell, area]

end

end SquareIce.CellGrid.Rect
#check @SquareIce.CellGrid.Rect.cellCoarse_le_faceMeanSq
#print axioms SquareIce.CellGrid.Rect.cellCoarse_le_faceMeanSq

#check @SquareIce.CellGrid.Rect.cellCoarse_normalized_le_rough
#print axioms SquareIce.CellGrid.Rect.cellCoarse_normalized_le_rough
