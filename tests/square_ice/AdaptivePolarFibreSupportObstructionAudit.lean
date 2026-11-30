import SquareIce.TorusLimit.AdaptivePolarFibreSupportObstruction
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"{declaration} does not depend on any axioms"
    else
      logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.flipAuxiliaryEdge
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.mem_flipAuxiliaryEdge_self
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.mem_flipAuxiliaryEdge_of_ne
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.flipAuxiliaryEdge_ne
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.flipAuxiliaryEdge_mem_polarExteriorFibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.flipAuxiliaryEdge_not_mem_support
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.mem_support_of_mem_lift
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.positive_negative_conditioning_ne_fibre_inter_lift
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.contour_scars_history_conditioning_ne_fibre_inter_lift
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.finiteInteriorSquare
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.finiteInteriorSquare_inside
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.finiteFlip_mem_polarExteriorFibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.finiteFlip_not_mem_support
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary.finite_fibre_ne_fibre_inter_lift

audit_module_axioms SquareIce.TorusLimit.AdaptivePolarFibreSupportObstruction
