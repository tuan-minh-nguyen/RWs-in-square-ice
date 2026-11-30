import SquareIce.TorusLimit.E8WindowCircuitComparison
import Lean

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
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"{declaration} does not depend on any axioms"
    else
      logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

#check @SquareIce.TorusLimit.DKKLMAuxiliary.exists_gaugeHeight_eq_of_e8_lift
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWinding_windowSplice_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.stateWeight_mul_windowSpliceState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.windowSpliceState_mem_e8OpenBoundaryEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_window_zeroWinding_markov
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_window_zeroWinding_conditional_inter
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_openBoundary_zeroWinding_markov
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_openBoundary_zeroWinding_conditional_inter
#check @SquareIce.TorusLimit.DKKLMAuxiliary.isE8WindowExteriorEvent_zeroWindingEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_openBoundary_exterior_markov
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_openBoundary_exterior_conditional_inter
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8WindowBoundary_iff_homogeneousWindowReveal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.IsHomogeneousOpenReveal.event_iff_of_even
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_apply_preimage
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_window_conditional_eq_e8
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_openBoundary_conditional_eq_e8
#check @SquareIce.TorusLimit.DKKLMAuxiliary.preimage_e8WindowExteriorFibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_openBoundary_exterior_conditional_inter
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_window_decreasing_comparison
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_openBoundary_decreasing_comparison
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_window_negativeOpenFamily_comparison

audit_module_axioms SquareIce.TorusLimit.DKKLMSpinLaw
audit_module_axioms SquareIce.TorusLimit.E8WindowExchange
audit_module_axioms SquareIce.TorusLimit.E8WindowWeight
audit_module_axioms SquareIce.TorusLimit.E8WindowMarkov
audit_module_axioms SquareIce.TorusLimit.E8WindowReveal
audit_module_axioms SquareIce.TorusLimit.E8WindowAssociation
audit_module_axioms SquareIce.TorusLimit.E8WindowCircuitComparison
