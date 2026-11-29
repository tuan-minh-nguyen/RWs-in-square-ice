import SquareIce.TorusLimit.DKKLMPolarMarkov
import SquareIce.TorusLimit.DKKLMTorusIsingFactors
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

#check @SquareIce.TorusLimit.DKKLMAuxiliary.polarBoundaryHeight_of_signedArcs
#check @SquareIce.TorusLimit.DKKLMAuxiliary.stateWeight_mul_polarSplice
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_polar_conditional_fibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_polar_conditional_bothZero
#check @SquareIce.TorusLimit.DKKLMAuxiliary.isingPartition_lattice
#check @SquareIce.TorusLimit.DKKLMAuxiliary.dualIsingWeight_fkg
#check @SquareIce.TorusLimit.DKKLMAuxiliary.dualIsingExpectation_le_of_le
#check @SquareIce.TorusLimit.DKKLMAuxiliary.torusFactorizedEvenSpinWeight_lattice

audit_module_axioms SquareIce.TorusLimit.DKKLMPolarDomain
audit_module_axioms SquareIce.TorusLimit.DKKLMPolarWeight
audit_module_axioms SquareIce.TorusLimit.DKKLMPolarMarkov
audit_module_axioms SquareIce.TorusLimit.DKKLMIsingLattice
audit_module_axioms SquareIce.TorusLimit.DKKLMTorusIsingFactors
