import SquareIce
import SquareIce.Probability.RaySpinkaProtectedProcessInputsClient

set_option warningAsError true

/-! Full signatures and transitive axioms for every declaration, including
compiler-generated declarations, in the new ProcessInputs namespace. -/

open Lean Elab Command

#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.mem_protectedNonSuccessEvent_iff
#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.measurableSet_protectedNonSuccessEvent
#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.protectedNonSuccess_condExpKernel_le_one_sub_of_tau_le
#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.protectedStoppedMGFConstant
#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.one_le_protectedStoppedMGFConstant
#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.protectedScaleExitEvent_subset_sum_stoppedDyadicLoss_nat
#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.protectedScaleExitEvent_subset_sum_stoppedDyadicLoss
#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.measureReal_protectedScaleExit_le_exp_mul_pow_of_annulus
#print axioms SquareIce.RaySpinka.ProtectedIteration.ProcessInputs.measureReal_protectedArrowSupportDisagreement_le_power_of_processInputs

#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst
  let selected := names.filter fun n =>
    (`SquareIce.RaySpinka.ProtectedIteration.ProcessInputs).isPrefixOf n
  for n in selected do
    let some ci := env.find? n | continue
    let axioms ← collectAxioms n
    logInfo m!"DECL {n}\nFULL_SIGNATURE_AT {ci.type}\nCOLLECT_AXIOMS {axioms}"
  logInfo m!"DECLARATION_COUNT {selected.length}"
  logInfo "PROTECTED-PROCESS-INPUTS-AUDIT-OK"
