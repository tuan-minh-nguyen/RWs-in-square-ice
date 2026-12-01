/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ForwardRealIntervalMaximalClient
import Lean

/-! Full-signature and dynamic axiom audit for the real-interval modules. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_forward_interval_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    logInfo m!"O2INTERVAL_BEGIN {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    logInfo m!"O2INTERVAL_AXIOMS {declaration} {axioms.toList}"
  logInfo m!"O2INTERVAL_COUNT {declarations.size} {mod.getId}"

audit_o2_forward_interval_module_axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal
audit_o2_forward_interval_module_axioms SquareIce.Analysis.O2ForwardRealIntervalMaximalClient

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.continuous_qfbCurrentOccupation_nnreal
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.continuous_qfbCurrentOccupation_nnreal

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.continuousWithinAt_qfbForwardResidual_Ioi
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.continuousWithinAt_qfbForwardResidual_Ioi

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardDyadicTimes
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardDyadicTimes

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardDyadicTimes_nonempty
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardDyadicTimes_nonempty

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardDyadicTimes_mem
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardDyadicTimes_mem

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardDyadicTimes_le
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardDyadicTimes_le

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardResidualIntervalMaxSqENN
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardResidualIntervalMaxSqENN

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.lintegral_qfbForwardResidualIntervalMaxSq_le
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.lintegral_qfbForwardResidualIntervalMaxSq_le

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardResidualIntervalMaxSq
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardResidualIntervalMaxSq

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardResidualIntervalMaxSq_eq_iSup
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.qfbForwardResidualIntervalMaxSq_eq_iSup

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.measurable_qfbForwardResidualIntervalMaxSqENN
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.measurable_qfbForwardResidualIntervalMaxSqENN

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.measurable_qfbForwardResidualIntervalMaxSq
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.measurable_qfbForwardResidualIntervalMaxSq

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximal.integrable_and_integral_qfbForwardResidualIntervalMaxSq_le
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximal.integrable_and_integral_qfbForwardResidualIntervalMaxSq_le

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximalClient.integrable_and_integral_tiledForwardResidualIntervalMaxSq_le_explicit
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximalClient.integrable_and_integral_tiledForwardResidualIntervalMaxSq_le_explicit

#check @SquareIce.Analysis.O2ForwardRealIntervalMaximalClient.integral_tiledForwardResidual_iSup_sq_le_explicit
#print axioms SquareIce.Analysis.O2ForwardRealIntervalMaximalClient.integral_tiledForwardResidual_iSup_sq_le_explicit
