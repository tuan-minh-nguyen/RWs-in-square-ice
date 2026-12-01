/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ForwardRealTimeGridMaximalClient
import Lean

/-! Full-signature and dynamic axiom audit for the private real-grid modules. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_forward_grid_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    logInfo m!"O2GRID_BEGIN {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    logInfo m!"O2GRID_AXIOMS {declaration} {axioms.toList}"
  logInfo m!"O2GRID_COUNT {declarations.size} {mod.getId}"

audit_o2_forward_grid_module_axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal
audit_o2_forward_grid_module_axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximalClient

/- Explicit source declarations, each with a full-@ signature and its own
kernel-computed axiom report. -/
#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardUnfinishedDrift
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardUnfinishedDrift

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardResidual_eq_raw_sub_unfinishedDrift
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardResidual_eq_raw_sub_unfinishedDrift

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardResidualGridMax
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardResidualGridMax

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardUnfinishedGridMax
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardUnfinishedGridMax

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardCountCappedGridMax
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardCountCappedGridMax

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardResidualGridMax_nonneg
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardResidualGridMax_nonneg

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardUnfinishedGridMax_nonneg
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardUnfinishedGridMax_nonneg

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardCountCappedGridMax_nonneg
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardCountCappedGridMax_nonneg

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.firstArrivalAfter_eq_realizedCount_add_one
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.firstArrivalAfter_eq_realizedCount_add_one

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.norm_raw_le_partialSups_stopped
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.norm_raw_le_partialSups_stopped

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardCountCappedGridMax_le
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardCountCappedGridMax_le

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardCountCappedGridMax_sq_le
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardCountCappedGridMax_sq_le

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.measurable_raw_at_realizedCount
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.measurable_raw_at_realizedCount

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.aeStronglyMeasurable_qfbForwardUnfinishedDrift
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.aeStronglyMeasurable_qfbForwardUnfinishedDrift

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.aeStronglyMeasurable_qfbForwardUnfinishedGridMax
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.aeStronglyMeasurable_qfbForwardUnfinishedGridMax

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.measurable_qfbForwardResidualGridMax
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.measurable_qfbForwardResidualGridMax

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.measurable_qfbForwardCountCappedGridMax
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.measurable_qfbForwardCountCappedGridMax

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardUnfinishedGridMax_le
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.qfbForwardUnfinishedGridMax_le

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integrable_qfbForwardUnfinishedGridMax_sq
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integrable_qfbForwardUnfinishedGridMax_sq

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integral_qfbForwardCountCappedGridMax_sq_le
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integral_qfbForwardCountCappedGridMax_sq_le

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.monotone_qfbForwardCountCappedGridMax
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.monotone_qfbForwardCountCappedGridMax

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.iSup_qfbForwardCountCappedGridMax_sq
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.iSup_qfbForwardCountCappedGridMax_sq

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integrable_qfbForwardCountCappedGridMax_sq
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integrable_qfbForwardCountCappedGridMax_sq

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.lintegral_qfbForwardResidualGridMax_sq_le
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.lintegral_qfbForwardResidualGridMax_sq_le

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integrable_and_integral_qfbForwardResidualGridMax_sq_le
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integrable_and_integral_qfbForwardResidualGridMax_sq_le

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integral_qfbForwardResidualGridMax_sq_le_explicit
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximal.integral_qfbForwardResidualGridMax_sq_le_explicit

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximalClient.integral_tiledForwardResidualGridMax_sq_le_explicit
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximalClient.integral_tiledForwardResidualGridMax_sq_le_explicit

#check @SquareIce.Analysis.O2ForwardRealTimeGridMaximalClient.integral_tiledForwardResidual_twoTimeGrid_sq_le_explicit
#print axioms SquareIce.Analysis.O2ForwardRealTimeGridMaximalClient.integral_tiledForwardResidual_twoTimeGrid_sq_le_explicit
