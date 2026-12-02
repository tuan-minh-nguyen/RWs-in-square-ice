/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2OriginalQcurFixedIntervalClient
import Lean

/-! Full-signature and dynamic axiom audit for original fixed-interval qcur. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_original_qcur_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    logInfo m!"O2ORIGINAL_BEGIN {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    logInfo m!"O2ORIGINAL_AXIOMS {declaration} {axioms.toList}"
  logInfo m!"O2ORIGINAL_COUNT {declarations.size} {mod.getId}"

audit_o2_original_qcur_module_axioms SquareIce.Analysis.O2OriginalQcurFixedInterval
audit_o2_original_qcur_module_axioms SquareIce.Analysis.O2OriginalQcurFixedIntervalClient

#print SquareIce.Analysis.O2OriginalQcurFixedInterval.qfbOriginalBackwardResidualIntervalMaxSqENN
#print axioms SquareIce.Analysis.O2OriginalQcurFixedInterval.qfbOriginalBackwardResidualIntervalMaxSqENN
#print SquareIce.Analysis.O2OriginalQcurFixedInterval.qfbOriginalDivergenceCurrentIntervalMaxSqENN
#print axioms SquareIce.Analysis.O2OriginalQcurFixedInterval.qfbOriginalDivergenceCurrentIntervalMaxSqENN
#print SquareIce.Analysis.O2OriginalQcurFixedInterval.qfbOriginalDivergenceCurrentIntervalMaxSqENN_le
#print axioms SquareIce.Analysis.O2OriginalQcurFixedInterval.qfbOriginalDivergenceCurrentIntervalMaxSqENN_le
#print SquareIce.Analysis.O2OriginalQcurFixedInterval.O2OriginalQcurFixedIntervalCompletedBracketL2
#print axioms SquareIce.Analysis.O2OriginalQcurFixedInterval.O2OriginalQcurFixedIntervalCompletedBracketL2
#print SquareIce.Analysis.O2OriginalQcurFixedIntervalClient.qfbOriginalDivergenceCurrentIntervalMaxSqENN_tiled
#print axioms SquareIce.Analysis.O2OriginalQcurFixedIntervalClient.qfbOriginalDivergenceCurrentIntervalMaxSqENN_tiled
#print SquareIce.Analysis.O2OriginalQcurFixedIntervalClient.lintegral_tiledOriginalDivergenceCurrentIntervalMaxSqENN_le_of_originalBackward
#print axioms SquareIce.Analysis.O2OriginalQcurFixedIntervalClient.lintegral_tiledOriginalDivergenceCurrentIntervalMaxSqENN_le_of_originalBackward
