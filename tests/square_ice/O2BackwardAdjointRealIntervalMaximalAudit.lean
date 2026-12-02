/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximalClient
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_backward_interval_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let publics := declarations.filter fun name => !name.toString.startsWith "_private."
  let privates := declarations.filter fun name => name.toString.startsWith "_private."
  if publics.isEmpty then throwError "No public/generated declarations in {mod.getId}"
  logInfo m!"MODULE {mod.getId}: {publics.size} public/generated and {privates.size} private declarations"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let kind := if declaration.toString.startsWith "_private." then "PRIVATE" else "PUBLIC_OR_GENERATED"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"{kind} @{declaration} : {info.type}"
    else if declaration.toString.startsWith "_private." &&
        !declaration.toString.contains ".match_" &&
        !declaration.toString.contains "._redArg" then
      throwError "Private declaration not discoverable with exporting disabled: {declaration}"
    else if let some info := env.find? declaration then
      logInfo m!"INTERNAL_GENERATED @{declaration} : {info.type}"
    else
      logInfo m!"MODULE_INDEX_ONLY @{declaration}: generated compiler entry has no ConstantInfo"
    if (env.find? declaration).isSome then
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
      if axioms.isEmpty then
        logInfo m!"AXIOMS @{declaration}: []"
      else
        logInfo m!"AXIOMS @{declaration}: {axioms.toList} (permitted)"
  logInfo m!"MODULE_COMPLETE {mod.getId}: processed {declarations.size} module-index entries individually"

audit_o2_backward_interval_module SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
audit_o2_backward_interval_module SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximalClient

#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardRawInnovation_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardRawProcess_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardInitialSecondMoment_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardCompletedBracketDensity_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardCumulativeBracket_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardTerminalBracket
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardTerminalBracket_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardUnfinishedDrift
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbBackwardUnfinishedDrift_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbAdjointResidual_eq_backwardRaw_sub_unfinishedDrift
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.continuousWithinAt_qfbAdjointResidual_Ioi
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbAdjointResidualIntervalMaxSqENN
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbAdjointResidualIntervalMaxSqENN_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbAdjointResidualIntervalMaxSq
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbAdjointResidualIntervalMaxSq_eq_reverse
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.qfbAdjointResidualIntervalMaxSq_eq_iSup
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.measurable_qfbAdjointResidualIntervalMaxSqENN
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.measurable_qfbAdjointResidualIntervalMaxSq
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.integrable_and_integral_qfbAdjointResidualIntervalMaxSq_le
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal.lintegral_qfbAdjointResidualIntervalMaxSqENN_le
#print axioms SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximalClient.integrable_and_integral_tiledAdjointResidualIntervalMaxSq_le
