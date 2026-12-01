/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ActualBracketMaximalClient
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_bracket_maximal_module " mod:ident : command => do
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

audit_o2_bracket_maximal_module SquareIce.Analysis.O2ActualBracketMaximal
audit_o2_bracket_maximal_module SquareIce.Analysis.O2ActualBracketMaximalClient

#print axioms SquareIce.Analysis.O2ActualBracketMaximal.submartingale_norm_of_martingale
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integral_sq_partialSups_norm_le_four_of_martingale
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.qfbBackwardInitialSecondMoment
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.qfbBackwardInitialSecondMoment_eq_half
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.qfbBackwardCompletedBracketDensity
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.qfbBackwardCumulativeBracket
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.qfbBackwardCumulativeBracket_zero
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.qfbBackwardCumulativeBracket_succ
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.qfbBackwardCompletedBracketDensity_nonneg
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integrable_qfbBackwardCompletedBracketDensity
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integrable_qfbBackwardCumulativeBracket
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.memLp_qfbBackwardRawProcess
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.condExp_qfbBackwardRawProcess_sq_succ
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integral_qfbBackwardRawProcess_sq_succ
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integral_qfbBackwardRawProcess_sq_eq_cumulativeBracket
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integral_sq_partialSups_qfbBackwardRawProcess_le_four_bracket
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integral_qfbRawCompletedProcess_sq_eq_cumulativeBracket
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integral_sq_partialSups_qfbRawCompletedProcess_le_four_bracket
#print axioms SquareIce.Analysis.O2ActualBracketMaximal.integral_sq_partialSups_qfbStoppedRawProcess_le_four_stoppedBracket
#print axioms SquareIce.Analysis.O2ActualBracketMaximalClient.integral_sq_partialSups_tiledForward_le_four_bracket
#print axioms SquareIce.Analysis.O2ActualBracketMaximalClient.integral_sq_partialSups_tiledBackward_le_four_bracket
