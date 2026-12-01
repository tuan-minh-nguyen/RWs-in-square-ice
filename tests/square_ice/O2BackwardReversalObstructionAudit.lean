/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2BackwardReversalObstructionClient
import Lean

/-! Dynamic full-signature and axiom audit for the backward reversal modules. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

/-- Audit every declaration attributed to a module, including generated and
private declarations. -/
elab "audit_o2_backward_reversal_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    logInfo m!"O2REV_BEGIN {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"O2REV_AXIOMS {declaration} {axioms.toList}"
  logInfo m!"O2REV_COUNT {declarations.size} {mod.getId}"

audit_o2_backward_reversal_module SquareIce.Analysis.O2BackwardReversalObstruction
audit_o2_backward_reversal_module SquareIce.Analysis.O2BackwardReversalObstructionClient

#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.subordinatedPath
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.subordinatedPath
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naiveFirstJumpValueReversal
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naiveFirstJumpValueReversal
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.leftLimitFirstJumpReversal
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.leftLimitFirstJumpReversal
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.isCadlagPath_subordinatedPath
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.isCadlagPath_subordinatedPath
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naiveFirstJumpValueReversal_zero
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naiveFirstJumpValueReversal_zero
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naiveFirstJumpValueReversal_eq_preJump
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naiveFirstJumpValueReversal_eq_preJump
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.not_continuousWithinAt_naiveFirstJumpValueReversal
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.not_continuousWithinAt_naiveFirstJumpValueReversal
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.not_isCadlagPath_naiveFirstJumpValueReversal
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.not_isCadlagPath_naiveFirstJumpValueReversal
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.continuousWithinAt_leftLimitFirstJumpReversal_zero
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.continuousWithinAt_leftLimitFirstJumpReversal_zero
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.leftLimitFirstJumpReversal_eq_naive_of_ne_zero
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.leftLimitFirstJumpReversal_eq_naive_of_ne_zero

#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.unitJumpClock
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.unitJumpClock
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.singleJumpResidualValue
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.singleJumpResidualValue
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.isCadlagPath_unitResidual
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.isCadlagPath_unitResidual
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naive_unitReversal_zero
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naive_unitReversal_zero
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naive_unitReversal_half
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.naive_unitReversal_half
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.not_isCadlagPath_naive_unitReversal
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.not_isCadlagPath_naive_unitReversal
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.continuousWithinAt_leftLimit_unitReversal_zero
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.continuousWithinAt_leftLimit_unitReversal_zero
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.leftLimit_unitReversal_zero
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.leftLimit_unitReversal_zero
#check @SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.leftLimit_unitReversal_half
#print axioms SquareIce.FullPlaneWalk.O2BackwardReversalObstruction.leftLimit_unitReversal_half
