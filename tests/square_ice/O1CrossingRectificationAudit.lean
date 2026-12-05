import SquareIce.Components.O1CrossingRectification
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/- Compiler-attributed inventory of every declaration introduced in this
module, including private/generated declarations and recursive axiom closure. -/
run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.O1CrossingRectification
  let some index := env.getModuleIdx? target
    | throwError "rectification module is missing its compiler module index"
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "rectification module has no declarations"
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut signatures : Nat := 0
  let mut privateCount : Nat := 0
  for name in declarations do
    if name.toString.startsWith "_private." then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    match fullEnv.find? name with
    | some info =>
      signatures := signatures + 1
      logInfo m!"DYNAMIC-SIGNATURE {name} : {info.type}"
    | none => logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"COLLECT-AXIOMS {name} : {axioms.toList}"
  let required : Array Name := #[
    `SquareIce.O1CrossingWinding.orientedPolygon_boundary,
    `SquareIce.O1CrossingWinding.orientedPolygon_simple,
    `SquareIce.O1CrossingWinding.orientedPolygon_inside,
    `SquareIce.O1CrossingWinding.orient_pathTrace,
    `SquareIce.O1CrossingWinding.exists_innerTrace,
    `SquareIce.O1CrossingWinding.orient_agreementDiagonal,
    `SquareIce.O1CrossingWinding.orient_signedAgreementPath,
    `SquareIce.O1CrossingWinding.signedAgreementPath_orient,
    `SquareIce.O1CrossingWinding.signedAgreementCircuit_orient,
    `SquareIce.O1CrossingWinding.ReturnArc.exists_original_signedCleanReturnPrefix_oriented]
  unless required.all declarations.contains do
    throwError "a required rectification declaration is missing"
  logInfo m!"DYNAMIC-AUDIT-OK module={target}; total={declarations.size}; signatures={signatures}; private={privateCount}; required={required.size}"
