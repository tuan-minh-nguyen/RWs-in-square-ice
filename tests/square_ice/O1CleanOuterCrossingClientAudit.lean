import SquareIce.Components.O1CleanOuterCrossingClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Audit every compiler-attributed declaration in the newly elaborated
module, including private and generated declarations. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Components.O1CleanOuterCrossingClient
  let some index := env.getModuleIdx? target
    | throwError "new module is not imported: {target}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "new module has no compiler-attributed declarations"
  let required : Array Name := #[
    `SquareIce.OrderedRectangleCrossings.CleanCrossing,
    `SquareIce.OrderedRectangleCrossings.exists_cleanCrossing_indices,
    `SquareIce.OrderedRectangleCrossings.exists_cleanCrossing_of_ordered_extremes,
    `SquareIce.OrderedRectangleCrossings.exists_cleanCrossing_of_extremes,
    `SquareIce.OrderedRectangleCrossings.exists_cleanCrossing_at_start,
    `SquareIce.TorusLimit.O1PhysicalNesting.physical_common_cleanCrossing,
    `SquareIce.O1CrossingWinding.exists_outer_cleanCrossing_of_cleanReturnPrefix,
    `SquareIce.O1CrossingWinding.exists_outer_cleanCrossing_of_returnArc]
  unless required.all declarations.contains do
    throwError "a required clean-crossing declaration is missing from the dynamic module index"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut signatures : Nat := 0
  for name in declarations do
    if name.toString.startsWith "_private." then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? name with
    | some info =>
      signatures := signatures + 1
      logInfo m!"DYNAMIC-SIGNATURE|{name}|{info.type}"
    | none =>
      artifacts := artifacts + 1
      logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO|{name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms.toList}"
    logInfo m!"COLLECT-AXIOMS|{name}|{axioms.toList}"
  logInfo m!"DYNAMIC-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerArtifactsWithoutConstantInfo={artifacts}"
  logInfo m!"REQUIRED-DECLARATIONS-PRESENT|count={required.size}|recursive axiom closures restricted to propext/Classical.choice/Quot.sound"
