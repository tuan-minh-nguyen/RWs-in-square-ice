import SquareIce.Components.O1SignedReturnPrefix
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Components.O1CrossingWinding,
    `SquareIce.Components.O1CrossingReturnArc,
    `SquareIce.Components.O1SignedReturnPrefix]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allDeclarations : Array Name := #[]
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no declarations: {target}"
    allDeclarations := allDeclarations ++ declarations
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
        logInfo m!"DYNAMIC-SIGNATURE {name} : {info.type}"
      | none =>
        artifacts := artifacts + 1
        logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO {name}"
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError m!"forbidden axioms for {name}: {axioms}"
      logInfo m!"COLLECT-AXIOMS {name} : {axioms.toList}"
    logInfo m!"DYNAMIC-AUDIT-OK module={target}; total={declarations.size}; signatures={signatures}; publicGenerated={publicGenerated}; private={privateCount}; compilerArtifactsWithoutConstantInfo={artifacts}"
  let required : Array Name := #[
    `SquareIce.O1CrossingWinding.exists_high_low_list_of_winding_ne_zero,
    `SquareIce.O1CrossingWinding.exists_returnArc_reaching_farSide,
    `SquareIce.O1CrossingWinding.ReturnArc.signedPath,
    `SquareIce.O1CrossingWinding.ReturnArc.exists_cleanEnd,
    `SquareIce.O1CrossingWinding.CleanReturnPrefix,
    `SquareIce.O1CrossingWinding.ReturnArc.exists_cleanReturnPrefix,
    `SquareIce.O1CrossingWinding.ReturnArc.exists_signedCleanReturnPrefix,
    `SquareIce.O1CrossingWinding.exists_signedCleanReturnPrefix_of_winding]
  unless required.all allDeclarations.contains do
    throwError "a required winding/prefix declaration is missing from the dynamic module indices"
  logInfo m!"REQUIRED-DECLARATIONS-PRESENT count={required.size}; recursive axiom closures restricted to propext/Classical.choice/Quot.sound"
