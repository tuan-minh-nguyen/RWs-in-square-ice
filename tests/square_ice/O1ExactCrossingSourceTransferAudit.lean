import SquareIce.Components.O1ExactCrossingSourceTransfer
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic audit of the private candidate
module.  Generated recursors/projections and private helpers are included.
No declaration list is used to restrict the axiom scan. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.O1ExactCrossingSourceTransfer
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.OrderedRectangleCrossings.measure_actualOrderedCrossingZ_le_exact_source,
    `SquareIce.UnpinnedDKKLM.SourceInput,
    `SquareIce.UnpinnedDKKLM.toCrossingArmTails,
    `SquareIce.UnpinnedDKKLM.toCrossingArmTails_K_valid,
    `SquareIce.UnpinnedDKKLM.toCrossingArmTails_Z,
    `SquareIce.UnpinnedDKKLM.orderedCrossingPairTail,
    `SquareIce.UnpinnedDKKLM.exists_uniform_sourceSameScaleCount_momentBound_of_ordered_paths]
  unless expected.all declarations.contains do
    let missing := expected.filter (fun name => !declarations.contains name)
    throwError "required declarations are missing: {missing.toList}"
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
      logInfo m!"O1-D-SIGNATURE|{name}|{info.type}"
    | none =>
      artifacts := artifacts + 1
      logInfo m!"O1-D-METADATA-NO-CONSTANT-INFO|{name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"O1-D-AXIOMS|{name}|{axioms.toList}"
  logInfo m!"O1-D-DYNAMIC-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
