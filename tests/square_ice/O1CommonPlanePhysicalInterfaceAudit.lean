import SquareIce.Components.O1CommonPlanePhysicalInterface
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic audit of the new module.  Every
module-index entry is inspected, including generated/private declarations and
entries without `ConstantInfo`.  No declaration allow-list restricts the
recursive axiom scan. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.O1CommonPlanePhysicalInterface
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane.ae_exact_orderedCrossingFamily,
    `SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane.ae_sourceSameScaleCount_le_sum_actualOrderedCrossingZ,
    `SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane.ae_sourceSameScaleCount_le_sum_of_Z_eq,
    `SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane.aeInterface_of_Z_eq,
    `SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface,
    `SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane.UnpinnedSource.commonLimit_aeInterface,
    `SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane.UnpinnedSource.commonLimit_momentBound]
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
      logInfo m!"H-SIGNATURE|{name}|{info.type}"
    | none =>
      artifacts := artifacts + 1
      logInfo m!"H-METADATA-NO-CONSTANT-INFO|{name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"H-AXIOMS|{name}|{axioms.toList}"
  logInfo m!"H-DYNAMIC-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
