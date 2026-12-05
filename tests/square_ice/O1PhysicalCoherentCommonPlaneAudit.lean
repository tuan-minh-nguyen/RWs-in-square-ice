import SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic audit. Every module-index entry is
inspected, including generated/private declarations and entries without
`ConstantInfo`; recursive axiom checks are not restricted to the public API. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane.PhysicalSameScaleGeometryAt,
    `SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane.physicalSameScaleGeometryAt,
    `SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane.PhysicalDyadicOrderEvent,
    `SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane.PhysicalCoherentCommonPlaneEvent,
    `SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane.PhysicalCoherentCommonPlaneStatistics,
    `SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane.commonLimit_physicalCoherentCommonPlaneStatistics]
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
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    | none =>
      artifacts := artifacts + 1
      logInfo m!"H-METADATA-NO-CONSTANT-INFO|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms}"
    logInfo m!"H-AXIOMS|{name}|{axioms.toList}"
  logInfo m!"H-DYNAMIC-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
