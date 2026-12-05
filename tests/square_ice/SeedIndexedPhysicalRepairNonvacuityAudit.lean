import SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuityClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic audit of the regression modules.
Every module-index entry is checked, including generated/private entries and
metadata without `ConstantInfo`; there is no declaration allow-list. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

private def auditModule (target : Name) (expected : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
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
      throwError "forbidden axioms for {name}: {axioms.toList}"
    logInfo m!"H-AXIOMS|{name}|{axioms.toList}"
  logInfo m!"H-DYNAMIC-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"

run_cmd auditModule `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity #[
  `SquareIce.ComponentBandBridge.AEActualBandData.PhysicalSameScaleAlternationAt,
  `SquareIce.ComponentBandBridge.AEActualBandData.physicalSameScale_boundarySign_succ,
  `SquareIce.ComponentBandBridge.AEActualBandData.PhysicalSameScaleNormalizedAt,
  `SquareIce.ComponentBandBridge.AEActualBandData.physicalSameScaleNormalizedAt,
  `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.PhysicalDyadicOrderEvent,
  `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.ae_physicalDyadicOrderEvent,
  `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.PhysicalCanonicalDyadicEvent,
  `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.PhysicalCommonPlaneRegressionEvent,
  `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.ae_physicalCommonPlaneRegressionEvent]

run_cmd auditModule `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuityClient #[
  `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.ChargedOrbitClient.ae_chargedOrbit_physicalRepair,
  `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.ChargedOrbitClient.no_chargedOrbit_seedIndexedFamily,
  `SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.ChargedOrbitClient.chargedOrbit_physical_repair_nonvacuous]
