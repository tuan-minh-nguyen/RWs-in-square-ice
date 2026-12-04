import SquareIce.TorusLimit.MeasurableWholeExteriorCycleClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom inventory for the measurable whole
exterior-cycle source and client.  Compiler-attributed public, generated,
canonical-private and metadata-only entries are all retained. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
    `SquareIce.TorusLimit.MeasurableWholeExteriorCycleClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.OrderedWholeExteriorCycle),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.orderedWholeExteriorCycle_iff_certified),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.exists_wholeExteriorCode),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.measurable_selectedWholeExteriorCircuit),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.selected_orderedWholeExteriorCycle),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.measurableCanonicalActualExternalBoundaries),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.measurable_measurableCanonicalActualExternalBoundaries_circuit),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.ae_all_selectedWholeExteriorCycles),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.measurableCanonicalDyadicExternalBoundaries),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycleClient,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.Client.measurable_measurableCanonicalDyadicExternalBoundaries_circuit),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycleClient,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.Client.ae_all_measurableCanonicalDyadicExteriorCycles),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycleClient,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.Client.commonLimit_nativeRealization_measurableDyadicExterior),
    (`SquareIce.TorusLimit.MeasurableWholeExteriorCycleClient,
      `SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.Client.commonLimit_measurableDyadicExterior_ae_wholeCycles)]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration {name} is not attributed to {target}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"MWEC-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"MWEC-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"MWEC-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"MWEC-MODULE-OK|{target}"
    logInfo m!"MWEC-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"MWEC-AUDIT-OK|two modules"
  logInfo m!"MWEC-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
