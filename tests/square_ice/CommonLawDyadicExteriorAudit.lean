import SquareIce.TorusLimit.CommonLawDyadicExteriorClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit for the common
full-plane dyadic exterior development. Every generated, private and
metadata-only entry is retained. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.TorusLimit.CommonLawDyadicExterior,
    `SquareIce.TorusLimit.CommonLawDyadicExteriorClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.TorusLimit.CommonLawDyadicExterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.CanonicalExteriorSeedAt),
    (`SquareIce.TorusLimit.CommonLawDyadicExterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.NortheastExternalEdgesAt),
    (`SquareIce.TorusLimit.CommonLawDyadicExterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.DyadicExteriorOrderEvent),
    (`SquareIce.TorusLimit.CommonLawDyadicExterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.CommonDyadicExteriorEvent),
    (`SquareIce.TorusLimit.CommonLawDyadicExterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.CommonDyadicExteriorRealization),
    (`SquareIce.TorusLimit.CommonLawDyadicExterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.commonLimit_nativeRealization_commonDyadicExterior),
    (`SquareIce.TorusLimit.CommonLawDyadicExteriorClient,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.Client.ae_canonicalExterior_and_dyadic_zero_order_of_realization),
    (`SquareIce.TorusLimit.CommonLawDyadicExteriorClient,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.Client.measurableRadius_and_tail_of_realization),
    (`SquareIce.TorusLimit.CommonLawDyadicExteriorClient,
      `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior.Client.commonLimit_east_fullPlane_exterior_and_measurableRadius)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut unavailableAll : Nat := 0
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
    let mut artifactAxiomFailures : Nat := 0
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
        logInfo m!"DYADIC-EXTERIOR-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"DYADIC-EXTERIOR-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomFailures := artifactAxiomFailures + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"DYADIC-EXTERIOR-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"DYADIC-EXTERIOR-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"DYADIC-EXTERIOR-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
