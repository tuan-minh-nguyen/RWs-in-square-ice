import SquareIce.TorusLimit.CanonicalSeedIndexedNestingObstructionClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete dynamic module-index audit.  Every compiler-attributed entry,
including generated/private and metadata-only entries, is retained.  Full
signatures and recursive `Lean.collectAxioms` results are emitted where the
environment has `ConstantInfo`; metadata entries are never given invented
signatures. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.CanonicalSeedIndexedNestingObstruction, #[
      `SquareIce.ComponentBandBridge.AEActualBandData.index_eq_of_same_component_of_DKKLMInput,
      `SquareIce.ComponentBandBridge.AEActualBandData.member_eq_seed_of_DKKLMInput,
      `SquareIce.ComponentBandBridge.AEActualBandData.complementComponent_eq_singleton_of_DKKLMInput,
      `SquareIce.ComponentBandBridge.AEActualBandData.ae_complementComponent_eq_singleton_of_DKKLMFullPlaneInterface,
      `SquareIce.ComponentBandBridge.AEActualBandData.not_DKKLMFullPlaneInterface_of_positive_secondPoint]),
    (`SquareIce.TorusLimit.CanonicalSeedIndexedNestingObstructionClient, #[
      `SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient.orbitDyadicBand,
      `SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient.orbitDyadicBand_seedComplete,
      `SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient.orbitCanonicalExternalBoundaries,
      `SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient.outer_mem_component_of_mem_defectCylinder,
      `SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient.no_orbit_DKKLMFullPlaneInterface,
      `SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient.no_orbit_canonical_DKKLMFullPlaneInterface,
      `SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient.no_orbit_DKKLMFullPlaneInterface_family])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut signatures : Nat := 0
    let mut artifactAxiomInfoUnavailable : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "private" else "publicGenerated"
      match fullEnv.find? name with
      | some info =>
        signatures := signatures + 1
        logInfo m!"SEEDNEST-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"SEEDNEST-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms in {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomInfoUnavailable := artifactAxiomInfoUnavailable + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"SEEDNEST-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"SEEDNEST-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
