import SquareIce.TorusLimit.CanonicalActualExternalBoundariesClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed inventory for canonical actual external
boundaries and their source-simple/common-model client.  Public, generated,
private and metadata-only entries are retained and receive axiom checks. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.CanonicalActualExternalBoundaries, #[
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeComponent,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeComponent_potential,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorSeed,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorSeed_external,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorSeed_w_mem_filledComplement,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorSeed_v_mem,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.measurable_nativeExteriorSeed_vertices,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorSeed_potential,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.NativeExteriorInterfaceCertificate,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorInterfaceCertificate_of_finite,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.ae_all_nativeExteriorInterfaceCertificates,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorCycle_isCycle,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorCycle_edges,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorCycle_signed,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.NativeExteriorCircuitCertificate,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorCircuitCertificate_of_finite,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.ae_all_nativeExteriorCircuitCertificates,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.nativeExteriorInterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.mem_nativeExteriorInterior_of_mem_nativeComponent,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.mem_nativeExteriorInterior_of_componentPotential_ne_zero,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalInterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalBoundarySign,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalCircuit,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalInterior_of_finite,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalBoundarySign_of_finite,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalCircuit_of_finite,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalBoundarySign_values,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.signedCanonicalCircuit,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalActualExternalBoundaries,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalInterior_ssubset_of_opposite_sign,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.canonicalDyadicExternalBoundaries,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.ae_all_canonicalDyadicExteriorCircuits]),
    (`SquareIce.TorusLimit.CanonicalActualExternalBoundariesClient, #[
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.Client.canonicalSourceSimpleFiniteGeometry,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.Client.canonical_finiteParentEntry_consecutive,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.Client.canonical_finiteParentEntry_sign_reversal,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.Client.commonLimit_nativeRealization_canonicalDyadicExterior,
      `SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.Client.commonLimit_canonicalDyadicExterior_ae_nativeCertificates])]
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
        logInfo m!"CANONEXT-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"CANONEXT-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"CANONEXT-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"CANONEXT-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
