import SquareIce.TorusLimit.DualBoundarySignedCircuitClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom inventory for the ordered
circuit, exact external-boundary locality, and real-object client modules.
Public, generated, canonical-private and metadata-only entries are retained.
Every available declaration receives a full `@` signature and both kernel and
collected axiom reports. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

elab "audit_external_chain " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {module}"
  let expectedCore : Array Name := #[
    `SquareIce.TorusLimit.not_triangle_dualBoundaryGraph,
    `SquareIce.TorusLimit.four_le_length_of_isCycle_dualBoundaryGraph,
    `SquareIce.TorusLimit.agreementDiagonal_of_dualBoundaryAdj_boundedOddComponent,
    `SquareIce.TorusLimit.signedAgreementCircuit_support_of_dualBoundaryCycle,
    `SquareIce.TorusLimit.rootSign_values_of_dualBoundaryCycle,
    `SquareIce.TorusLimit.exists_signedAgreementCircuit_boundedOddComponent]
  let expectedLocality : Array Name := #[
    `SquareIce.TorusLimit.mem_centeredFaceBox_add_one_of_mem_segment_closedBall,
    `SquareIce.TorusLimit.embeddedAgreementEdges_iff_of_agree_on_centeredFaceBox,
    `SquareIce.TorusLimit.planarComponent_eq_of_signedCircuit_of_agree_on_centeredFaceBox,
    `SquareIce.TorusLimit.planarExternalBoundaryEdges_eq_of_signedCircuit_of_agree_on_centeredFaceBox,
    `SquareIce.TorusLimit.CertifiedPlanarExternalBoundary,
    `SquareIce.TorusLimit.heightLocallyPersistent_certifiedPlanarExternalBoundary,
    `SquareIce.TorusLimit.measurableSet_certifiedPlanarExternalBoundary]
  let expectedClient : Array Name := #[
    `SquareIce.TorusLimit.radiusThreeBoundedOddComponent,
    `SquareIce.TorusLimit.radiusThreeOuterCycle_signedAgreementCircuit,
    `SquareIce.TorusLimit.radiusThreeOuterCycle_rootSign,
    `SquareIce.TorusLimit.radiusThreeOuterCycle_signedAgreementCircuit_positive,
    `SquareIce.TorusLimit.radiusThreeOuterCycle_edges_mem_planarExternalBoundary,
    `SquareIce.TorusLimit.radiusThreeOuterCycle_agreementCircuitPolygon_isSimple,
    `SquareIce.TorusLimit.innermost_certifiedPlanarExternalBoundary,
    `SquareIce.TorusLimit.measurableSet_innermost_certifiedPlanarExternalBoundary]
  let expected :=
    if module == `SquareIce.TorusLimit.DualBoundarySignedCircuit then expectedCore
    else if module == `SquareIce.TorusLimit.PlanarExternalBoundaryLocality then expectedLocality
    else expectedClient
  unless expected.all indexed.contains do
    throwError "a required external-boundary declaration is missing from {module}"
  let privatePrefix := "_private." ++ module.toString ++ "."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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
        logInfo m!"EXTERNAL-CHAIN-SIGNATURE|{module}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"EXTERNAL-CHAIN-METADATA-ONLY-NO-CONSTANT-INFO|{module}|{visibility}|{name}|signatureUnavailable=true"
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
    logInfo m!"EXTERNAL-CHAIN-COLLECT-AXIOMS|{module}|{visibility}|{name}|{axiomReport}"
  logInfo m!"EXTERNAL-CHAIN-AUDIT-OK|{module}"
  logInfo m!"EXTERNAL-CHAIN-AUDIT-COUNTS|{module}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInformationUnavailable={artifactAxiomFailures}"

audit_external_chain SquareIce.TorusLimit.DualBoundarySignedCircuit
audit_external_chain SquareIce.TorusLimit.PlanarExternalBoundaryLocality
audit_external_chain SquareIce.TorusLimit.DualBoundarySignedCircuitClient
