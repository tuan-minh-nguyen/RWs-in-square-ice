import SquareIce.TorusLimit.PlanarExternalSideCells
import SquareIce.TorusLimit.ExteriorBoundarySeedMeasurability
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom inventory for the
exterior-parent development. Public, generated, canonical-private and
metadata-only entries are retained. Every available declaration receives a
full `@` signature and both kernel and collected axiom reports. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

elab "audit_exterior_parent " mod:ident : command => do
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
  let expectedSeed : Array Name := #[
    `SquareIce.TorusLimit.ExteriorInterfaceSeed,
    `SquareIce.TorusLimit.ExteriorInterfaceSeed.graphAdj,
    `SquareIce.TorusLimit.ExteriorInterfaceSeed.potential_u,
    `SquareIce.TorusLimit.ExteriorInterfaceSeed.potential_z,
    `SquareIce.TorusLimit.ExteriorInterfaceSeed.potential_v,
    `SquareIce.TorusLimit.ExteriorInterfaceSeed.potential_v_ne_zero,
    `SquareIce.TorusLimit.exists_exteriorInterfaceSeed,
    `SquareIce.TorusLimit.exists_exterior_potential_reconstruction,
    `SquareIce.TorusLimit.canonicalExteriorInterfaceSeed,
    `SquareIce.TorusLimit.canonicalExteriorInterfaceSeed_client]
  let expectedMeas : Array Name := #[
    `SquareIce.TorusLimit.zeroConnected_componentForm_congr,
    `SquareIce.TorusLimit.exteriorConnected_representative_iff,
    `SquareIce.TorusLimit.RootedExteriorInterfaceCertificate,
    `SquareIce.TorusLimit.heightLocallyPersistent_rootedExteriorInterfaceCertificate,
    `SquareIce.TorusLimit.measurableSet_rootedExteriorInterfaceCertificate,
    `SquareIce.TorusLimit.rootedExteriorInterfaceCertificate_iff_finite,
    `SquareIce.TorusLimit.measurableSet_rootedExteriorInterfaceCertificate_eq_finiteComponentAt,
    `SquareIce.TorusLimit.rooted_exterior_potential_reconstruction]
  let expectedPlanar : Array Name := #[
    `SquareIce.TorusLimit.exists_oddFace_mem_closedOddDiamond,
    `SquareIce.TorusLimit.eqvGen_oddOpenStep_of_mem_closedOddDiamond,
    `SquareIce.TorusLimit.isClosed_embeddedAgreementEdges,
    `SquareIce.TorusLimit.isOpen_oddComponentCarrier,
    `SquareIce.TorusLimit.disjoint_oddComponentCarriers,
    `SquareIce.TorusLimit.oddComponent_subset_carrier,
    `SquareIce.TorusLimit.mem_complementComponent_iff_toReal_mem_planarComponent]
  let expectedSide : Array Name := #[
    `SquareIce.TorusLimit.sideCenter_mem_of_segment_subset_closure_planarComponent,
    `SquareIce.TorusLimit.not_both_sideCenters_mem_of_mem_planarExternalBoundary,
    `SquareIce.TorusLimit.oddCellCut_of_mem_planarExternalBoundary_northeast,
    `SquareIce.TorusLimit.dualBoundaryAdj_of_mem_planarExternalBoundary_northeast,
    `SquareIce.TorusLimit.mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northeast]
  let expected :=
    if module == `SquareIce.TorusLimit.ExteriorBoundarySeed then expectedSeed
    else if module == `SquareIce.TorusLimit.ExteriorBoundarySeedMeasurability then
      expectedMeas
    else if module == `SquareIce.TorusLimit.PlanarOddComponent then expectedPlanar
    else expectedSide
  unless expected.all indexed.contains do
    throwError "a required exterior-parent declaration is missing from {module}"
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
        logInfo m!"EXTERIOR-PARENT-SIGNATURE|{module}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"EXTERIOR-PARENT-METADATA-ONLY-NO-CONSTANT-INFO|{module}|{visibility}|{name}|signatureUnavailable=true"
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
    logInfo m!"EXTERIOR-PARENT-COLLECT-AXIOMS|{module}|{visibility}|{name}|{axiomReport}"
  logInfo m!"EXTERIOR-PARENT-AUDIT-OK|{module}"
  logInfo m!"EXTERIOR-PARENT-AUDIT-COUNTS|{module}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInformationUnavailable={artifactAxiomFailures}"

audit_exterior_parent SquareIce.TorusLimit.ExteriorBoundarySeed
audit_exterior_parent SquareIce.TorusLimit.ExteriorBoundarySeedMeasurability
audit_exterior_parent SquareIce.TorusLimit.PlanarOddComponent
audit_exterior_parent SquareIce.TorusLimit.PlanarExternalSideCells
