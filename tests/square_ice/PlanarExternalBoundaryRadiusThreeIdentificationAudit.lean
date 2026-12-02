import SquareIce.TorusLimit.PlanarExternalBoundaryRadiusThreeIdentification
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-- Audit every declaration attributed to the new module. Public, generated,
and canonical-private declarations receive full explicit signatures and both
kernel-printed and collected axiom reports. Module-index entries without
`ConstantInfo` are labelled separately as compiler metadata rather than being
filtered out; `collectAxioms` is attempted for those entries as well. -/
elab "audit_radius_three_identification " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "Candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then throwError "Module has no attributed entries: {module}"
  let expected : Array Name := #[
    `SquareIce.FiniteParentExternalBoundary.radiusThreePlanarComponent,
    `SquareIce.FiniteParentExternalBoundary.radiusThreeOpenAnnulus,
    `SquareIce.FiniteParentExternalBoundary.radiusThreeOpenExterior,
    `SquareIce.FiniteParentExternalBoundary.mem_embeddedAgreementEdges_of_mem_agreementCircuitPolygon_boundary,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_mem_embedded_of_planeL1_eq_two,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_mem_embedded_of_planeL1_eq_four,
    `SquareIce.FiniteParentExternalBoundary.isPreconnected_radiusThreeOpenAnnulus,
    `SquareIce.FiniteParentExternalBoundary.radiusThreeOpenAnnulus_subset_planarComponent,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_planarComponent_eq_openAnnulus,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_mem_closure_planarComponent_of_planeL1_eq_four,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_exterior_subset_compl_filled,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_mem_closure_compl_filled,
    `SquareIce.FiniteParentExternalBoundary.radiusThreeOpenDiamond,
    `SquareIce.FiniteParentExternalBoundary.radiusThreeOpenDiamond_subset_filled,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_planeL1_ge_four_of_mem_closure_compl_filled,
    `SquareIce.FiniteParentExternalBoundary.mem_planarExternalBoundaryEdges_radiusThreeComponent_iff,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_planarExternalBoundaryEdges_eq_outer,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_inner_edge_not_external,
    `SquareIce.FiniteParentExternalBoundary.radiusThree_externalBoundaryCircuit_unique
  ]
  unless expected.all indexed.contains do
    throwError "A required radius-three identification declaration is missing from {module}"
  let privatePrefix := "_private." ++ module.toString ++ "."
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifactCount : Nat := 0
  let mut artifactAxiomFailureCount : Nat := 0
  for declaration in indexed do
    let isPrivate := declaration.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless declaration.toString.startsWith privatePrefix do
        throwError "Noncanonical private declaration: {declaration}"
    else
      publicCount := publicCount + 1
    let visibility := if isPrivate then "private" else "publicGenerated"
    match fullEnv.find? declaration with
    | some info =>
        logInfo m!"RADIUS_THREE_IDENTIFICATION_SIGNATURE|{module}|{visibility}|{declaration}|{info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifactCount := artifactCount + 1
        logInfo m!"RADIUS_THREE_IDENTIFICATION_COMPILER_METADATA_NO_CONSTANT_INFO|{module}|{visibility}|{declaration}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "Forbidden axioms in {declaration}: {axioms.toList}"
      pure m!"{axioms.toList}"
    catch err =>
      if (fullEnv.find? declaration).isSome then
        throwError "collectAxioms failed for declared constant {declaration}: {err.toMessageData}"
      artifactAxiomFailureCount := artifactAxiomFailureCount + 1
      pure m!"UNAVAILABLE_COMPILER_METADATA: {err.toMessageData}"
    logInfo m!"RADIUS_THREE_IDENTIFICATION_COLLECT_AXIOMS|{module}|{visibility}|{declaration}|{axiomReport}"
  logInfo m!"RADIUS_THREE_IDENTIFICATION_AUDIT_OK|{module}"
  logInfo m!"RADIUS_THREE_IDENTIFICATION_AUDIT_COUNTS|total={indexed.size}|publicGenerated={publicCount}|private={privateCount}|compilerMetadata={artifactCount}|compilerMetadataAxiomInfoUnavailable={artifactAxiomFailureCount}"

audit_radius_three_identification SquareIce.TorusLimit.PlanarExternalBoundaryRadiusThreeIdentification
