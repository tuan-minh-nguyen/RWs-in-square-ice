import SquareIce.TorusLimit.PlanarExternalBoundaryExhaustion
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.FiniteParentExternalBoundary.innermostDualBoundaryAdj_iff
#check @SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_oriented
#check @SquareIce.FiniteParentExternalBoundary.innermostDualBoundaryGraph_isCycles
#check @SquareIce.FiniteParentExternalBoundary.innermostDualBoundary_cycle_exhausts
#check @SquareIce.FiniteParentExternalBoundary.radiusOne_externalBoundaryCircuit_unique

#print axioms SquareIce.FiniteParentExternalBoundary.innermostDualBoundaryAdj_iff
#print axioms SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_oriented
#print axioms SquareIce.FiniteParentExternalBoundary.innermostDualBoundaryGraph_isCycles
#print axioms SquareIce.FiniteParentExternalBoundary.innermostDualBoundary_cycle_exhausts
#print axioms SquareIce.FiniteParentExternalBoundary.radiusOne_externalBoundaryCircuit_unique

open Lean Elab Command

/-- Audit every declaration attributed to the new module.  Public, generated,
and canonical-private declarations receive full explicit signatures and both
kernel-printed and collected axiom reports.  Module-index entries without
`ConstantInfo` are reported separately as compiler artifacts; they are not
silently dropped, and `collectAxioms` is still attempted for each one. -/
elab "audit_planar_external_boundary_exhaustion " mod:ident : command => do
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
    `SquareIce.FiniteParentExternalBoundary.innermostExternalVertices,
    `SquareIce.FiniteParentExternalBoundary.innermostOrientedExternalEdges,
    `SquareIce.FiniteParentExternalBoundary.mem_innermostExternalVertices_iff_radius,
    `SquareIce.FiniteParentExternalBoundary.dualBoundaryAdj_of_innermost_agreement_radius_two,
    `SquareIce.FiniteParentExternalBoundary.innermostDualBoundaryAdj_iff,
    `SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_oriented,
    `SquareIce.FiniteParentExternalBoundary.innermostDualBoundaryAdj_left_mem,
    `SquareIce.FiniteParentExternalBoundary.innermostDualBoundaryGraph_isCycles,
    `SquareIce.FiniteParentExternalBoundary.innermostExternalVertices_reachable,
    `SquareIce.FiniteParentExternalBoundary.mem_support_of_reachable_of_isCycle,
    `SquareIce.FiniteParentExternalBoundary.innermostDualBoundary_cycle_exhausts,
    `SquareIce.FiniteParentExternalBoundary.radiusOne_externalBoundaryCircuit_unique
  ]
  unless expected.all indexed.contains do
    throwError "A required exhaustion declaration is missing from {module}"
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
        logInfo m!"EXHAUSTION_SIGNATURE|{module}|{visibility}|{declaration}|{info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifactCount := artifactCount + 1
        logInfo m!"EXHAUSTION_COMPILER_ARTIFACT_NO_CONSTANT_INFO|{module}|{visibility}|{declaration}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "Forbidden axioms in {declaration}: {axioms.toList}"
      pure m!"{axioms.toList}"
    catch err =>
      if (fullEnv.find? declaration).isSome then
        throwError "collectAxioms failed for declared constant {declaration}: {err.toMessageData}"
      artifactAxiomFailureCount := artifactAxiomFailureCount + 1
      pure m!"UNAVAILABLE_COMPILER_ARTIFACT: {err.toMessageData}"
    logInfo m!"EXHAUSTION_COLLECT_AXIOMS|{module}|{visibility}|{declaration}|{axiomReport}"
  logInfo m!"EXHAUSTION_AUDIT_OK|{module}"
  logInfo m!"EXHAUSTION_AUDIT_COUNTS|total={indexed.size}|publicGenerated={publicCount}|private={privateCount}|compilerArtifacts={artifactCount}|compilerArtifactAxiomMetadataUnavailable={artifactAxiomFailureCount}"

audit_planar_external_boundary_exhaustion SquareIce.TorusLimit.PlanarExternalBoundaryExhaustion
