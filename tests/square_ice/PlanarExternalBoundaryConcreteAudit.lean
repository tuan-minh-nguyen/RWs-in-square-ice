import SquareIce.TorusLimit.PlanarExternalBoundaryConcrete
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.FiniteParentExternalBoundary.innermostComplementComponent_eq
#check @SquareIce.FiniteParentExternalBoundary.mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff_dualBoundaryAdj
#check @SquareIce.FiniteParentExternalBoundary.innermost_jordan_eq_openDiamond
#check @SquareIce.FiniteParentExternalBoundary.innermost_planarComponent_eq_jordan
#check @SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_dualBoundary
#check @SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_graphEdges

#print axioms SquareIce.FiniteParentExternalBoundary.innermostComplementComponent_eq
#print axioms SquareIce.FiniteParentExternalBoundary.mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff_dualBoundaryAdj
#print axioms SquareIce.FiniteParentExternalBoundary.innermost_jordan_eq_openDiamond
#print axioms SquareIce.FiniteParentExternalBoundary.innermost_planarComponent_eq_jordan
#print axioms SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_dualBoundary
#print axioms SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_graphEdges

open Lean Elab Command

/-- Full module-index audit of the recovered concrete Jordan identification.
Compiler artifacts without ConstantInfo are labelled, not mistaken for
mathematical missing declarations or suppressed. -/
elab "audit_concrete_external_boundary " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "Candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {module}"
  let isPrivate := fun name : Name => name.toString.startsWith "_private."
  let privatePrefix := "_private." ++ module.toString ++ "."
  let expected : Array Name := #[
    `SquareIce.FiniteParentExternalBoundary.innermostComplementComponent_eq,
    `SquareIce.FiniteParentExternalBoundary.mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff_dualBoundaryAdj,
    `SquareIce.FiniteParentExternalBoundary.innermost_jordan_eq_openDiamond,
    `SquareIce.FiniteParentExternalBoundary.innermost_planarComponent_eq_jordan,
    `SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_dualBoundary,
    `SquareIce.FiniteParentExternalBoundary.innermost_planarExternalBoundaryEdges_eq_graphEdges
  ]
  unless expected.all declarations.contains do
    throwError "A required concrete external-boundary theorem is missing"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifactCount : Nat := 0
  for declaration in declarations do
    if isPrivate declaration then
      privateCount := privateCount + 1
      unless declaration.toString.startsWith privatePrefix do
        throwError "Noncanonical private declaration: {declaration}"
    else
      publicCount := publicCount + 1
    match fullEnv.find? declaration with
    | some info => logInfo m!"FULL_SIGNATURE @{declaration} : {info.type}"
    | none =>
        artifactCount := artifactCount + 1
        logInfo m!"COMPILER_ARTIFACT_NO_CONSTANT_INFO @{declaration}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {declaration}: {axioms.toList}"
    logInfo m!"PRINT_AXIOMS {declaration}: {axioms.toList}"
  logInfo m!"CONCRETE_BOUNDARY_AUDIT_OK module={module}"
  logInfo m!"declarations={declarations.size} publicGenerated={publicCount} private={privateCount} compilerArtifacts={artifactCount}"

audit_concrete_external_boundary SquareIce.TorusLimit.PlanarExternalBoundaryConcrete
