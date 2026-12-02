import SquareIce.Probability.RaySpinkaNativeExteriorCellCovariance
import Lean.Util.CollectAxioms

/-! Complete dynamic declaration and axiom audit for conditional native exterior
covariance. Compiler artifacts without `ConstantInfo` are named explicitly;
failure of `collectAxioms` for such an artifact is also reported distinctly. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.RaySpinka.NativeExteriorCell.Covariance.conditionalCovarianceOnSummary
#print axioms SquareIce.RaySpinka.NativeExteriorCell.Covariance.conditionalCovarianceOnSummary
#check @SquareIce.RaySpinka.NativeExteriorCell.Covariance.conditionalCovarianceOnSummary_of_fibre_constant
#print axioms SquareIce.RaySpinka.NativeExteriorCell.Covariance.conditionalCovarianceOnSummary_of_fibre_constant
#check @SquareIce.RaySpinka.NativeExteriorCell.Covariance.nativeCumulativeCell_conditionalCovariance_eq_and_abs_le
#print axioms SquareIce.RaySpinka.NativeExteriorCell.Covariance.nativeCumulativeCell_conditionalCovariance_eq_and_abs_le
#check @SquareIce.RaySpinka.NativeExteriorCell.Covariance.nativeCumulativeCell_conditionalCovariance_disjoint_signCylinders
#print axioms SquareIce.RaySpinka.NativeExteriorCell.Covariance.nativeCumulativeCell_conditionalCovariance_disjoint_signCylinders

open Lean Elab Command

/-- Audit every name attributed by the compiler to the candidate module. The
source index includes generated declarations and compiler-only artifacts. -/
elab "audit_native_exterior_covariance " mod:ident : command => do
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
    `SquareIce.RaySpinka.NativeExteriorCell.Covariance.conditionalCovarianceOnSummary,
    `SquareIce.RaySpinka.NativeExteriorCell.Covariance.conditionalCovarianceOnSummary_of_fibre_constant,
    `SquareIce.RaySpinka.NativeExteriorCell.Covariance.nativeCumulativeCell_conditionalCovariance_eq_and_abs_le,
    `SquareIce.RaySpinka.NativeExteriorCell.Covariance.nativeCumulativeCell_conditionalCovariance_disjoint_signCylinders
  ]
  unless expected.all declarations.contains do
    throwError "A required native exterior covariance declaration is missing"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut publicGeneratedCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifactCount : Nat := 0
  let mut unavailableAxiomMetadataCount : Nat := 0
  for declaration in declarations do
    let classification := if isPrivate declaration then "private" else "publicGenerated"
    if isPrivate declaration then
      privateCount := privateCount + 1
      unless declaration.toString.startsWith privatePrefix do
        throwError "Noncanonical private declaration: {declaration}"
    else
      publicGeneratedCount := publicGeneratedCount + 1
    logInfo m!"AUDIT_BEGIN module={module} class={classification} name={declaration}"
    match fullEnv.find? declaration with
    | some info =>
        logInfo m!"FULL_SIGNATURE @{declaration} : {info.type}"
        let axioms ← collectAxioms declaration
        unless axioms.all allowed.contains do
          throwError "Forbidden axioms in {declaration}: {axioms.toList}"
        logInfo m!"PRINT_AXIOMS {declaration}: {axioms.toList}"
    | none =>
        artifactCount := artifactCount + 1
        logInfo m!"COMPILER_ARTIFACT_NO_CONSTANT_INFO @{declaration}"
        let axiomResult ← try
          let axioms ← collectAxioms declaration
          pure (some axioms)
        catch _ =>
          pure none
        match axiomResult with
        | some axioms =>
            logInfo m!"COMPILER_ARTIFACT_AXIOMS {declaration}: {axioms.toList}"
        | none =>
            unavailableAxiomMetadataCount := unavailableAxiomMetadataCount + 1
            logInfo m!"COLLECT_AXIOMS_UNAVAILABLE_NO_CONSTANT_INFO @{declaration}"
  logInfo m!"EXTERIOR_COVARIANCE_AUDIT_OK module={module}"
  logInfo m!"declarations={declarations.size} authored={expected.size} publicGenerated={publicGeneratedCount} private={privateCount} compilerArtifacts={artifactCount} unavailableAxiomMetadata={unavailableAxiomMetadataCount}"

audit_native_exterior_covariance SquareIce.Probability.RaySpinkaNativeExteriorCellCovariance
