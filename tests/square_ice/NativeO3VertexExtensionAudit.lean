import SquareIce.InfiniteVolume.NativeO3VertexExtensionClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.localVertexDisplacement
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.localVertexDisplacement

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight_nonneg
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight_nonneg

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.sum_vertexIncidenceWeight
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.sum_vertexIncidenceWeight

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.cellAnchor_at_incidentVertex
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.cellAnchor_at_incidentVertex

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_sq_le
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_sq_le

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedLocalVertexValue
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedLocalVertexValue

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedLocalVertexValue_sq_le
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedLocalVertexValue_sq_le

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_translate
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_translate

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.exists_nativeExtendedBaseDensitySq_bound
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.exists_nativeExtendedBaseDensitySq_bound

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalEnergyDensity
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalEnergyDensity

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalDifferenceDensity
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalDifferenceDensity

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedEnergyDensity_eq_coarse
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedEnergyDensity_eq_coarse

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.mul_integral_augmentedDifferenceDensity_eq_sub
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.mul_integral_augmentedDifferenceDensity_eq_sub

#check @SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedDensity_mean_bounds_of_coarse_rate
#print axioms SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedDensity_mean_bounds_of_coarse_rate

open Lean Elab Command

/- Enumerate the exact imported module, including generated declarations and
foreign-namespace compiler artifacts attributed to it. Every full signature
and recursive axiom set is checked independently. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.InfiniteVolume.NativeO3VertexExtension
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let requiredPublic := #[
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.localVertexDisplacement,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight_nonneg,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.sum_vertexIncidenceWeight,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.cellAnchor_at_incidentVertex,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_sq_le,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedLocalVertexValue,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedLocalVertexValue_sq_le,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_translate,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.exists_nativeExtendedBaseDensitySq_bound,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalEnergyDensity,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalDifferenceDensity,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedEnergyDensity_eq_coarse,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.mul_integral_augmentedDifferenceDensity_eq_sub,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedDensity_mean_bounds_of_coarse_rate]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedPublic := #[
    `SquareIce.CelisoDuality.AEChangingCellResidual.localDifferenceMoment.eq_1,
    `SquareIce.ComponentBandBridge.CumulativeFairResidual.augmentedJointCellDataMapOfFiniteRange.congr_simp,
    `SquareIce.FiniteCell.Response.Grid.celmassF.eq_1,
    `SquareIce.FiniteCell.Response.Grid.celmassR.eq_1,
    `SquareIce.FiniteCell.Response.Grid.celmassX.eq_1,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedDensity_mean_bounds_of_coarse_rate,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_sq_le,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_sq_le._simp_1_1,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_translate,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_translate._abel_1_1,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_translate._abel_1_2,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_translate._abel_1_3,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.augmentedLocalVertexValue_translate._abel_1_4,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalDifferenceDensity,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalEnergyDensity,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.canonicalEnergyDensity._proof_1,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.cellAnchor_at_incidentVertex,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.exists_nativeExtendedBaseDensitySq_bound,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedEnergyDensity_eq_coarse,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedLocalVertexValue,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.integral_augmentedLocalVertexValue_sq_le,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.localVertexDisplacement,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.localVertexDisplacement.eq_1,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.mul_integral_augmentedDifferenceDensity_eq_sub,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.o3NeZeroM,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.o3NeZeroN,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.o3OffsetProbability,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.sum_vertexIncidenceWeight,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.sum_vertexIncidenceWeight._abel_1_2,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.sum_vertexIncidenceWeight._abel_1_3,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight.eq_1,
    `SquareIce.InfiniteVolume.NativeO3VertexExtension.vertexIncidenceWeight_nonneg]
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate := (#[] : Array String)
  unless publicDeclarations == expectedPublic do
    throwError "Unexpected public/generated declaration inventory: {publicDeclarations}"
  unless privateNames == expectedPrivate do
    throwError "Unexpected compiler-private declaration inventory: {privateNames}"
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    let kind := if isCompilerPrivate declaration then "AUDITED_PRIVATE" else "AUDITED_PUBLIC"
    logInfo m!"{kind} @{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"{kind}_AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"AUDIT_COUNTS declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} generated={declarations.size-requiredPublic.size-3} private={privateDeclarations.size}"
