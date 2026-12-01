import SquareIce.Analysis.O3ActualCellCovariancePairClient
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

/-- Dynamically enumerate every declaration indexed to an imported module,
print its fully explicit type, and check its transitive axioms individually. -/
elab "audit_o3_covariance_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let publics := declarations.filter fun name => !name.toString.startsWith "_private."
  let privates := declarations.filter fun name => name.toString.startsWith "_private."
  logInfo m!"MODULE {mod.getId}: {publics.size} public/generated and {privates.size} canonical-private declarations"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let kind := if declaration.toString.startsWith "_private." then
      "CANONICAL_PRIVATE" else "PUBLIC_OR_GENERATED"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"{kind} @{declaration} : {info.type}"
    else if declaration.toString.startsWith "_private." then
      throwError "Canonical-private declaration not discoverable: {declaration}"
    else if let some info := env.find? declaration then
      logInfo m!"INTERNAL_GENERATED @{declaration} : {info.type}"
    else
      throwError "Declaration has no ConstantInfo: {declaration}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"AXIOMS @{declaration}: []"
    else
      logInfo m!"AXIOMS @{declaration}: {axioms.toList} (permitted)"
  logInfo m!"MODULE_COMPLETE {mod.getId}: processed {declarations.size} module-index entries individually"

audit_o3_covariance_module SquareIce.Analysis.O3ActualCellCovariancePair
audit_o3_covariance_module SquareIce.Analysis.O3ActualCellCovariancePairClient

#check @SquareIce.ComponentBandBridge.O3ActualCellCovariancePair.integral_cumulativeCellObservable_centered_mul_comm
#check @SquareIce.ComponentBandBridge.O3ActualCellCovariancePair.abs_integral_cumulativeCellObservable_centered_mul_le
#check @SquareIce.ComponentBandBridge.O3ActualCellCovariancePair.integral_cumulativeCellObservable_centered_mul_sq_le
#check @SquareIce.ComponentBandBridge.O3ActualCellCovariancePair.integral_cumulativeCellObservable_rawCovariance_sq_le
#check @SquareIce.ComponentBandBridge.O3ActualCellCovariancePairClient.native_actualCoarse_rawCovariance_sq_le_variance_mul_variance
#check @SquareIce.ComponentBandBridge.O3ActualCellCovariancePairClient.native_actualCoarse_centeredAtMean_mul_comm

#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovariancePair.integral_cumulativeCellObservable_centered_mul_comm
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovariancePair.abs_integral_cumulativeCellObservable_centered_mul_le
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovariancePair.integral_cumulativeCellObservable_centered_mul_sq_le
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovariancePair.integral_cumulativeCellObservable_rawCovariance_sq_le
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovariancePairClient.native_actualCoarse_rawCovariance_sq_le_variance_mul_variance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovariancePairClient.native_actualCoarse_centeredAtMean_mul_comm
