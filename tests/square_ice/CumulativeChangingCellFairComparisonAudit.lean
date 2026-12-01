import SquareIce.Components.CumulativeChangingCellFairComparisonClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_protective_quadraticShear_eq_area_inv_sum
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_protective_quadraticShear_eq_area_inv_sum

#check @SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Components.CumulativeChangingCellFairComparison
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let requiredPublic := #[
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_protective_quadraticShear_eq_area_inv_sum,
    `SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let expectedPublic := #[
    "SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairJointProbability",
    "SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairNeZeroM",
    "SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairNeZeroN",
    "SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairOffsetProbability",
    "SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic",
    "SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_protective_quadraticShear_eq_area_inv_sum",
    "SquareIce.ComponentBandBridge.CumulativeFairResidual.augmentedJointCellDataMapOfFiniteRange.eq_1",
    "SquareIce.InfiniteVolume.StationaryCellTrial.FiniteRangeMap.pair.eq_1",
    "SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.cumulativeAugmentedFaceField.eq_1"]
  let expectedPrivate := #[
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairIntervalValueMap",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairIntervalValueMap._proof_1",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairIntervalValueMap._proof_2",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairIntervalValueMap._simp_1",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairIntervalValueMap._simp_2",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairIntervalValueMap._simp_3",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fairIntervalValueMap.eq_1",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fixedIntervalValueMap",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fixedIntervalValueMap._proof_1",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fixedIntervalValueMap._proof_2",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.fixedIntervalValueMap.eq_1",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integrable_fairInterval_mul_coarse",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integrable_fixedInterval_mul_coarse",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.integral_fair_eq_offset_phase",
    "_private.SquareIce.Components.CumulativeChangingCellFairComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison.measurableSet_fairCellConstantBetween"]
  let publicNames := (publicDeclarations.map fun name => name.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString)
  unless publicNames == expectedPublic do
    throwError "Unexpected public/generated declaration inventory: {publicNames}"
  unless privateNames == expectedPrivate do
    throwError "Unexpected private declaration inventory: {privateNames}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    let kind := if isCompilerPrivate declaration then "AUDITED_PRIVATE" else "AUDITED_PUBLIC"
    logInfo m!"{kind} @{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"{kind}_AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"AUDIT_COUNTS declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} private={privateDeclarations.size}"
