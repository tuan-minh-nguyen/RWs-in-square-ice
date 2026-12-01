import SquareIce.Components.CumulativeChangingCellProtectedComparison
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open SquareIce
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison

#check @cumulativeNormalized_observableCoarse_twoCutoffs_of_cellConstant
#check @integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero
#check @integral_protective_cumulativeInterval_quadraticShear_bounds
#check @SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.integral_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadraticShear
#check @SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.integral_protective_cumulativeNormalized_twoCutoffs_sub_bounds

#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.integral_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadraticShear
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.integral_protective_cumulativeNormalized_twoCutoffs_sub_bounds

#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellGauge.cumulativeNormalized_observableCoarse_twoCutoffs_of_cellConstant
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling.integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment.integral_protective_cumulativeInterval_quadraticShear_bounds

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Components.CumulativeChangingCellProtectedComparison
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicNames := (declarations.filter (fun name => !isCompilerPrivate name)).map
    (fun name => name.toString)
  let privateNames := (declarations.filter isCompilerPrivate).map (fun name => name.toString)
  let expectedPublic := #[
    "SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.integral_protective_cumulativeNormalized_twoCutoffs_sub_bounds",
    "SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.integral_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadraticShear",
    "SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.integral_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadraticShear._proof_1_1",
    "SquareIce.InfiniteVolume.StationaryCellTrial.FiniteRangeMap.pair.eq_1",
    "SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.cumulativeAugmentedFaceField.eq_1"]
  let expectedPrivate := #[
    "_private.SquareIce.Components.CumulativeChangingCellProtectedComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.cumulativeIntervalPhaseValueMap",
    "_private.SquareIce.Components.CumulativeChangingCellProtectedComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.cumulativeIntervalPhaseValueMap._proof_1",
    "_private.SquareIce.Components.CumulativeChangingCellProtectedComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.cumulativeIntervalPhaseValueMap._proof_2",
    "_private.SquareIce.Components.CumulativeChangingCellProtectedComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.cumulativeIntervalPhaseValueMap._proof_3",
    "_private.SquareIce.Components.CumulativeChangingCellProtectedComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.cumulativeIntervalPhaseValueMap.eq_1",
    "_private.SquareIce.Components.CumulativeChangingCellProtectedComparison.0.SquareIce.ComponentBandBridge.CumulativeChangingCellProtectedComparison.integrable_cumulativePhase_gauge_correction"]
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
  logInfo m!"AUDIT_COUNTS declarations={declarations.size} public={publicNames.size} private={privateNames.size}"
