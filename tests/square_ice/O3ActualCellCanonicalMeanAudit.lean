import SquareIce.Analysis.O3ActualCellCanonicalMean

/-! Complete dynamic declaration, full-signature, and axiom audit. -/

set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.cumulativeCellObservableMean
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.cumulativeCellObservableMean

#check @SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_eq_of_period_translate
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_eq_of_period_translate

#check @SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.cumulativeCellObservableMean_periodicGrid
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.cumulativeCellObservableMean_periodicGrid

#check @SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_centered_mul_periodicGrid
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_centered_mul_periodicGrid

#check @SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_raw_far_covariance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_raw_far_covariance

#check @SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.native_actualCoarse_centeredAtMean_periodicGridAverage_of_raw_far_covariance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.native_actualCoarse_centeredAtMean_periodicGridAverage_of_raw_far_covariance

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Analysis.O3ActualCellCanonicalMean
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let publicNames : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.cumulativeCellObservableMean,
    `SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_eq_of_period_translate,
    `SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.cumulativeCellObservableMean_periodicGrid,
    `SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_centered_mul_periodicGrid,
    `SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_raw_far_covariance,
    `SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean.native_actualCoarse_centeredAtMean_periodicGridAverage_of_raw_far_covariance
  ]
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut generatedCount : Nat := 0
  let mut names : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == target then
        names := names.push name
        if Lean.isPrivateName name then
          privateCount := privateCount + 1
        else if publicNames.contains name then
          publicCount := publicCount + 1
        else
          generatedCount := generatedCount + 1
  let sortedNames := names.qsort (fun a b => a.toString < b.toString)
  logInfo m!"MODULE {target}: public={publicCount}, generated={generatedCount}, private={privateCount}, total={sortedNames.size}"
  if publicCount + generatedCount + privateCount != sortedNames.size then
    throwError m!"declaration inventory count mismatch in {target}"
  if publicCount != publicNames.size then
    throwError m!"public declaration inventory mismatch in {target}"
  for name in sortedNames do
    let some info := env.find? name | throwError m!"missing inventoried declaration {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"FULL-@ SIGNATURE {name} : {info.type}"
    if axioms.isEmpty then
      logInfo m!"PRINT AXIOMS {name}: no axioms"
    else
      logInfo m!"PRINT AXIOMS {name}: {axioms.toList}"
