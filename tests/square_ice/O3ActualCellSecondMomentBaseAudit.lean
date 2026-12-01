import SquareIce.Analysis.O3ActualCellSecondMomentBaseClient

/-! Complete dynamic declaration and axiom audit for base centered moments. -/

set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.integral_cumulativeCellObservable_centered_sq_eq_variance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.integral_cumulativeCellObservable_centered_sq_eq_variance

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.integral_cumulativeCellObservable_centered_sq_le_raw
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.integral_cumulativeCellObservable_centered_sq_le_raw

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_rawSecondMoment_explicit_bound
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_rawSecondMoment_explicit_bound

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_centeredSecondMoment_explicit_bound

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_centered_periodicGridAverage_explicit_bound
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_centered_periodicGridAverage_explicit_bound

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBaseClient.native_actualCoarse_centeredAtMean_explicit_bound
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBaseClient.native_actualCoarse_centeredAtMean_explicit_bound

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O3ActualCellSecondMomentBase,
    `SquareIce.Analysis.O3ActualCellSecondMomentBaseClient
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let publicNames : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.integral_cumulativeCellObservable_centered_sq_eq_variance,
    `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.integral_cumulativeCellObservable_centered_sq_le_raw,
    `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_rawSecondMoment_explicit_bound,
    `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_centeredSecondMoment_explicit_bound,
    `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase.exists_nativeActualCoarse_centered_periodicGridAverage_explicit_bound,
    `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBaseClient.native_actualCoarse_centeredAtMean_explicit_bound
  ]
  for target in targets do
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
