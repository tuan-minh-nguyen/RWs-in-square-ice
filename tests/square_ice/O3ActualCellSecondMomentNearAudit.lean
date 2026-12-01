import SquareIce.Analysis.O3ActualCellSecondMomentNearClient

/-! Complete dynamic declaration and axiom audit for the second-moment client. -/

set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.cumulativeCellObservable_centeredSecondMomentBudget
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.cumulativeCellObservable_centeredSecondMomentBudget

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.cumulativeCellObservable_centeredSecondMomentBudget_nonneg
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.cumulativeCellObservable_centeredSecondMomentBudget_nonneg

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.integral_cumulativeCellObservable_centered_mul_le_secondMomentBudget
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.integral_cumulativeCellObservable_centered_mul_le_secondMomentBudget

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_far_covariance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_far_covariance

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNearClient.native_actualCoarse_centered_gridAverage_sq_le_of_far_covariance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNearClient.native_actualCoarse_centered_gridAverage_sq_le_of_far_covariance

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O3ActualCellSecondMomentNear,
    `SquareIce.Analysis.O3ActualCellSecondMomentNearClient
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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
          else if name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.cumulativeCellObservable_centeredSecondMomentBudget ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.cumulativeCellObservable_centeredSecondMomentBudget_nonneg ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.integral_cumulativeCellObservable_centered_mul_le_secondMomentBudget ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear.integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_far_covariance ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNearClient.native_actualCoarse_centered_gridAverage_sq_le_of_far_covariance then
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
