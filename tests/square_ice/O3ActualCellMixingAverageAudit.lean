import SquareIce.Analysis.O3ActualCellMixingAverageClient

/-! Complete dynamic declaration and axiom audit for the new source/client. -/

set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.integral_cumulativeCellObservable_centered_gridAverage_sq_eq
#print axioms SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.integral_cumulativeCellObservable_centered_gridAverage_sq_eq

#check @SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance

#check @SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.exists_cumulativeCellObservable_arrowBox
#print axioms SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.exists_cumulativeCellObservable_arrowBox

#check @SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.exists_cumulativeCellObservable_centered_mul_arrowBox
#print axioms SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.exists_cumulativeCellObservable_centered_mul_arrowBox

#check @SquareIce.ComponentBandBridge.O3ActualCellMixingAverageClient.native_actualCoarse_centered_gridAverage_sq_le_of_covariance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellMixingAverageClient.native_actualCoarse_centered_gridAverage_sq_le_of_covariance

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O3ActualCellMixingAverage,
    `SquareIce.Analysis.O3ActualCellMixingAverageClient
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
          else if name == `SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.integral_cumulativeCellObservable_centered_gridAverage_sq_eq ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.exists_cumulativeCellObservable_arrowBox ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellMixingAverage.exists_cumulativeCellObservable_centered_mul_arrowBox ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellMixingAverageClient.native_actualCoarse_centered_gridAverage_sq_le_of_covariance then
            publicCount := publicCount + 1
          else
            generatedCount := generatedCount + 1
    let sortedNames := names.qsort (fun a b => a.toString < b.toString)
    logInfo m!"MODULE {target}: public={publicCount}, generated={generatedCount}, private={privateCount}, total={sortedNames.size}"
    unless privateCount == 0 do
      throwError m!"unexpected private declarations in {target}: {privateCount}"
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
