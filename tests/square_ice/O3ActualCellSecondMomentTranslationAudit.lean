import SquareIce.Analysis.O3ActualCellSecondMomentTranslationClient

/-! Complete dynamic declaration and axiom audit for actual-cell translation. -/

set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_comp_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_comp_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_sq_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_sq_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_mul_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_mul_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_sq_eq_of_period_translate
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_sq_eq_of_period_translate

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_eq_card_mul_of_period_translates
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_eq_card_mul_of_period_translates

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellPeriodicGrid
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellPeriodicGrid

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_periodicGrid
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_periodicGrid

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslationClient.native_actualCoarse_centeredSecondMomentBudget_periodicGrid
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslationClient.native_actualCoarse_centeredSecondMomentBudget_periodicGrid

#check @SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslationClient.native_actualCoarse_centered_periodicGridAverage_sq_le_of_far_covariance
#print axioms SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslationClient.native_actualCoarse_centered_periodicGridAverage_sq_le_of_far_covariance

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O3ActualCellSecondMomentTranslation,
    `SquareIce.Analysis.O3ActualCellSecondMomentTranslationClient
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
          else if name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_translate_of_even ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_comp_translate_of_even ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_translate_of_even ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_sq_translate_of_even ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_mul_translate_of_even ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_translate_of_even ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_sq_eq_of_period_translate ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_eq_card_mul_of_period_translates ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellPeriodicGrid ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.cumulativeCellObservable_centeredSecondMomentBudget_periodicGrid ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation.integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslationClient.native_actualCoarse_centeredSecondMomentBudget_periodicGrid ||
              name == `SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslationClient.native_actualCoarse_centered_periodicGridAverage_sq_le_of_far_covariance then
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
