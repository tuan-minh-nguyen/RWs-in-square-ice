import SquareIce.Analysis.O3ActualCellCovarianceTranslationClient

/-! Complete dynamic declaration and axiom audit for canonical covariance transport. -/

set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_mul_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_mul_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_canonicalCovariance_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_canonicalCovariance_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_canonicalCovariance_eq_translated_raw_sub_mean_mul
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_canonicalCovariance_eq_translated_raw_sub_mean_mul

#check @SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslationClient.native_actualCoarse_mul_translate_of_even
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslationClient.native_actualCoarse_mul_translate_of_even

#check @SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslationClient.native_actualCoarse_canonicalCovariance_eq_translated_raw_sub_mean_mul
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslationClient.native_actualCoarse_canonicalCovariance_eq_translated_raw_sub_mean_mul

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O3ActualCellCovarianceTranslation,
    `SquareIce.Analysis.O3ActualCellCovarianceTranslationClient
  ]
  let publicNames : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_mul_translate_of_even,
    `SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_canonicalCovariance_translate_of_even,
    `SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation.integral_cumulativeCellObservable_canonicalCovariance_eq_translated_raw_sub_mean_mul,
    `SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslationClient.native_actualCoarse_mul_translate_of_even,
    `SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslationClient.native_actualCoarse_canonicalCovariance_eq_translated_raw_sub_mean_mul
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenPublic : Nat := 0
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
            seenPublic := seenPublic + 1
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
  if seenPublic != publicNames.size then
    throwError m!"public declaration missing or duplicate: seen={seenPublic}, expected={publicNames.size}"
  logInfo m!"AUDIT PASS: public={seenPublic}, allowedAxioms={allowed.toList}"
