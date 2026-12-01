import SquareIce.Analysis.O3ActualCellCoherentSecondMoment
import Lean.Util.CollectAxioms

/-! Complete dynamic declaration, full-signature, and axiom audit. -/

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_cumulativeOriginalNormalizedValue_even_bound
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_cumulativeOriginalNormalizedValue_even_bound

#check @SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_nativeActualCoarse_rawSecondMoment_explicit_bound
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_nativeActualCoarse_rawSecondMoment_explicit_bound

#check @SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_nativeActualCoarse_centeredSecondMoment_explicit_bound

#check @SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_centeredAtMean_explicit_bound
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_centeredAtMean_explicit_bound

#check @SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_centeredAtMean_periodicGridAverage_explicit_bound_no_far
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_centeredAtMean_periodicGridAverage_explicit_bound_no_far

#check @SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_canonicalMean_leastSquares_explicit_bounds
#print axioms SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_canonicalMean_leastSquares_explicit_bounds

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Analysis.O3ActualCellCoherentSecondMoment
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let publicNames : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_cumulativeOriginalNormalizedValue_even_bound,
    `SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_nativeActualCoarse_rawSecondMoment_explicit_bound,
    `SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_exists_nativeActualCoarse_centeredSecondMoment_explicit_bound,
    `SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_centeredAtMean_explicit_bound,
    `SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_centeredAtMean_periodicGridAverage_explicit_bound_no_far,
    `SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment.coherent_native_actualCoarse_canonicalMean_leastSquares_explicit_bounds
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
