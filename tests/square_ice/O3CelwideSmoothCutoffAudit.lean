import SquareIce.Analysis.O3CelwideSmoothCutoffClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the smooth scalar-wide
cutoff and its native/corrected-core clients.  Every compiler-attributed
entry is included, including entries without a constant signature. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let N := `SquareIce.Analysis.O3CelwideSmoothCutoff
  let C := `SquareIce.Analysis.O3CelwideSmoothCutoffClient
  let expectedSource : Array Name := #[
    N ++ `paddedAxisPlateauCutoff,
    N ++ `paddedAxisPlateauCutoff_nonneg,
    N ++ `paddedAxisPlateauCutoff_le_one,
    N ++ `abs_paddedAxisPlateauCutoff_succ_sub_le_nat,
    N ++ `abs_paddedAxisPlateauCutoff_succ_sub_le,
    N ++ `axisWindowSum,
    N ++ `smoothAxis,
    N ++ `smoothAxis_nonneg,
    N ++ `smoothAxis_le_one,
    N ++ `axisWindowSum_first_difference,
    N ++ `smoothAxis_first_difference,
    N ++ `abs_smoothAxis_succ_sub_le,
    N ++ `axisSecondDifference,
    N ++ `smoothAxis_secondDifference,
    N ++ `abs_smoothAxis_secondDifference_le,
    N ++ `smoothPaddedAxisCutoff,
    N ++ `smoothPaddedAxisCutoff_nonneg,
    N ++ `smoothPaddedAxisCutoff_le_one,
    N ++ `abs_smoothPaddedAxisCutoff_succ_sub_le,
    N ++ `abs_smoothPaddedAxisCutoff_secondDifference_le_precise,
    N ++ `abs_smoothPaddedAxisCutoff_secondDifference_le,
    N ++ `paddedAxisPlateauCutoff_eq_zero_of_near,
    N ++ `paddedAxisPlateauCutoff_eq_one_of_interior,
    N ++ `smoothPaddedAxisCutoff_eq_zero_of_near,
    N ++ `smoothPaddedAxisCutoff_eq_one_of_interior,
    N ++ `smoothPaddedAxisCutoff_eq_zero_of_near_nat,
    N ++ `latticeSmoothCutoff,
    N ++ `latticeSmoothCutoff_nonneg,
    N ++ `latticeSmoothCutoff_le_one,
    N ++ `abs_latticeSmoothCutoff_le_one,
    N ++ `abs_latticeSmoothCutoff_forwardDifference_le,
    N ++ `latticeSecondDifference,
    N ++ `norm_add_three_le,
    N ++ `norm_add_four_le,
    N ++ `spatialSecondDifferenceLp,
    N ++ `cutoffSecondDifferenceLp,
    N ++ `cutoffSecondDifferenceLp_eq_product,
    N ++ `latticeSmoothCutoff_secondDifference_zero_zero,
    N ++ `latticeSmoothCutoff_secondDifference_zero_one,
    N ++ `latticeSmoothCutoff_secondDifference_one_zero,
    N ++ `latticeSmoothCutoff_secondDifference_one_one,
    N ++ `abs_latticeSmoothCutoff_secondDifference_le,
    N ++ `latticeSmoothCutoff_boundary,
    N ++ `latticeSmoothCutoff_far,
    N ++ `latticeSmoothCutoff_eq_one_of_interior]
  let expectedClient : Array Name := #[
    C ++ `smoothNativeTrialF,
    C ++ `smoothNativeTrialJ,
    C ++ `smooth_native_trialPair_admissible,
    C ++ `smoothManuscriptTrialF,
    C ++ `smoothManuscriptTrialJ,
    C ++ `smooth_manuscript_trialPair_admissible,
    C ++ `smooth_native_cutoffForwardGradient_fourth_moment,
    C ++ `norm_smooth_cutoffSecondDifference_comparisonV_le]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Analysis.O3CelwideSmoothCutoff, expectedSource),
    (`SquareIce.Analysis.O3CelwideSmoothCutoffClient, expectedClient)]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"CELSMOOTH-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"CELSMOOTH-COMPILER-METADATA-NO-SIGNATURE|{target}|{visibility}|{name}"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"CELSMOOTH-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"CELSMOOTH-MODULE-OK|{target}"
    logInfo m!"CELSMOOTH-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"CELSMOOTH-AUDIT-OK|two modules"
  logInfo m!"CELSMOOTH-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
