import SquareIce.Probability.OriginalBackwardStoppedInterval
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete dynamic module-index audit. Generated, private, and metadata-only
entries are enumerated rather than filtered. Available constants receive full
`@` signatures and axiom reports. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let moduleName := `SquareIce.Probability.OriginalBackwardStoppedInterval
  let expected : Array Name := #[
      `SquareIce.Probability.OriginalBackwardStoppedInterval.qfbBackwardStoppedRawProcess,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.qfbBackwardStoppedBracket,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.qfbBackwardStoppedCompletedMaxSq,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.qfbAdjointStoppedCompletedMaxSqENN,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.qfbBackwardStoppedRawProcess_eq_reverse,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.qfbBackwardStoppedBracket_eq_reverse,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.memLp_partialSups_qfbBackwardStoppedRawProcess,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.integral_qfbBackwardStoppedCompletedMaxSq_le_four_terminalBracket,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.lintegral_qfbAdjointStoppedCompletedMaxSqENN_le,
      `SquareIce.Probability.OriginalBackwardStoppedInterval.qfbFiniteCompletedMaxSqENN_le_adjointStopped,
      `SquareIce.Probability.OriginalBackwardStoppedLaw.measurable_uncurry_qfbBackwardRawProcess,
      `SquareIce.Probability.OriginalBackwardStoppedLaw.measurable_firstArrivalAfter_of_nonneg,
      `SquareIce.Probability.OriginalBackwardStoppedLaw.measurable_uncurry_qfbBackwardStoppedRawProcess,
      `SquareIce.Probability.OriginalBackwardStoppedLaw.measurable_uncurry_qfbBackwardStoppedCompletedMaxSqENN,
      `SquareIce.Probability.OriginalBackwardStoppedLaw.measurable_uncurry_qfbAdjointStoppedCompletedMaxSqENN,
      `SquareIce.Probability.OriginalBackwardStoppedLaw.lintegral_originalReversedCompletedMaxSqENN_positive_le_stoppedBracket,
      `SquareIce.Probability.OriginalBackwardRealInterval.qfbOriginalReversedAge_nonneg_and_le,
      `SquareIce.Probability.OriginalBackwardRealInterval.qfbOriginalAdjointClockCellResidual_eq_ageZero_sub,
      `SquareIce.Probability.OriginalBackwardRealInterval.qfbOriginalAdjointClockCellIntervalMaxSqENN_le_completed_add_drift,
      `SquareIce.Probability.OriginalBackwardRealInterval.qfbOriginalBackwardResidualIntervalMaxSqENN_le_sharp_channel,
      `SquareIce.Probability.OriginalBackwardTerminalBudget.integral_qfbForwardResidual_sq_le_terminalBracket,
      `SquareIce.Probability.OriginalBackwardTerminalBudget.integral_qfbAdjointResidual_sq_le_terminalBracket,
      `SquareIce.Probability.OriginalBackwardTerminalBudget.lintegral_qfbAdjointResidual_sq_le_terminalBracket,
      `SquareIce.Probability.OriginalBackwardTerminalBudget.lintegral_originalTerminal_positive_le_stoppedBracket,
      `SquareIce.Probability.OriginalBackwardAnnealedInterval.lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le,
      `SquareIce.Probability.OriginalBackwardAnnealedInterval.lintegral_originalBackwardResidualIntervalMaxSqENN_zeroCount_le,
      `SquareIce.Probability.OriginalBackwardAnnealedInterval.lintegral_originalBackwardResidualIntervalMaxSqENN_le,
      `SquareIce.Probability.OriginalBackwardStoppedIntervalClient.lintegral_tiledOriginalBackwardResidualIntervalMaxSqENN_le]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? moduleName
    | throwError "candidate module is not imported: {moduleName}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no attributed entries: {moduleName}"
  unless expected.all declarations.contains do
    let missing := expected.filter (fun name => !declarations.contains name)
    throwError "required declarations are missing: {missing.toList}"
  let privatePrefix := "_private." ++ moduleName.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut artifactAxiomInfoUnavailable : Nat := 0
  for name in declarations do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    let visibility := if isPrivate then "private" else "publicGenerated"
    match fullEnv.find? name with
    | some info =>
      logInfo m!"STOPPED-FULL-SIGNATURE|module={moduleName}|{visibility}|{name}|{info.type}"
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    | none =>
      artifacts := artifacts + 1
      logInfo m!"STOPPED-METADATA-ONLY-NO-CONSTANT-INFO|module={moduleName}|{visibility}|{name}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "forbidden axioms in {name}: {axioms.toList}"
      pure m!"{axioms.toList}"
    catch err =>
      if (fullEnv.find? name).isSome then
        throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
      artifactAxiomInfoUnavailable := artifactAxiomInfoUnavailable + 1
      pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
    logInfo m!"STOPPED-COLLECT-AXIOMS|module={moduleName}|{visibility}|{name}|{axiomReport}"
  logInfo m!"STOPPED-DYNAMIC-MODULE-AUDIT-OK|module={moduleName}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
