import SquareIce.Probability.OriginalBackwardReverseFiltrationMaximalClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete dynamic module-index audit. Every declaration attributed to
both new modules is enumerated, including generated/private/metadata-only
entries. Available entries receive a full `@` signature and both printed and
collected axiom reports. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal, #[
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbFiniteCompletedResidualOnPrefix,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbFiniteCompletedMaxSq,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbFiniteCompletedMaxSqENN,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbOriginalReversedCompletedMaxSqENN,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.measurable_qfbFiniteCompletedResidualOnPrefix,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.measurable_qfbFiniteCompletedMaxSq,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.measurable_qfbFiniteCompletedMaxSqENN,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbFiniteCompletedResidualOnPrefix_adjoint,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbFiniteCompletedMaxSq_adjoint,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.memLp_partialSups_qfbBackwardRawProcess,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.lintegral_adjointCompletedMaxSqENN_le,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.lintegral_originalReversedCompletedMaxSqENN_count_succ_le,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.reverseClockPrefix_apply_eq_qfbReversedFiniteHoldingTime,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbFiniteCompletedResidualOnPrefix_eq_reverseCell,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbOriginalBackwardArrivalLeftLimitMaxSq,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal.qfbOriginalBackwardArrivalLeftLimitMaxSq_le_terminal_add_reversed]),
    (`SquareIce.Probability.OriginalBackwardReverseFiltrationMaximalClient, #[
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximalClient.qfbFiniteCompletedResidualOnPrefix_one,
      `SquareIce.Probability.OriginalBackwardReverseFiltrationMaximalClient.lintegral_tiledOriginalReversedCompletedMaxSqENN_count_succ_le])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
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
        logInfo m!"REVERSE-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"REVERSE-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"REVERSE-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"REVERSE-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
