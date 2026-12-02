import SquareIce.Probability.OriginalBackwardPositiveCountReversedCell
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit. Every entry
assigned by the compiler to the candidate module is inspected. Entries without
`ConstantInfo` are labelled explicitly rather than filtered out. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  let expected : Array Name := #[
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.qfbOriginalBackwardReversedCellCountMajorant,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.norm_qfbBackwardResidual_le_count_add_drift,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.norm_qfbOriginalAdjointClockCellResidual_le,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.qfbOriginalAdjointClockCellIntervalMaxSqENN_le_of_count_succ,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.measure_quenched_realizedCount_eq_succ,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.lintegral_qfbOriginalAdjointClockCellIntervalMaxSqENN_count_succ_le,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.qfbOriginalBackwardReversedCellPositiveMajorant,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.tsum_qfbOriginalBackwardReversedCellCountMajorant_mul_weight,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.tsum_ofReal_qfbOriginalBackwardReversedCellCountMajorant_mul_weight,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_positiveCount_le_crude,
    `SquareIce.Probability.OriginalBackwardPositiveCountReversedCell.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_le_crude
  ]
  unless expected.all indexed.contains do
    throwError "a required reversed-cell declaration is missing from {target}"
  let privatePrefix := "_private." ++ target.toString ++ "."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut artifactAxiomFailures : Nat := 0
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
        logInfo m!"REVERSED-CELL-SIGNATURE|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"REVERSED-CELL-COMPILER-METADATA-NO-CONSTANT-INFO|{visibility}|{name}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      pure m!"{axioms.toList}"
    catch err =>
      if (fullEnv.find? name).isSome then
        throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
      artifactAxiomFailures := artifactAxiomFailures + 1
      pure m!"UNAVAILABLE_COMPILER_METADATA: {err.toMessageData}"
    logInfo m!"REVERSED-CELL-COLLECT-AXIOMS|{visibility}|{name}|{axiomReport}"
  logInfo m!"REVERSED-CELL-AUDIT-OK|{target}"
  logInfo m!"REVERSED-CELL-AUDIT-COUNTS|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomFailures}"
