import SquareIce.Probability.OriginalLeftLimitZeroStratum
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.Probability.OriginalLeftLimitZeroStratum.originalBackward_zeroCount_eq_terminal
#check @SquareIce.Probability.OriginalLeftLimitZeroStratum.qfbBackwardResidual_zeroCount_path
#check @SquareIce.Probability.OriginalLeftLimitZeroStratum.qfbOriginalBackwardResidualIntervalMaxSqENN_of_count_zero
#check @SquareIce.Probability.OriginalLeftLimitZeroStratum.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero
#check @SquareIce.Probability.OriginalLeftLimitZeroStratum.measure_rateTwo_realizedCount_zero
#check @SquareIce.Probability.OriginalLeftLimitZeroStratum.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero_exp

/-- Audit the complete module index.  Generated and canonical-private
 declarations are included.  Compiler-index entries without `ConstantInfo`
 are reported explicitly and still passed to `collectAxioms`; they are not
 silently discarded. -/
elab "audit_original_left_limit_zero_stratum " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "Candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "Candidate module has no attributed declarations: {module}"
  let isPrivate := fun name : Name => name.toString.startsWith "_private."
  let privatePrefix := "_private." ++ module.toString ++ "."
  let expected : Array Name := #[
    `SquareIce.Probability.OriginalLeftLimitZeroStratum.originalBackward_zeroCount_eq_terminal,
    `SquareIce.Probability.OriginalLeftLimitZeroStratum.qfbBackwardResidual_zeroCount_path,
    `SquareIce.Probability.OriginalLeftLimitZeroStratum.qfbOriginalBackwardResidualIntervalMaxSqENN_of_count_zero,
    `SquareIce.Probability.OriginalLeftLimitZeroStratum.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero,
    `SquareIce.Probability.OriginalLeftLimitZeroStratum.measure_rateTwo_realizedCount_zero,
    `SquareIce.Probability.OriginalLeftLimitZeroStratum.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero_exp
  ]
  unless expected.all indexed.contains do
    throwError "A required zero-stratum declaration is missing"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifactCount : Nat := 0
  for declaration in indexed do
    if isPrivate declaration then
      privateCount := privateCount + 1
      unless declaration.toString.startsWith privatePrefix do
        throwError "Noncanonical private declaration: {declaration}"
    else
      publicCount := publicCount + 1
    match fullEnv.find? declaration with
    | some info =>
        logInfo m!"FULL_SIGNATURE @{declaration} : {info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
    | none =>
        artifactCount := artifactCount + 1
        logInfo m!"COMPILER_ARTIFACT_NO_CONSTANT_INFO @{declaration}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {declaration}: {axioms.toList}"
    logInfo m!"COLLECT_AXIOMS {declaration}: {axioms.toList}"
  logInfo m!"ZERO_STRATUM_AUDIT_OK module={module}"
  logInfo m!"declarations={indexed.size} publicGenerated={publicCount} private={privateCount} compilerArtifacts={artifactCount}"

audit_original_left_limit_zero_stratum SquareIce.Probability.OriginalLeftLimitZeroStratum
