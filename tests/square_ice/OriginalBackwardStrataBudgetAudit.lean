import SquareIce.Probability.OriginalBackwardStrataBudget
import Lean.Util.CollectAxioms

/-! Full dynamic signature and axiom audit of the new native module.
Compiler-index entries without `ConstantInfo` are labelled explicitly and
are still sent to `collectAxioms`; none is silently discarded. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.Probability.OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_exp
#check @SquareIce.Probability.OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_drift
#check @SquareIce.Probability.OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_eq_zeroCount_add_positive
#check @SquareIce.Probability.OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_le_of_positiveCount

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Probability.OriginalBackwardStrataBudget
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.Probability.OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_exp,
    `SquareIce.Probability.OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_drift,
    `SquareIce.Probability.OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_eq_zeroCount_add_positive,
    `SquareIce.Probability.OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_le_of_positiveCount
  ]
  unless expected.all declarations.contains do
    throwError "a required original-backward strata declaration is missing"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  for name in declarations do
    if name.toString.startsWith "_private." then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? name with
    | some info =>
        logInfo m!"ORIGINAL_BACKWARD_STRATA_AUDIT_BEGIN|{target}|{name}"
        logInfo m!"ORIGINAL_BACKWARD_STRATA_AUDIT_SIGNATURE|{target}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"ORIGINAL_BACKWARD_STRATA_AUDIT_INDEX_ONLY_NO_CONSTANT_INFO|{target}|{name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"ORIGINAL_BACKWARD_STRATA_AUDIT_AXIOMS|{target}|{name}|{axioms.toList}"
  logInfo m!"ORIGINAL_BACKWARD_STRATA_AUDIT_DONE|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|indexOnlyWithoutConstantInfo={artifacts}"
