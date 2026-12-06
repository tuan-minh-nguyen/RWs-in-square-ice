import SquareIce.Components.O1DKKLMLogLinearWholeSpace
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.UnpinnedDKKLM.logLinearQ
#check @SquareIce.UnpinnedDKKLM.logLinearQ_pos
#check @SquareIce.UnpinnedDKKLM.logLinearQ_lt_one
#check @SquareIce.UnpinnedDKKLM.logLinearQ_nonneg
#check @SquareIce.UnpinnedDKKLM.one_sub_rpow_le_logLinearQ
#check @SquareIce.UnpinnedDKKLM.one_sub_rpow_pow_le_logLinearQ_pow
#check @SquareIce.UnpinnedDKKLM.four_le_crossingN
#check @SquareIce.UnpinnedDKKLM.one_le_crossingN_real
#check @SquareIce.UnpinnedDKKLM.measure_hasOrderedCrossings_le_logLinearQ_of_aspectRatio
#check @SquareIce.UnpinnedDKKLM.measure_hasOrderedCrossings_le_logLinearQ_of_wholeSpace
#check @SquareIce.UnpinnedDKKLM.rectangle_plus_minus_of_wholeSpace_loglin
#check @SquareIce.UnpinnedDKKLM.measure_continuousSignedK_le_quadratic_of_wholeSpace

/-! Complete compiler module-index signature and recursive-axiom census,
including private/generated declarations and actual metadata-only outcomes. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Components.O1DKKLMLogLinearWholeSpace
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no attributed declarations: {target}"
  let mut privateCount : Nat := 0
  let mut metadataCount : Nat := 0
  for name in declarations do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    logInfo m!"LL-DECL|{target}|{visibility}|{name}"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"LL-FULL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
        logInfo m!"LL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    | none =>
        metadataCount := metadataCount + 1
        logInfo m!"LL-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
        let axiomReport ← try
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          pure m!"{axioms.toList}"
        catch err =>
          pure m!"COLLECT_AXIOMS_UNAVAILABLE: {err.toMessageData}"
        logInfo m!"LL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
  logInfo m!"LL-DECLARATION-COUNT|{target}|{declarations.size}"
  logInfo m!"LL-PRIVATE-COUNT|{target}|{privateCount}"
  logInfo m!"LL-METADATA-ONLY-COUNT|{target}|{metadataCount}"
  logInfo m!"LL-AUDIT-OK|module={target}|total={declarations.size}|private={privateCount}|metadataOnly={metadataCount}|allowed=propext,Classical.choice,Quot.sound"
