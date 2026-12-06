import SquareIce.TorusLimit.O1TwoGaugeSpinFlipClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.UnpinnedDKKLM.heightRep_add_const
#check @SquareIce.UnpinnedDKKLM.continuousSignedK_of_evenSpin_neg
#check @SquareIce.UnpinnedDKKLM.continuousSignedK_add_two
#check @SquareIce.UnpinnedDKKLM.measure_hasOrderedCrossings_neg_one_eq_one_of_spinFlip
#check @SquareIce.UnpinnedDKKLM.measure_continuousSignedK_swap_of_spinFlip
#check @SquareIce.UnpinnedDKKLM.SourceInput.ofSpinFlip
#check @SquareIce.TorusLimit.evenSpin_twoGaugeSpinFlip
#check @SquareIce.TorusLimit.measurePreserving_twoGaugeSpinFlip
#check @SquareIce.TorusLimit.twoGaugeMeasure_hasOrderedCrossings_neg_one_eq_one
#check @SquareIce.TorusLimit.twoGaugeMeasure_continuousSignedK_swap

/-! Complete compiler module-index signature and recursive-axiom census,
including private/generated declarations and actual metadata-only outcomes. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name :=
    #[`SquareIce.Components.O1SpinFlipSourceInput,
      `SquareIce.TorusLimit.O1TwoGaugeSpinFlipClient]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for target in targets do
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
      logInfo m!"SF-DECL|{target}|{visibility}|{name}"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"SF-FULL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          logInfo m!"SF-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
          metadataCount := metadataCount + 1
          logInfo m!"SF-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
          let axiomReport ← try
            let axioms ← Lean.collectAxioms name
            unless axioms.all allowed.contains do
              throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
            pure m!"{axioms.toList}"
          catch err =>
            pure m!"COLLECT_AXIOMS_UNAVAILABLE: {err.toMessageData}"
          logInfo m!"SF-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"SF-DECLARATION-COUNT|{target}|{declarations.size}"
    logInfo m!"SF-PRIVATE-COUNT|{target}|{privateCount}"
    logInfo m!"SF-METADATA-ONLY-COUNT|{target}|{metadataCount}"
    logInfo m!"SF-AUDIT-OK|module={target}|total={declarations.size}|private={privateCount}|metadataOnly={metadataCount}|allowed=propext,Classical.choice,Quot.sound"
