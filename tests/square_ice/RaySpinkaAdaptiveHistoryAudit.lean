import SquareIce.Probability.RaySpinkaAdaptiveNestedHistoryClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true
set_option maxHeartbeats 1000000

open Lean Elab Command

/-! Complete compiler-attributed source/client inventory. Every available
entry receives a full `@` signature and every entry receives an individual
axiom check, including private, generated and metadata entries. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Probability.RaySpinkaAdaptiveHistoryTransition, #[
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.ExteriorCircuitSelection,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveCircuitSwap_involutive,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveHistoryTransition_fst,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveHistoryTransition_snd,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveHistoryTransition_expect_exteriorSummary_mul,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveHistoryTransition_disagreement_eq_failure,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveStopOrLoop_agreement]),
    (`SquareIce.Probability.RaySpinkaAdaptiveHistoryTransitionClient, #[
      `SquareIce.RaySpinka.AdaptiveHistoryTransitionClient.strictDiamondExteriorSelection,
      `SquareIce.RaySpinka.AdaptiveHistoryTransitionClient.strictDiamondHistoryTransition_fst_client,
      `SquareIce.RaySpinka.AdaptiveHistoryTransitionClient.strictDiamondHistoryTransition_snd_client,
      `SquareIce.RaySpinka.AdaptiveHistoryTransitionClient.strictDiamondHistoryTransition_exterior_factorization_client,
      `SquareIce.RaySpinka.AdaptiveHistoryTransitionClient.strictDiamondHistoryTransition_disagreement_client]),
    (`SquareIce.Probability.RaySpinkaAdaptiveHistoryNonconstantClient, #[
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.candidateSpec,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.nonconstantExteriorSelection,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.translatedPlusColoring,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.translatedMinusColoring,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.branchSelector_nonconstant_realized,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.selected_centre_plus_and_minus,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.nonconstantHistoryTransition_marginals_client,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.nonconstantHistoryTransition_stability_client,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.nonconstantHistoryTransition_disagreement_client]),
    (`SquareIce.Probability.RaySpinkaAdaptiveNestedHistoryTransition, #[
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.PredecessorFibre,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.predecessorKernel_apply,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.predecessorKernel_swap,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.nestedHistoryInput_map_swap,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.nestedHistoryTransition_fst,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.nestedHistoryTransition_snd,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.nestedHistoryTransition_expect_exteriorSummary_mul,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.previousPairLaw_factorization,
      `SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested.subsequentHistoryTransition_law]),
    (`SquareIce.Probability.RaySpinkaAdaptiveNestedHistoryClient, #[
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.nonconstantSubsequentTransition_law_client,
      `SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient.nonconstantSubsequentTransition_disagreement_client])]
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
        logInfo m!"ADAPT-HISTORY-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"ADAPT-HISTORY-METADATA-ONLY|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err => throwError "axiom attribution unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms in {name}: {axioms.toList}"
      logInfo m!"ADAPT-HISTORY-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axioms.toList}"
    logInfo m!"ADAPT-HISTORY-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|axiomInfoUnavailable=0"
