import SquareIce.TorusLimit.PlanarExternalNoncrossingClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed inventory. Every public/generated/private or
metadata entry is retained; available entries receive full `@` signatures and
every entry receives an individual axiom check. Missing attribution is fatal. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.PlanarExternalNoncrossing, #[
      `SquareIce.TorusLimit.PlanarExternalNoncrossing.degree_eq_ncard,
      `SquareIce.TorusLimit.PlanarExternalNoncrossing.exists_isCycle_containing_edge_of_evenDegree,
      `SquareIce.TorusLimit.PlanarExternalNoncrossing.segment_subset_closure_planarComponent_of_dualBoundaryAdj,
      `SquareIce.TorusLimit.PlanarExternalNoncrossing.exists_dualBoundary_cycle_containing_externalEdge,
      `SquareIce.TorusLimit.PlanarExternalNoncrossing.mem_cycle_edges_of_external_of_external_mem,
      `SquareIce.TorusLimit.PlanarExternalNoncrossing.planarExternalBoundaryGraph_isCycles,
      `SquareIce.TorusLimit.PlanarExternalNoncrossing.planarExternalBoundary_reachable,
      `SquareIce.TorusLimit.PlanarExternalNoncrossing.exists_ordered_planarExternalBoundary]),
    (`SquareIce.TorusLimit.PlanarExternalNoncrossingClient, #[
      `SquareIce.FiniteParentExternalBoundary.ExteriorNoncrossingClient.innermost_exists_ordered_planarExternalBoundary_without_cycleInput])]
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
        logInfo m!"NONCROSSING-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"NONCROSSING-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err => throwError "axiom attribution unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms in {name}: {axioms.toList}"
      logInfo m!"NONCROSSING-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axioms.toList}"
    logInfo m!"NONCROSSING-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|axiomInfoUnavailable=0"
