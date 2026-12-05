import SquareIce.Probability.RaySpinkaQuadReflectedAlternatingClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed signature and recursive axiom census for the
four-source production and client modules. Metadata-only entries receive an
actual `collectAxioms` attempt; failure is rejected rather than hidden. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaQuadReflectedAlternatingLaw
  let client := `SquareIce.Probability.RaySpinkaQuadReflectedAlternatingClient
  let sourceRequired : Array Name := #[
    `SquareIce.RaySpinka.QuadReflectedAlternating.quadReflectedHeight_oneLipschitz,
    `SquareIce.RaySpinka.QuadReflectedAlternating.quadReflectedColoring,
    `SquareIce.RaySpinka.QuadReflectedAlternating.quadSources_injective_fullPeriodBox,
    `SquareIce.RaySpinka.QuadReflectedAlternating.quadReflectedAlternatingLaw,
    `SquareIce.RaySpinka.QuadReflectedAlternating.measurePreserving_nativeColorTranslate_quadReflectedAlternatingLaw,
    `SquareIce.RaySpinka.QuadReflectedAlternating.boxLaw_quadReflectedAlternatingLaw_fullPeriod,
    `SquareIce.RaySpinka.QuadReflectedAlternating.card_quadSources,
    `SquareIce.RaySpinka.QuadReflectedAlternating.card_quadFullPeriodBoxMap_fiber_le_one,
    `SquareIce.RaySpinka.QuadReflectedAlternating.measureMass_quadReflectedAlternatingLaw_fullPeriod_le,
    `SquareIce.RaySpinka.QuadReflectedAlternating.four_mul_log_alternatingSquareCard_le_probabilityEntropy_fullPeriod,
    `SquareIce.RaySpinka.QuadReflectedAlternating.quadEntropyApproximant,
    `SquareIce.RaySpinka.QuadReflectedAlternating.quadEntropyLower_le_probabilityEntropy,
    `SquareIce.RaySpinka.QuadReflectedAlternating.tendsto_quadEntropyLower_ratio,
    `SquareIce.RaySpinka.QuadReflectedAlternating.exists_isMaxEntropyColoringLaw_quadEntropyApproximant_cluster,
    `SquareIce.RaySpinka.QuadReflectedAlternating.exists_isMaxEntropyColoringLaw_and_tendsto_quadEntropyApproximant]
  let clientRequired : Array Name := #[
    `SquareIce.RaySpinka.QuadReflectedAlternating.four_mul_log_alternatingSquareCard_le_boxEntropy_client,
    `SquareIce.RaySpinka.QuadReflectedAlternating.exists_maximal_quadReflected_client,
    `SquareIce.RaySpinka.QuadReflectedAlternating.exists_maximal_quadReflected_limit_client]
  let targets : Array (Name × Array Name) := #[(source, sourceRequired), (client, clientRequired)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"QUAD-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"QUAD-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"QUAD-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"QUAD-AUDIT-OK|{target}"
    logInfo m!"QUAD-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"QUAD-AUDIT-OK|source+client"
  logInfo m!"QUAD-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
