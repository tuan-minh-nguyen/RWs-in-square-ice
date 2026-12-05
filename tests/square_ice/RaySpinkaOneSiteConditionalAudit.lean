import SquareIce.Probability.RaySpinkaOneSiteConditionalClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed audit of the one-site realization and its
client.  Metadata-only entries are reported and still receive an actual
`collectAxioms` call; an unavailable report is a hard failure. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaOneSiteConditional
  let client := `SquareIce.Probability.RaySpinkaOneSiteConditionalClient
  let sourceRequired : Array Name := #[
    `SquareIce.RaySpinka.OneSiteConditional.finiteColoringCylinder,
    `SquareIce.RaySpinka.OneSiteConditional.OneSiteCompatible,
    `SquareIce.RaySpinka.OneSiteConditional.replaceSourceValue,
    `SquareIce.RaySpinka.OneSiteConditional.extendedColoringLaw_oneSite_joint_eq,
    `SquareIce.RaySpinka.OneSiteConditional.extendedColoringProbability_oneSite_joint_eq,
    `SquareIce.RaySpinka.OneSiteConditional.largeDiamond_oneSite_joint_eq,
    `SquareIce.RaySpinka.OneSiteConditional.oneSite_joint_eq_empty_of_not_compatible,
    `SquareIce.RaySpinka.OneSiteConditional.oneSiteAllowed,
    `SquareIce.RaySpinka.OneSiteConditional.measureReal_outside_eq_sum_oneSite,
    `SquareIce.RaySpinka.OneSiteConditional.measureReal_oneSite_joint_mul_card_of_exchange,
    `SquareIce.RaySpinka.OneSiteConditional.largeDiamond_oneSite_posterior,
    `SquareIce.RaySpinka.OneSiteConditional.HasUniformOneSitePosterior,
    `SquareIce.RaySpinka.OneSiteConditional.largeDiamond_hasUniformOneSitePosterior,
    `SquareIce.RaySpinka.OneSiteConditional.exists_largeDiamondLimit_oneSitePosterior]
  let clientRequired : Array Name := #[
    `SquareIce.RaySpinka.OneSiteConditional.Client.observedNeighbours,
    `SquareIce.RaySpinka.OneSiteConditional.Client.not_mem_observedNeighbours,
    `SquareIce.RaySpinka.OneSiteConditional.Client.mem_observedNeighbours_of_adjacent,
    `SquareIce.RaySpinka.OneSiteConditional.Client.largeDiamond_neighbourhood_oneSite_posterior]
  let targets := #[(source, sourceRequired), (client, clientRequired)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, required) in targets do
    let some index := env.getModuleIdx? target
      | throwError "module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then throwError "module has no attributed entries: {target}"
    unless required.all indexed.contains do
      let missing := required.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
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
          logInfo m!"ONESITE-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
      | none =>
          artifacts := artifacts + 1
          logInfo m!"ONESITE-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable recursive axiom metadata for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "FORBIDDEN AXIOMS|{name}|{axioms.toList}"
      logInfo m!"ONESITE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"ONESITE-AUDIT-OK|{target}"
    logInfo m!"ONESITE-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"ONESITE-AUDIT-OK|source+client"
  logInfo m!"ONESITE-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
