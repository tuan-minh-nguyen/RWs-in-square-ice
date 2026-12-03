import SquareIce.Probability.RaySpinkaCor43GenuineProbabilityClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/- Complete compiler-attributed signature and individual-axiom audit. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaCor43GenuineProbability,
    `SquareIce.Probability.RaySpinkaCor43GenuineProbabilityClient]
  let ns := `SquareIce.RaySpinka.Cor43GenuineProbability
  let clientNs := `SquareIce.RaySpinka.Cor43GenuineProbability.Client
  let required : Array (Name × Name) := #[
    (targets[0]!, ns ++ `extendSignVector),
    (targets[0]!, ns ++ `extendSignVector_of_lt),
    (targets[0]!, ns ++ `survivingUniformLaw_history_mul_signCylinder),
    (targets[0]!, ns ++ `survivingUniformLaw_history_mul_walkReturn),
    (targets[0]!, ns ++ `survivingUniformLaw_history_mul_prefixSignCylinder),
    (targets[0]!, ns ++ `survivingUniformLaw_history_mul_prefixWalkReturn),
    (targets[0]!, ns ++ `GoodCor43History),
    (targets[0]!, ns ++ `HasExactZeroFirstInside),
    (targets[0]!, ns ++ `probability_good_exactZeroFirstInside_lower),
    (targets[0]!, ns ++ `probability_good_exactZeroFirstInside_pos),
    (targets[0]!, ns ++ `probability_good_exactZeroFirstInside_uniform_lower),
    (targets[0]!, ns ++ `probability_good_exactZeroFirstInside_mul_lower),
    (targets[0]!, ns ++ `BoundedGoodCor43History),
    (targets[0]!, ns ++ `probability_boundedGood_exactZeroFirstInside_uniform_lower),
    (targets[0]!, ns ++ `probability_boundedGood_exactZeroFirstInside_pos),
    (targets[0]!, ns ++ `essentialZeroModSixCertificate),
    (targets[0]!, ns ++ `essentialZeroModSixCertificate_circuit),
    (targets[0]!, ns ++ `essentialZeroModSixCertificate_enclosed),
    (targets[0]!, ns ++ `essentialZeroAdaptiveState),
    (targets[0]!, ns ++ `commonZeroHeightLoop_essentialZero_of_abs_le),
    (targets[0]!, ns ++ `exists_commonZeroHeightPair_target_of_exactZeroFirstInside),
    (targets[1]!, clientNs ++ `tentHeight),
    (targets[1]!, clientNs ++ `tentHeight_isHeight),
    (targets[1]!, clientNs ++ `tentHeight_on_circuit),
    (targets[1]!, clientNs ++ `reflectedTentHeight),
    (targets[1]!, clientNs ++ `reflectedTentHeight_isHeight),
    (targets[1]!, clientNs ++ `tentOriginDatum),
    (targets[1]!, clientNs ++ `tent_commonZeroSplice_native)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration {name} is not attributed to {target}"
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
        logInfo m! "COR43-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m! "COR43-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ← try
        Lean.collectAxioms name
      catch err =>
        throwError "unavailable axiom attribution for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m! "COR43-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m! "COR43-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m! "COR43-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
  logInfo m! "COR43-AUDIT-OK|two modules|all axiom attributions available"
