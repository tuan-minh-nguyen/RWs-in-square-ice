import SquareIce.Probability.RaySpinkaCor43SourceGeometryClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/- Complete compiler-attributed inventory, explicit signatures when available,
and individual axiom attribution for every entry including private/generated
and metadata-only artifacts. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaCor43SourceGeometry,
    `SquareIce.Probability.RaySpinkaCor43SourceGeometryClient]
  let ns := `SquareIce.RaySpinka.Cor43SourceGeometry
  let clientNs := `SquareIce.RaySpinka.Cor43SourceGeometry.Client
  let required : Array (Name × Name) := #[
    (targets[0]!, ns ++ `DomainData),
    (targets[0]!, ns ++ `testBox),
    (targets[0]!, ns ++ `annulusOuterBox),
    (targets[0]!, ns ++ `loopCountBound),
    (targets[0]!, ns ++ `returnDepth),
    (targets[0]!, ns ++ `observationConstant),
    (targets[0]!, ns ++ `observationBox),
    (targets[0]!, ns ++ `observationConstant_ge_two),
    (targets[0]!, ns ++ `delta_ge_two),
    (targets[0]!, ns ++ `delta_mul_testRadius),
    (targets[0]!, ns ++ `current_contains_testBox),
    (targets[0]!, ns ++ `current_not_contains_annulusOuterBox),
    (targets[0]!, ns ++ `cor43_source_hypotheses),
    (targets[0]!, ns ++ `oldPrime_contains_prescaleBox),
    (targets[0]!, ns ++ `new_exponent_bounds),
    (targets[0]!, ns ++ `current_decrement_le),
    (targets[0]!, ns ++ `observationBox_subset_testBox),
    (targets[0]!, ns ++ `observationBox_subset_newPrime),
    (targets[0]!, ns ++ `observationBox_subset_current),
    (targets[0]!, ns ++ `returnDepth_spec),
    (targets[0]!, ns ++ `probability_sourceDomain_boundedGood_exactZeroFirstInside_uniform_lower),
    (targets[0]!, ns ++ `probability_sourceDomain_returnDepth_exactZeroFirstInside_uniform_lower),
    (targets[0]!, ns ++ `ReturnScaleGate),
    (targets[0]!, ns ++ `HasExactZeroFirstInsideEnclosing),
    (targets[0]!, ns ++ `exists_commonZeroHeightPair_observation_of_exactZeroFirstInsideEnclosing),
    (targets[0]!, ns ++ `GoodScaleCor43History),
    (targets[0]!, ns ++ `BoundedGoodScaleCor43History),
    (targets[0]!, ns ++ `HasExactZeroFirstInsideAtReturnEnclosing),
    (targets[0]!, ns ++ `probability_goodScale_exactZeroAtReturnEnclosing_mul_lower),
    (targets[0]!, ns ++ `probability_boundedGoodScale_exactZeroFirstInsideEnclosing_uniform_lower),
    (targets[0]!, ns ++ `ReturnDyadicGate),
    (targets[0]!, ns ++ `returnScaleGate_observationBox_of_dyadic),
    (targets[0]!, ns ++ `GoodDyadicScaleCor43History),
    (targets[0]!, ns ++ `BoundedGoodDyadicScaleCor43History),
    (targets[0]!, ns ++ `boundedGoodScale_observationBox_of_boundedGoodDyadic),
    (targets[0]!, ns ++ `probability_sourceDomain_observationBox_firstInsideEnclosing_uniform_lower),
    (targets[1]!, clientNs ++ `CommonZeroObservationAgreement),
    (targets[1]!, clientNs ++ `probability_sourceDomain_commonZeroObservationAgreement_uniform_lower),
    (targets[1]!, clientNs ++ `eq_of_mem_commonZeroObservationAgreement)]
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
        logInfo m! "SOURCE43-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m! "SOURCE43-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ← try
        Lean.collectAxioms name
      catch err =>
        throwError "unavailable axiom attribution for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m! "SOURCE43-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m! "SOURCE43-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m! "SOURCE43-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
  logInfo m! "SOURCE43-AUDIT-OK|two modules|complete census and individual axiom attribution"
