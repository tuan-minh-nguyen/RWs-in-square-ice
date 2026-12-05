import SquareIce.Components.O1FlatOrbitSourceObstructionClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic audit of the production and client
modules. Every entry receives a recursive axiom check, including private,
generated and metadata-only entries. Full types are emitted for all entries
with `ConstantInfo`. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let core := `SquareIce.Components.O1FlatOrbitSourceObstruction
  let client := `SquareIce.Components.O1FlatOrbitSourceObstructionClient
  let ns := `SquareIce.FlatOrbitSourceObstruction
  let coreExpected : Array Name := #[
    ns ++ `flatBase,
    ns ++ `normalizedHeight_flatBase,
    ns ++ `sampleEnv,
    ns ++ `sampleEnv_eq_translate,
    ns ++ `sampleHeight,
    ns ++ `normalizedHeight_sampleEnv,
    ns ++ `evenFace_add_iff_right,
    ns ++ `sampleHeight_eq_zero_of_even,
    ns ++ `evenSpin_sampleHeight_of_even,
    ns ++ `not_negative_signedAgreementPath_sampleHeight,
    ns ++ `not_continuousNestedCircuit_sampleHeight,
    ns ++ `signedContinuousAgreementEdges_sampleHeight_neg,
    ns ++ `not_continuousAgreementArmEvent_one_sampleHeight,
    ns ++ `continuousAgreementArmPairCount_sampleHeight_eq_zero,
    ns ++ `continuousSignedK_sampleHeight,
    ns ++ `actualContinuousK_sampleEnv,
    ns ++ `not_hasOrderedCrossings_two_mul_sampleHeight,
    ns ++ `not_hasOrderedCrossings_two_mul_sampleEnv,
    ns ++ `orbitUniform,
    ns ++ `orbitUniform_isProbability,
    ns ++ `measurable_sampleEnv,
    ns ++ `orbitMeasure,
    ns ++ `orbitMeasure_isProbability,
    ns ++ `orbitMeasure_map_translate,
    ns ++ `model,
    ns ++ `model_pi,
    ns ++ `ae_one_le_actualContinuousK,
    ns ++ `unpinnedSourceInput_absurd]
  let clientExpected : Array Name := #[
    `SquareIce.FlatOrbitSourceObstruction.Client.no_unpinnedSourceInput,
    `SquareIce.FlatOrbitSourceObstruction.Client.one_le_actualContinuousK_sampleEnv]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for target in #[core, client] do
    let some index := env.getModuleIdx? target
      | throwError "new module is not imported: {target}"
    let expected := if target == core then coreExpected else clientExpected
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "no compiler-attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let sourcePrivatePrefix := "_private.src." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut signatures : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix ||
            name.toString.startsWith sourcePrivatePrefix do
          throwError "unexpected private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      match fullEnv.find? name with
      | some info =>
          signatures := signatures + 1
          logInfo m!"FLAT-SIGNATURE|{target}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in new module: {name}"
          | _ => pure ()
      | none =>
          artifacts := artifacts + 1
          logInfo m!"FLAT-METADATA-NO-CONSTANT-INFO|{target}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom data for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"FLAT-AXIOMS|{target}|{name}|{axioms.toList}"
    logInfo m!"FLAT-DYNAMIC-AUDIT-OK|module={target}|total={indexed.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|expected={expected.size}"
