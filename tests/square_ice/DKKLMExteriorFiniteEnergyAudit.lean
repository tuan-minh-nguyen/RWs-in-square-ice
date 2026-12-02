import SquareIce.TorusLimit.DKKLMExteriorFiniteEnergyClient
import SquareIce.TorusLimit.DKKLMBothZeroExteriorFiniteEnergyClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete dynamic module-index audit for the changing-exterior and
both-zero finite-energy modules and their real-object clients. Every entry
attributed to each module is included, including generated/private entries
and metadata-only artifacts. Available declarations receive a full `@`
signature and both printed and collected axiom reports. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.DKKLMExteriorFiniteEnergy, #[
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.exteriorOpenEvent,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.normalizedProjected_measureReal_exteriorOpenEvent,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.pow_card_mul_normalizedProjected_measureReal_exteriorOpenEvent_empty_le,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.pow_card_le_normalizedProjected_exteriorConditionalProbability,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.circuitSquareIndices,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.negativeCircuitExterior,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.negativeFullOpenCircuitEvent,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.exteriorOpenEvent_negativeCircuitExterior_subset,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.inv_le_coupling_of_mem_negativeCircuitExterior,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.pow_card_le_normalizedProjected_negativeCircuitConditionalProbability]),
    (`SquareIce.TorusLimit.DKKLMBothZeroExteriorFiniteEnergy, #[
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.normalizedProjected_toOuterMeasure_event_eq_e8,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.negativeSpinEvent,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.exteriorOpenEvent_univ_empty_eq_negativeSpinEvent,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.isE8WindowInteriorEvent_negativeSpinEvent,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.isE8WindowInteriorEvent_negativeFullOpenCircuitEvent,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.pow_card_le_zeroWinding_negativeCircuitConditionalProbability]),
    (`SquareIce.TorusLimit.DKKLMExteriorFiniteEnergyClient, #[
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.nondegenerate_negativeCircuit_conditional_probability_one_le]),
    (`SquareIce.TorusLimit.DKKLMBothZeroExteriorFiniteEnergyClient, #[
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.finite_inner_circuit_edges_notMem_positiveOuterReveal,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior.protectiveFiniteFibre_negativeCircuit_conditional_probability_one_le])]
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
    let mut artifactAxiomInfoUnavailable : Nat := 0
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
        logInfo m!"EXTERIOR-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"EXTERIOR-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms in {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomInfoUnavailable := artifactAxiomInfoUnavailable + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"EXTERIOR-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"EXTERIOR-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
