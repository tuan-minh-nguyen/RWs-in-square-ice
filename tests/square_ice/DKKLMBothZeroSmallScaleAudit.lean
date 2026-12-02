import SquareIce.TorusLimit.DKKLMSmallScaleCircuitLawClient
import SquareIce.TorusLimit.DKKLMIntermediateLevelNesting
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed census for all four package modules.
Available declarations get full `@` signatures and printed/collected axiom
reports.  Generated/private entries and metadata-only artifacts stay in the
same inventory; metadata-only artifacts are never hidden as declarations. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.DKKLMIntermediateLevelNesting, #[
      `SquareIce.DKKLMIntermediateLevelGeometry.winding_eq_zero_of_mem_max_second,
      `SquareIce.DKKLMIntermediateLevelGeometry.not_mem_boundedComplementInterior_of_mem_max_second,
      `SquareIce.DKKLMIntermediateLevelGeometry.boundedComplementInterior_nested_of_disjoint,
      `SquareIce.DKKLMIntermediateLevelGeometry.IntermediateLevelCircuitFamily.nested]),
    (`SquareIce.TorusLimit.DKKLMBothZeroSpinLower, #[
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.inv_mul_pow_le_zeroWinding_negativeFullOpenCircuitConditionalProbability,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.inv_mul_pow_mul_zeroWinding_positiveReveal_le_negativeCircuit]),
    (`SquareIce.TorusLimit.DKKLMSmallScaleCircuitLaw, #[
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.spinEvenEndpoints_injective,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.circuitSquareIndices_card_le_two_mul_length_sq,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.negativeFullOpenCircuit_smallScale_subset,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.smallScaleLengthBudget,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.smallScaleCircuitConstant,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.smallScaleCircuitConstant_pos,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.smallScaleCircuitConstant_le_fixedFactor,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.smallScaleCircuitConstant_le_zeroWinding_negativeCircuitConditionalProbability]),
    (`SquareIce.TorusLimit.DKKLMSmallScaleCircuitLawClient, #[
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.smallScaleCircuit_inside_outerDomain,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.smallScaleCircuit_edges_notMem_positiveOuterReveal,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.positiveOuterReveal_zeroWinding_pos,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.protectiveFiniteFibre_smallScaleCircuitConstant_le,
      `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower.protectiveFiniteFibre_smallScaleCircuitConstant_pos])]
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
        logInfo m!"BOTHZERO-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"BOTHZERO-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"BOTHZERO-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"BOTHZERO-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
