import SquareIce.TorusLimit.DKKLMSignedOpenFiniteEnergyClient
import Lean.Util.CollectAxioms

/-! Full dynamic module-index signature and axiom audit for the finite-energy
base and projected-client modules. Every compiler-attributed declaration is
included, including private and generated entries. Entries without
`ConstantInfo` are labelled explicitly rather than filtered out. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.TorusLimit.DKKLMSignedOpenFiniteEnergy,
    `SquareIce.TorusLimit.DKKLMSignedOpenFiniteEnergyClient]
  let expectedBase : Array Name := #[
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.constantSpinCount_update_false_le,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.coupling_mul_weight_update_false_le,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.allOpen,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.mem_allOpen,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.openWeight,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.allOpen_empty,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.openWeight_empty,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.allOpen_insert,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.coupling_mul_openWeight_le_openWeight_insert,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.prod_coupling_mul_partition_le_openWeight]
  let expectedClient : Array Name := #[
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.jointNegativeOpenFibreMass,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.projectedNegativeOpenFibreMass,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.prod_negativeCoupling_mul_jointMass_zero_le_jointMass,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.prod_negativeCoupling_mul_projectedMass_zero_le_projectedMass,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.prod_negativeCoupling_le_projectedConditionalMass,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.fixedNegativeOpenEvent,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.normalizedProjected_apply_toReal,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.sum_fixedNegativeOpenEvent_indicator,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.normalizedProjected_measureReal_fixedNegativeOpenEvent,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.prod_negativeCoupling_le_normalizedProjectedConditionalProbability,
    `SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected.pow_card_le_normalizedProjectedConditionalProbability_of_coupling_lower]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    let expected := if target == targets[0]! then expectedBase else expectedClient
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
        logInfo m!"FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
      | none =>
        artifacts := artifacts + 1
        logInfo m!"COMPILER-METADATA-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms in {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomInfoUnavailable := artifactAxiomInfoUnavailable + 1
        pure m!"UNAVAILABLE_COMPILER_METADATA: {err.toMessageData}"
      logInfo m!"COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
