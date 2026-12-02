import SquareIce.Analysis.SecondFamilyMassZeroScalarStrongClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit for the scaled
scalar source and intended-model client.  Generated, private, and metadata-only
entries are retained. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
    `SquareIce.Analysis.SecondFamilyMassZeroScalarStrongClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.tendsto_convolution_zero_of_spectral),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.tendsto_secondMassiveSymbol1_zero_mass),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.tendsto_secondMassiveSymbol2_zero_mass),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.coefficientTransform_actualSecondKernelOne),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.coefficientTransform_actualSecondKernelTwo),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.tendsto_actualSecondKernelOne_zero_spectral),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.tendsto_actualSecondKernelTwo_zero_spectral),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.tendsto_sqrt_smul_streamCorrectorOne_zero),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrong,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.tendsto_sqrt_smul_streamCorrectorTwo_zero),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.Client.balancedPlane_referenceMass_scaledScalarCorrectors),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.Client.balancedPlane_client_source_nonzero),
    (`SquareIce.Analysis.SecondFamilyMassZeroScalarStrongClient,
      `SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.Client.balancedPlane_massZero_scaledScalarCorrectors)]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut unavailableAll : Nat := 0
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
    let mut artifactAxiomFailures : Nat := 0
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
          logInfo m!"SCALAR-MZERO-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"SCALAR-MZERO-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomFailures := artifactAxiomFailures + 1
        pure m!"UNAVAILABLE_COMPILER_METADATA: {err.toMessageData}"
      logInfo m!"SCALAR-MZERO-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"SCALAR-MZERO-MODULE-OK|{target}"
    logInfo m!"SCALAR-MZERO-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"SCALAR-MZERO-AUDIT-OK|two modules"
  logInfo m!"SCALAR-MZERO-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}|compilerMetadataAxiomInfoUnavailable={unavailableAll}"
