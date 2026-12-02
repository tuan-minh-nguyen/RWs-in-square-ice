import SquareIce.Analysis.O2MassZeroFirstRawMatrixClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit for the first raw
matrix and its intended-model client. Generated, private, and metadata-only
entries are retained and receive individual axiom checks. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O2MassZeroFirstRawMatrix,
    `SquareIce.Analysis.O2MassZeroFirstRawMatrixClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.streamCurrentOneMap),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.streamCurrentOneMap_apply),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.massZeroFirstCorrectorMatrix),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.massZeroFirstCorrectorMatrix_eq_face),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.rawFirstCorrectorMatrix),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.rawFirstCorrectorMatrix_apply),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.rawFirstCorrectorMatrix_eq_phaseFaceMap),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.tendsto_massZeroFirstCorrectorMatrix),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.norm_massZeroFirstCorrectorMatrix_le),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrix,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.phaseFaceTranslate_massZeroFirstCorrectorMatrix),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrixClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.Client.balancedPlane_massZero_rawFirstCorrectorMatrix),
    (`SquareIce.Analysis.O2MassZeroFirstRawMatrixClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.Client.balancedPlane_massZero_bothRawCorrectorMatrices)]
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
          logInfo m!"FIRST-MZERO-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"FIRST-MZERO-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"FIRST-MZERO-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"FIRST-MZERO-MODULE-OK|{target}"
    logInfo m!"FIRST-MZERO-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"FIRST-MZERO-AUDIT-OK|two modules"
  logInfo m!"FIRST-MZERO-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}|compilerMetadataAxiomInfoUnavailable={unavailableAll}"
