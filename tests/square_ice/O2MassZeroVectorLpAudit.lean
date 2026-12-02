import SquareIce.Analysis.O2MassZeroVectorLpClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for both
raw-matrix vector limits and their balanced-plane client.  No public,
generated, private, or metadata-only entry is filtered out. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O2MassZeroVectorLp,
    `SquareIce.Analysis.O2MassZeroVectorLpClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.physicalFaceVector_sub_ae),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.physicalFaceVector_sub_eLpNorm_two_le),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.tendsto_physicalFaceVector_two_of_tendsto),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.memLp_rawFirstCorrectorMatrix_vector),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.memLp_massZeroFirstCorrectorMatrix_vector),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.memLp_rawSecondCorrectorMatrix_vector),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.memLp_massZeroSecondCorrectorMatrix_vector),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.tendsto_rawFirstCorrectorMatrix_vector_eLpNorm),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.exists_Lp_tendsto_rawFirstCorrectorMatrix_vector),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.tendsto_rawSecondCorrectorMatrix_vector_eLpNorm),
    (`SquareIce.Analysis.O2MassZeroVectorLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.exists_Lp_tendsto_rawSecondCorrectorMatrix_vector),
    (`SquareIce.Analysis.O2MassZeroVectorLpClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.Client.balancedPlane_rawCorrectorMatrices_vector_eLpNorm),
    (`SquareIce.Analysis.O2MassZeroVectorLpClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.Client.balancedPlane_rawCorrectorMatrices_vector_four)]
  let fullEnv := env.setExporting false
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
          logInfo m!"VECTOR-LP-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"VECTOR-LP-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"VECTOR-LP-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"VECTOR-LP-MODULE-OK|{target}"
    logInfo m!"VECTOR-LP-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"VECTOR-LP-AUDIT-OK|two modules"
  logInfo m!"VECTOR-LP-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
