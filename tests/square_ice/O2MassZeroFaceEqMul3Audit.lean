import SquareIce.Analysis.O2MassZeroFaceEqMul3Client
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-!
Complete dynamic module-index signature and axiom inventory for all three
new modules.  Public, generated, canonical-private and metadata-only entries
are retained.  Every available declaration receives a full `@` signature and
both kernel-printed and collected axiom reports.
-/

run_cmd do
  let env ← getEnv
  let core := `SquareIce.Analysis.O2MassZeroFaceEqMul3
  let lp := `SquareIce.Analysis.O2MassZeroFaceEqMul3Lp
  let client := `SquareIce.Analysis.O2MassZeroFaceEqMul3Client
  let expectedCore : Array Name := #[
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.faceOfForward,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.faceOfForward_zero,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.faceOfForward_one,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.faceOfForward_two,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.faceOfForward_three,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.faceOfForward_forwardGradient,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.massZeroFaceOne,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.massZeroFaceTwo,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.tendsto_massZeroFaceOne,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.tendsto_massZeroFaceTwo,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.norm_massZeroFaceOne_le,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.norm_massZeroFaceTwo_le,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.phaseFaceTranslate_streamCorrectorOne,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.phaseFaceTranslate_streamCorrectorTwo,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.phaseFaceTranslate_massZeroFaceOne,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.phaseFaceTranslate_massZeroFaceTwo,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.phaseFaceDifference_massZeroFaceOne,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.phaseFaceDifference_massZeroFaceTwo,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.massZeroFaceEqMul3One,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace.massZeroFaceEqMul3Two]
  let expectedLp : Array Name := #[
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.physicalFaceVector,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.physicalFaceVector_apply,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.faceLength_eq_norm_physicalFaceVector,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.memLp_physicalFaceVector_of_rows,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.memLp_faceLength_of_rows,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.memLp_massZeroFaceOne_row,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.memLp_massZeroFaceTwo_row,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.memLp_massZeroFaceOne_length,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.memLp_massZeroFaceTwo_length,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.inputDifference_toLp,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.massZeroFaceEqMul3One_onL2,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.massZeroFaceEqMul3Two_onL2,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.massZeroFaceEqMul3OnePhysical,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp.massZeroFaceEqMul3TwoPhysical]
  let expectedClient : Array Name := #[
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient.clientMass,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient.clientMass_pos,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient.tendsto_clientMass,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient.twoTorus_client_source_nonzero,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient.twoTorus_strong_massZeroFaceOne,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient.twoTorus_massZeroFaceEqMul3One_L4,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient.twoTorus_massZeroFaceEqMul3Two_L4]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for target in #[core, lp, client] do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    let expected := if target == core then expectedCore
      else if target == lp then expectedLp else expectedClient
    unless expected.all indexed.contains do
      throwError "a required mass-zero face declaration is missing from {target}"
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
          logInfo m!"MASSZERO-FACE-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"MASSZERO-FACE-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomFailures := artifactAxiomFailures + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"MASSZERO-FACE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"MASSZERO-FACE-AUDIT-OK|{target}"
    logInfo m!"MASSZERO-FACE-AUDIT-COUNTS|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnlyWithoutConstantInfo={artifacts}|metadataOnlyAxiomMetadataUnavailable={artifactAxiomFailures}"
