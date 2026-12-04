import SquareIce.Analysis.O2CurlProjectionLpClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
backward-curl projection and its balanced-plane client. Every public,
generated, canonical-private, and metadata-only entry is retained.
Unavailable axiom attribution is a hard failure. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Analysis.O2CurlProjectionLp,
    `SquareIce.Analysis.O2CurlProjectionLpClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.curlRowBudget),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.curlRowBudget_nonneg),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.adjoint_curlGradient_streamCurrent),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.translate_ae_eq_of_input_ae_eq),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.curlComparisonRow),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.curlSource_ae_eq_of_input_ae_eq),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.comparisonW_ae_eq_of_input_ae_eq),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.curlApproximant_two_lp_ae_eq),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.eLpNorm_curlApproximant_onL2),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.memLp_curlProjection_row),
    (`SquareIce.Analysis.O2CurlProjectionLp,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.memLp_curlProjectionStream),
    (`SquareIce.Analysis.O2CurlProjectionLpClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.Client.curlClientMass),
    (`SquareIce.Analysis.O2CurlProjectionLpClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.Client.curlClientMass_pos),
    (`SquareIce.Analysis.O2CurlProjectionLpClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.Client.tendsto_curlClientMass),
    (`SquareIce.Analysis.O2CurlProjectionLpClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.Client.balancedPlane_curlApproximant_L4),
    (`SquareIce.Analysis.O2CurlProjectionLpClient,
      `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.Client.balancedPlane_curlProjection_L4)]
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
          logInfo m!"CURL-PROJECTION-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print $stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"CURL-PROJECTION-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"CURL-PROJECTION-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"CURL-PROJECTION-MODULE-OK|{target}"
    logInfo m!"CURL-PROJECTION-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"CURL-PROJECTION-AUDIT-OK|two modules"
  logInfo m!"CURL-PROJECTION-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
