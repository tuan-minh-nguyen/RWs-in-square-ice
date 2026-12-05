import SquareIce.Probability.RaySpinkaProposition41ContemporaryRadiiClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
actual native one-scale Proposition-4.1 annulus applicability and clients. Every public,
generated, canonical-private, and metadata-only entry is retained. Missing
signatures or axiom attribution are reported explicitly and forbidden axioms
are hard failures. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
    `SquareIce.Probability.RaySpinkaProposition41ContemporaryRadiiClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.RightmostEastCrossing),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.rightmostEastCrossing_unique),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.EastOf),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.cardinalPathWithin_east_add),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.cardinalPathWithin_east),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.exists_east_not_mem_enclosed),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.rightmostEastCrossing_anti_of_enclosed_subset),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.loopIntersectsAnnulus_of_rightmostEastCrossing_of_band),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.rightmostEastCrossing_of_mem_iff_repeatedCircuit),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.closenessSlack),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.IsNotClosePair),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.closenessSlack_pos),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.nonCloseCount),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.logDrop),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.closenessSlack_le_log_sub_of_notClose),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.logDrop_eq_head_sub_getLast),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.nonCloseCount_mul_slack_le_logDrop),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.nonCloseCount_le_two_pow_mul_log_of_band),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.genuineEssentialTrace_isChain_rightmostEastCrossing),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadii,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.genuineEssentialTrace_nonCloseCount_le_two_pow_mul_log_of_band),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadiiClient,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.Client.sourceScaleObstructionRoot_rightmost),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadiiClient,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.Client.exists_sourceScaleObstruction_first_rightmost),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadiiClient,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.Client.sourceScaleObstruction_first_radius_le_root),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadiiClient,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.Client.sourceScaleObstruction_first_band_intersection),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadiiClient,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.Client.sourceScaleObstruction_nonCloseCount_one),
    (`SquareIce.Probability.RaySpinkaProposition41ContemporaryRadiiClient,
      `SquareIce.RaySpinka.Proposition41ContemporaryRadii.Client.sourceScaleObstruction_closePair_budget)]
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
          logInfo m!"CONTEMPORARY-RADII-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"CONTEMPORARY-RADII-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"CONTEMPORARY-RADII-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"CONTEMPORARY-RADII-MODULE-OK|{target}"
    logInfo m!"CONTEMPORARY-RADII-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"CONTEMPORARY-RADII-AUDIT-OK|production and actual selected-circuit client"
  logInfo m!"CONTEMPORARY-RADII-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
