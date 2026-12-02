import SquareIce.TorusLimit.PlanarRegionDetourStabilityClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic inventory of both candidate modules.
Public, generated, private and metadata-only entries are retained; every entry
has an individual logical-dependency collection, and every available signature
is printed with full `@` arguments. -/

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
    `SquareIce.TorusLimit.PlanarRegionDetourStability,
    `SquareIce.TorusLimit.PlanarRegionDetourStabilityClient]
  let P := `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion
  let C := P ++ `NativeClient
  let K := P ++ `ContactObstruction
  let expectedSource : Array Name := #[
    P ++ `retainedUpperArc,
    P ++ `RegionSeparatedAbove,
    P ++ `ColumnwiseAbove,
    P ++ `lowerArcEpigraph,
    P ++ `regionSeparatedAbove_of_columnwiseAbove,
    P ++ `regionSeparatedAbove_of_separatedBelow,
    P ++ `not_regionSeparatedAbove_of_mem_arc_intersection,
    P ++ `lowerPrefix_disjoint_replacement_of_regionSeparatedAbove,
    P ++ `eqOn_replacement_of_regionSeparatedAbove,
    P ++ `selfAvoidingPathCrossingAtStartIndex_replacement_of_regionSeparatedAbove,
    P ++ `detourReplacementCrossingEvent,
    P ++ `adaptiveZeroWindingExteriorConditionalLaw_replacement_of_regionSeparatedAbove,
    P ++ `adaptiveZeroWindingExteriorConditionalLaw_replacement_eq_one]
  let expectedClient : Array Name := #[
    C ++ `interlaced_columnwiseAbove,
    C ++ `interlaced_regionSeparatedAbove,
    C ++ `interlacedUpper_flatBlockState,
    C ++ `interlacedLower_flatBlockState,
    C ++ `interlaced_adaptive_replacement_eq_one,
    K ++ `earlierContactDetour_hasLowerWitness,
    K ++ `earlierContactDetour_no_region,
    K ++ `earlierOriginalState,
    K ++ `earlierFlippedState,
    K ++ `sameExterior_earlierOriginal_flipped,
    K ++ `earlierOriginal_mem_replacement,
    K ++ `earlierFlipped_not_mem_replacement,
    K ++ `earlierFlipped_mem_adaptiveSupport,
    K ++ `earlierOriginal_mem_adaptiveSupport,
    K ++ `earlier_adaptive_replacement_ne_zero_and_ne_one]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut grandTotal : Nat := 0
  let mut grandPrivate : Nat := 0
  let mut grandMetadata : Nat := 0
  let mut grandPublicGenerated : Nat := 0
  let mut grandUnavailable : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    let expected := if target == targets[0]! then expectedSource else expectedClient
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privateNeedle := "." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactFailures : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        let compilerArtifact := 1 < (name.toString.splitOn "._at_.").length ||
          name.toString.startsWith "_private.Init."
        unless 1 < (name.toString.splitOn privateNeedle).length || compilerArtifact do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"PLANAR-REGION-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"PLANAR-REGION-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        throwError "collectAxioms unavailable for {name}: {err.toMessageData}"
      logInfo m!"PLANAR-REGION-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    grandPublicGenerated := grandPublicGenerated + publicGenerated
    grandUnavailable := grandUnavailable + artifactFailures
    logInfo m!"PLANAR-REGION-AUDIT-OK|{target}"
    logInfo m!"PLANAR-REGION-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactFailures}"
  logInfo m!"PLANAR-REGION-AUDIT-COUNTS|total={grandTotal}|publicGenerated={grandPublicGenerated}|private={grandPrivate}|metadataOnly={grandMetadata}|axiomInfoUnavailable={grandUnavailable}"
