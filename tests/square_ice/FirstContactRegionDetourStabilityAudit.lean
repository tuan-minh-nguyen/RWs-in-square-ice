import SquareIce.TorusLimit.FirstContactRegionDetourStabilityClient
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
    `SquareIce.TorusLimit.FirstContactRegionDetourStability,
    `SquareIce.TorusLimit.FirstContactRegionDetourStabilityClient]
  let P := `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.FirstContact
  let C := P ++ `NativeClient
  let expectedSource : Array Name := #[
    P ++ `FirstLaterContact,
    P ++ `exists_firstLaterContactDetour_of_sharedPrefix,
    P ++ `not_mem_lowerPrefix_left,
    P ++ `not_mem_lowerPrefix_right,
    P ++ `lowerPrefix_disjoint_retainedUpperArc_of_firstLaterContact,
    P ++ `regionSeparatedAbove_retainedArc_of_firstLaterContact,
    P ++ `exists_regionSeparatedAbove_of_sharedPrefix,
    P ++ `selfAvoidingPathCrossingAtStartIndex_replacement_of_firstLaterContact,
    P ++ `adaptiveZeroWindingExteriorConditionalLaw_replacement_eq_one_of_firstLaterContact,
    P ++ `exists_adaptive_replacement_eq_one_of_sharedPrefix]
  let expectedClient : Array Name := #[
    C ++ `earlierContactDetour_not_firstLaterContact,
    C ++ `earlierFirstContactDetour,
    C ++ `earlierFirstContactDetour_replacement,
    C ++ `earlierFirstContactDetour_firstLaterContact,
    C ++ `earlierFirstContactDetour_noncrossing,
    C ++ `earlierFirstContactDetour_regionSeparatedAbove_retained,
    C ++ `earlierFirstContactDetour_columnwiseAbove,
    C ++ `earlierFirstContactDetour_regionSeparatedAbove_epigraph,
    C ++ `earlierUpper_originalState_firstContact,
    C ++ `earlierLower_originalState_firstContact,
    C ++ `earlierFirstContact_adaptive_replacement_eq_one]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut grandTotal : Nat := 0
  let mut grandPrivate : Nat := 0
  let mut grandMetadata : Nat := 0
  let mut grandPublicGenerated : Nat := 0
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
          logInfo m!"FIRST-CONTACT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"FIRST-CONTACT-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        throwError "collectAxioms unavailable for {name}: {err.toMessageData}"
      logInfo m!"FIRST-CONTACT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    grandPublicGenerated := grandPublicGenerated + publicGenerated
    logInfo m!"FIRST-CONTACT-AUDIT-OK|{target}"
    logInfo m!"FIRST-CONTACT-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable=0"
  logInfo m!"FIRST-CONTACT-AUDIT-COUNTS|total={grandTotal}|publicGenerated={grandPublicGenerated}|private={grandPrivate}|metadataOnly={grandMetadata}|axiomInfoUnavailable=0"
