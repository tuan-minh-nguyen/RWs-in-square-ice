import SquareIce.TorusLimit.PlanarExternalEnclosureClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed dynamic inventory of both candidate modules.
Every public, generated, private and metadata-only entry is retained. Every
entry receives an individual logical-dependency collection; every available signature is
also emitted with an explicit full-@ check. -/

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
    `SquareIce.TorusLimit.PlanarExternalEnclosure,
    `SquareIce.TorusLimit.PlanarExternalEnclosureClient]
  let P := `SquareIce.TorusLimit.PlanarExternalEnclosure
  let C := P ++ `Client
  let expectedSource : Array Name := #[
    P ++ `mem_interior_of_mem_component,
    P ++ `componentPotential_eq_zero_of_mem_support,
    P ++ `mem_interior_of_componentPotential_ne_zero,
    P ++ `interiors_nested_of_active_of_opposite_sign,
    P ++ `ssubset_of_exterior_subset_of_disjoint,
    P ++ `interiors_ssubset_of_active_of_opposite_sign]
  let expectedClient : Array Name := #[
    C ++ `childComponent,
    C ++ `seedInner_not_mem_childComponent,
    C ++ `child_exterior_encloses_hole_active_face,
    C ++ `innerComponent,
    C ++ `inner_child_exterior_strict_nesting]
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
          logInfo m!"EXTERIOR-ENCLOSURE-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"EXTERIOR-ENCLOSURE-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        throwError "collectAxioms unavailable for {name}: {err.toMessageData}"
      logInfo m!"EXTERIOR-ENCLOSURE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    grandPublicGenerated := grandPublicGenerated + publicGenerated
    logInfo m!"EXTERIOR-ENCLOSURE-AUDIT-OK|{target}"
    logInfo m!"EXTERIOR-ENCLOSURE-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable=0"
  logInfo m!"EXTERIOR-ENCLOSURE-AUDIT-COUNTS|total={grandTotal}|publicGenerated={grandPublicGenerated}|private={grandPrivate}|metadataOnly={grandMetadata}|axiomInfoUnavailable=0"
