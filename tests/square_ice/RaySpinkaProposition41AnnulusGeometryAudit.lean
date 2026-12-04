import SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
bounded Proposition-4.1 annulus geometry and native clients. Every public,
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
    `SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
    `SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.outsideCount_essentialDomains),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.annulusIntersectionCount_le_outsideCount),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.not_outsideCount_le_annulusIntersectionCount_of_mem),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.outsideCount_le_annulusIntersectionCount_of_loopwise),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.PathWithin),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.pathWithin_symm),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.pathWithin_of_mem_of_isChain),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.AnnulusCrossingGeometry),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.exists_circuit_mem_of_cardinalPathWithin),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.exists_circuit_annulus_mem_of_pathWithin),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.loopIntersectsAnnulus_of_annulusCrossingGeometry),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.outsideCount_le_annulusIntersectionCount_of_root_not_contains),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.outsideCount_le_annulusIntersectionCount_of_annulusCrossingGeometry),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.outsideCount_tail_subset_annulusIntersectionCount_tail),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.probability_outsideCount_tail_le_annulusIntersectionCount_tail),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.probability_outsideCount_tail_of_source_oneScale),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.exists_sourceScaleObstruction_first_loop),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.sourceScaleObstruction_positive_outer_containment),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.not_sourceScaleObstruction_outsideCount_le_annulusIntersectionCount),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.not_unit_OutsideCountLeAnnulusIntersection),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.sixCone_first_domains),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.sixCone_positive_outer_containment_counterexample),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.not_sixCone_outsideCount_le_annulusIntersectionCount),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.simpleDiagonalLoop_pathWithin),
    (`SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient,
      `SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client.closedFour_pathWithin)]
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
          logInfo m!"ANNULUS-GEOMETRY-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"ANNULUS-GEOMETRY-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"ANNULUS-GEOMETRY-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"ANNULUS-GEOMETRY-MODULE-OK|{target}"
    logInfo m!"ANNULUS-GEOMETRY-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"ANNULUS-GEOMETRY-AUDIT-OK|two annulus modules"
  logInfo m!"ANNULUS-GEOMETRY-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
