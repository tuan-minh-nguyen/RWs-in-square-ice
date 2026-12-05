import SquareIce.Probability.RaySpinkaReflectedAlternatingLaw
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed signature and recursive axiom census for both
new modules. Metadata-only entries are printed as such and still receive an
actual `collectAxioms` attempt; failure is rejected rather than hidden. Private names in isolated overlays are treated as data because their source path need not be canonical. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaAlternatingBoundaryCount
  let sourceRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingBoundaryCount.boundaryClamp_isHeight,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.boundaryClamp_modEq,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.boundaryClamp_eq_on_mem,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.boundaryClamp_eq_of_between,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.lowerEnvelope_eq_on_mem,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.upperEnvelope_eq_on_mem]
  let square := `SquareIce.Probability.RaySpinkaAlternatingSquareCount
  let squareRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingBoundaryCount.positiveSquare,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.positiveSquareBoundary,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.finiteSimplyConnected_positiveSquare,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.positiveSquareHeight01,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.latticeRadius_to_boundary_ge,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.countSquareSide]
  let independent := `SquareIce.Probability.RaySpinkaIndependentSquareCount
  let independentRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingBoundaryCount.card_pow_le_height01_countSquareSide]
  let classes := `SquareIce.Probability.RaySpinkaAlternatingBoundaryClasses
  let classesRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingBoundaryCount.exists_boxBoundaryClass,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.boxHeight_eq_of_code_and_interior,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.card_boundaryClass_pow_le_height01]
  let entropy := `SquareIce.Probability.RaySpinkaAlternatingSquareEntropy
  let entropyRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingBoundaryCount.alternatingSquareCard_le_boxColoring,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.alternatingSquareLogDensity_le_boxEntropyRatio,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.tendsto_chosenClassLogRate,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.entropyCardLower,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.entropyLowerFactor_mul_le]
  let limit := `SquareIce.Probability.RaySpinkaAlternatingSquareLimit
  let limitRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingBoundaryCount.tendsto_alternatingSquareLogDensity_entropySquareSide]
  let reflection := `SquareIce.Probability.RaySpinkaReflectedAlternatingLaw
  let reflectionRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingBoundaryCount.reflectedBoxColoring_restrict,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.reflectedAlternatingLaw,
    `SquareIce.RaySpinka.AlternatingBoundaryCount.measurePreserving_nativeColorTranslate_reflectedAlternatingLaw]

  let targets : Array (Name × Array Name) := #[(source, sourceRequired), (square, squareRequired), (independent, independentRequired), (classes, classesRequired), (entropy, entropyRequired), (limit, limitRequired), (reflection, reflectionRequired)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"ALTERNATING-BOUNDARY-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"ALTERNATING-BOUNDARY-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"ALTERNATING-BOUNDARY-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"ALTERNATING-BOUNDARY-AUDIT-OK|{target}"
    logInfo m!"ALTERNATING-BOUNDARY-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"ALTERNATING-BOUNDARY-AUDIT-OK|source+client"
  logInfo m!"ALTERNATING-BOUNDARY-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
