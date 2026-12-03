import SquareIce.Analysis.O2NativeCelwideFixedRatioProbabilityClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
  let B := `SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
  let expected : Array Name := #[
    B ++ `actualAnnularSignedCircuitEvent,
    B ++ `exteriorSelectedSpinSigma,
    B ++ `measurableSet_actualAnnularSignedCircuitEvent_exterior,
    B ++ `actualAnnularSignedCircuitEvent_mono,
    B ++ `disjoint_pathTrace_positive_negative,
    B ++ `exists_jordanNestedSignedCircuits_of_fixedRatio,
    B ++ `exists_nested_witnesses_of_fixedRatio,
    B ++ `actualFixedRatioOppositeCircuitEvent,
    B ++ `actualSourceFixedRatioOppositeCircuitEvent,
    B ++ `actualSourceFixedRatioOppositeCircuitEvent_subset,
    B ++ `ActualUniformDKKLMCircuitInput,
    B ++ `ActualUniformDKKLMCircuitInput.mass_le_outer,
    B ++ `ActualUniformDKKLMCircuitInput.mass_mul_outer_le_inter,
    B ++ `ActualUniformDKKLMCircuitInput.mass_sq_le_fixedRatio,
    B ++ `ActualUniformDKKLMCircuitInput.fixedRatio_pos,
    B ++ `actualFixedRatioTwoOrientationCircuitEvent,
    B ++ `exists_either_jordanNestedSignedCircuits_of_twoOrientation,
    B ++ `ActualUniformDKKLMCircuitInput.mass_sq_le_twoOrientation,
    B ++ `fixedRatioTwoOrientationAtHeight_sub_even_iff,
    B ++ `fixedRatioTwoOrientationAtHeight_normalizedHeight_iff,
    B ++ `EvenHeightRepresentation,
    B ++ `measurableSet_representedAnnularSignedCircuitEvent_exterior,
    B ++ `RepresentedUniformDKKLMCircuitInput,
    B ++ `RepresentedUniformDKKLMCircuitInput.mass_sq_le_representedFixedRatio,
    B ++ `RepresentedUniformDKKLMCircuitInput.mass_sq_le_normalizedTwoOrientation,
    B ++ `RepresentedUniformDKKLMCircuitInput.normalizedTwoOrientation_pos,
    B ++ `normalizedHeightRepresentation,
    B ++ `ActualUniformDKKLMCircuitInput.toRepresented]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  unless expected.all indexed.contains do
    let missing := expected.filter (fun name => !indexed.contains name)
    throwError "required declarations missing: {missing.toList}"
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
        logInfo m!"FIXED-RATIO-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"FIXED-RATIO-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms.toList}"
    logInfo m!"FIXED-RATIO-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"FIXED-RATIO-DYNAMIC-AUDIT-OK|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Analysis.O2NativeCelwideFixedRatioProbabilityClient
  let B := `SquareIce.Analysis.O2NativeCelwideFixedRatioProbability.Client
  let expected : Array Name := #[
    B ++ `mass_sq_le_fixedRatio_of_sixteen_le,
    B ++ `fixedRatio_pos_of_sixteen_le,
    B ++ `mem_fixedRatio_gives_jordanNested,
    B ++ `mass_sq_le_twoOrientation_of_sixteen_le,
    B ++ `mass_sq_le_normalizedTwoOrientation_of_sixteen_le,
    B ++ `mass_sq_le_representedFixedRatio_of_sixteen_le]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "client module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  unless expected.all indexed.contains do
    let missing := expected.filter (fun name => !indexed.contains name)
    throwError "required client declarations missing: {missing.toList}"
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
        logInfo m!"FIXED-RATIO-CLIENT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"FIXED-RATIO-CLIENT-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable client axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden client axioms for {name}: {axioms.toList}"
    logInfo m!"FIXED-RATIO-CLIENT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"FIXED-RATIO-CLIENT-DYNAMIC-AUDIT-OK|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
