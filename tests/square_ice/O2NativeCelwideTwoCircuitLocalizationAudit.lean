import SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalization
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
  let target := `SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalization
  let B := `SquareIce.Analysis.O2NativeCelwideTwoCircuit
  let expected : Array Name := #[
    B ++ `ManuscriptNestedSignedCircuits,
    B ++ `ManuscriptNestedSignedCircuits.toJordanNestedSignedCircuits,
    B ++ `exists_componentPotential_ne_of_manuscriptNestedSignedCircuits,
    B ++ `componentPotential_ne_of_evenFaces_cases_native,
    B ++ `exists_oddSideCells_of_diagonalAdjacent,
    B ++ `exists_circuitDiagonal_of_mem,
    B ++ `toReal_oddFace_not_mem_agreementCircuitPolygon_boundary,
    B ++ `oddSideCells_jordan_separated,
    B ++ `dualFill_subset_centeredFaceBox_of_enclosing_circuit_native,
    B ++ `dualRadius_le_one_add_two_mul_of_dualFill_subset_centeredFaceBox,
    B ++ `dualRadius_le_128_mul_of_mem_outerBox,
    B ++ `NativeExteriorEnclosure,
    B ++ `nonempty_nativeExteriorEnclosure,
    B ++ `NativeExteriorEnclosure.mem_interior_of_mem_component,
    B ++ `NativeExteriorEnclosure.mem_interior_of_potential_ne_zero,
    B ++ `NativeExteriorEnclosure.potential_eq_zero_of_mem_walk_support]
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
        logInfo m!"LOCALIZATION-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"LOCALIZATION-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms.toList}"
    logInfo m!"LOCALIZATION-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"LOCALIZATION-DYNAMIC-AUDIT-OK|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
