import SquareIce.Analysis.O2NativeCelwideTwoCircuit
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
  let target := `SquareIce.Analysis.O2NativeCelwideTwoCircuit
  let B := `SquareIce.Analysis.O2NativeCelwideTwoCircuit
  let expected : Array Name := #[
    B ++ `nonempty_componentFacePath_of_reflTransGen,
    B ++ `nonempty_componentFacePath,
    B ++ `componentNormalizedPathSum,
    B ++ `componentNormalizedPathSum_eq_sub,
    B ++ `globalNormalizedPathSum_eq_tsum_componentPathSum,
    B ++ `exists_componentPotential_ne_of_height_sub_ne_zero,
    B ++ `normalizedHeight_ne_of_evenSpin_ne,
    B ++ `exists_componentPotential_ne_of_jordanNestedSignedCircuits,
    B ++ `componentPotential_eq_zero_or_two_mul_seed_of_evenFace,
    B ++ `cast_latticeRadius_eq_lInfinityDist,
    B ++ `innerRadius_lt_dualRadius_of_potential_ne_zero,
    B ++ `dualRadius_le_of_mem_outerCircuit,
    B ++ `radius_mem_shell_of_twoCircuit_component]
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
        logInfo m!"TWO-CIRCUIT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"TWO-CIRCUIT-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms.toList}"
    logInfo m!"TWO-CIRCUIT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"TWO-CIRCUIT-DYNAMIC-AUDIT-OK|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
