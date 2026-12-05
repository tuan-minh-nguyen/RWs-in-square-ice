import SquareIce.Probability.RaySpinkaAlternatingColorEntropyClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed signature and recursive axiom census for both
new modules. Metadata-only entries are printed as such and still receive an
actual `collectAxioms` attempt; failure is rejected rather than hidden. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaAlternatingColorEntropy
  let client := `SquareIce.Probability.RaySpinkaAlternatingColorEntropyClient
  let sourceRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingColorEntropy.permutedBoundaryNe,
    `SquareIce.RaySpinka.AlternatingColorEntropy.map_alternatingColor,
    `SquareIce.RaySpinka.AlternatingColorEntropy.permutedColoring,
    `SquareIce.RaySpinka.AlternatingColorEntropy.permutedColoringInv,
    `SquareIce.RaySpinka.AlternatingColorEntropy.permutedColoringEquiv,
    `SquareIce.RaySpinka.AlternatingColorEntropy.squareLatticeUniformLaw_map_permutedColoringEquiv,
    `SquareIce.RaySpinka.AlternatingColorEntropy.coloringPermutation_extendedProperColoring,
    `SquareIce.RaySpinka.AlternatingColorEntropy.extendedColoringLaw_map_coloringPermutation,
    `SquareIce.RaySpinka.AlternatingColorEntropy.extendedColoringProbability_map_coloringPermutation,
    `SquareIce.RaySpinka.AlternatingColorEntropy.permutedLargeDiamondField,
    `SquareIce.RaySpinka.AlternatingColorEntropy.permutedLargeDiamondField_mem,
    `SquareIce.RaySpinka.AlternatingColorEntropy.permutedLargeDiamondField_exhausts,
    `SquareIce.RaySpinka.AlternatingColorEntropy.locallyMixing_range_permutedLargeDiamondField,
    `SquareIce.RaySpinka.AlternatingColorEntropy.exists_permutedLargeDiamond_paddedLimit,
    `SquareIce.RaySpinka.AlternatingColorEntropy.rawPermutedLargeDiamond_tendsto_of_paddedLimit,
    `SquareIce.RaySpinka.AlternatingColorEntropy.coloringPermutationLaw_eq_of_largeDiamondLimit,
    `SquareIce.RaySpinka.AlternatingColorEntropy.boxLaw_marginal_colorPermutation_eq_of_largeDiamondLimit]
  let clientRequired : Array Name := #[
    `SquareIce.RaySpinka.AlternatingColorEntropy.boxOriginColorLaw,
    `SquareIce.RaySpinka.AlternatingColorEntropy.boxOriginColorLaw_marginal_colorPermutation,
    `SquareIce.RaySpinka.AlternatingColorEntropy.measureMass_marginal_equiv_atom,
    `SquareIce.RaySpinka.AlternatingColorEntropy.measureMass_eq_of_colorPermutationInvariant,
    `SquareIce.RaySpinka.AlternatingColorEntropy.measureMass_eq_one_third_of_colorPermutationInvariant,
    `SquareIce.RaySpinka.AlternatingColorEntropy.probabilityEntropy_eq_log_three_of_colorPermutationInvariant,
    `SquareIce.RaySpinka.AlternatingColorEntropy.measureMass_boxOriginColorLaw,
    `SquareIce.RaySpinka.AlternatingColorEntropy.probabilityEntropy_boxOriginColorLaw,
    `SquareIce.RaySpinka.AlternatingColorEntropy.log_three_le_probabilityEntropy_boxLaw,
    `SquareIce.RaySpinka.AlternatingColorEntropy.eq_boxOrigin_zero,
    `SquareIce.RaySpinka.AlternatingColorEntropy.constantZeroBoxColoring,
    `SquareIce.RaySpinka.AlternatingColorEntropy.zeroBoxColorEquiv,
    `SquareIce.RaySpinka.AlternatingColorEntropy.probabilityEntropy_boxLaw_zero,
    `SquareIce.RaySpinka.AlternatingColorEntropy.measureMass_boxLaw_zero]
  let targets : Array (Name × Array Name) := #[(source, sourceRequired), (client, clientRequired)]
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
          logInfo m!"ALTERNATING-ENTROPY-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"ALTERNATING-ENTROPY-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"ALTERNATING-ENTROPY-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"ALTERNATING-ENTROPY-AUDIT-OK|{target}"
    logInfo m!"ALTERNATING-ENTROPY-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"ALTERNATING-ENTROPY-AUDIT-OK|source+client"
  logInfo m!"ALTERNATING-ENTROPY-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
