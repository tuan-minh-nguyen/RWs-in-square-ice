import SquareIce.Probability.RaySpinkaFiniteInteriorArrowDLRClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed dynamic audit of both production modules and
their client. Metadata-only entries are reported and still receive an actual
`collectAxioms` call; a failure is not replaced by invented metadata. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let source := `SquareIce.Probability.RaySpinkaFiniteInteriorConditional
  let arrow := `SquareIce.Probability.RaySpinkaFiniteInteriorArrowDLR
  let client := `SquareIce.Probability.RaySpinkaFiniteInteriorArrowDLRClient
  let sourceRequired : Array Name := #[
    `SquareIce.RaySpinka.FiniteInteriorConditional.InteriorPattern,
    `SquareIce.RaySpinka.FiniteInteriorConditional.globalizePattern,
    `SquareIce.RaySpinka.FiniteInteriorConditional.finiteInteriorCylinder,
    `SquareIce.RaySpinka.FiniteInteriorConditional.FiniteInteriorCompatible,
    `SquareIce.RaySpinka.FiniteInteriorConditional.compatibleInteriorPatterns,
    `SquareIce.RaySpinka.FiniteInteriorConditional.ObservedExteriorBoundary,
    `SquareIce.RaySpinka.FiniteInteriorConditional.replaceInterior,
    `SquareIce.RaySpinka.FiniteInteriorConditional.extendedColoringLaw_finiteInterior_joint_eq,
    `SquareIce.RaySpinka.FiniteInteriorConditional.extendedColoringProbability_finiteInterior_joint_eq,
    `SquareIce.RaySpinka.FiniteInteriorConditional.largeDiamond_finiteInterior_joint_eq,
    `SquareIce.RaySpinka.FiniteInteriorConditional.finiteInteriorCylinder_eq_empty_of_not_compatible,
    `SquareIce.RaySpinka.FiniteInteriorConditional.measureReal_exterior_eq_card_mul_finiteInterior_of_exchange,
    `SquareIce.RaySpinka.FiniteInteriorConditional.largeDiamond_finiteInterior_posterior,
    `SquareIce.RaySpinka.FiniteInteriorConditional.HasUniformFiniteInteriorPosterior,
    `SquareIce.RaySpinka.FiniteInteriorConditional.largeDiamond_hasUniformFiniteInteriorPosterior]
  let arrowRequired : Array Name := #[
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.completedPattern,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.colourArrowValue,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.colourArrowValue_environmentOfColoring,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.ArrowRealizedOnColours,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.arrowRealizingInteriorPatterns,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.arrowInteriorCylinder,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.exterior_arrow_preimage_eq_iUnion,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.largeDiamond_arrowInteriorCylinder,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.largeDiamond_nativeArrow_finiteInteriorDLR,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.largeDiamond_nativeArrow_conditionalRatio,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.largeDiamond_anchoredArrowLawOnExterior,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.HasNativeArrowFiniteInteriorDLR,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.largeDiamond_hasNativeArrowFiniteInteriorDLR]
  let clientRequired : Array Name := #[
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.Client.finiteInteriorCompatible_nativeRestriction,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.Client.exists_compatible_pattern_of_nativeColoring,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.Client.twoSiteInterior,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.Client.twoSiteInterior_card,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.Client.alternating_twoSite_compatible,
    `SquareIce.RaySpinka.FiniteInteriorArrowDLR.Client.exists_largeDiamondLimit_finiteInteriorArrowDLR]
  let targets := #[(source, sourceRequired), (arrow, arrowRequired), (client, clientRequired)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, required) in targets do
    let some index := env.getModuleIdx? target
      | throwError "module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, module) =>
      if module == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then throwError "module has no attributed entries: {target}"
    unless required.all indexed.contains do
      let missing := required.filter (fun name => !indexed.contains name)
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
          logInfo m!"FINITE-INTERIOR-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
      | none =>
          artifacts := artifacts + 1
          logInfo m!"FINITE-INTERIOR-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable recursive axiom metadata for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "FORBIDDEN AXIOMS|{name}|{axioms.toList}"
      logInfo m!"FINITE-INTERIOR-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"FINITE-INTERIOR-AUDIT-OK|{target}"
    logInfo m!"FINITE-INTERIOR-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}"
  logInfo m!"FINITE-INTERIOR-AUDIT-OK|source+arrow+client"
  logInfo m!"FINITE-INTERIOR-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}"
