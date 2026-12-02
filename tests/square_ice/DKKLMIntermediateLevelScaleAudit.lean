import SquareIce.TorusLimit.DKKLMIntermediateLevelScaleClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed inventory for the native intermediate-level
scale theorem and its radial client.  Every public/generated/private/metadata
entry is retained.  Available entries receive full `@` signatures.  Every
entry must have an individual axiom report; an unavailable report is an error. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.DKKLMIntermediateLevelScale, #[
      `SquareIce.DKKLMIntermediateLevelGeometry.exists_mem_snd_eq_of_mem_boundedComplementInterior,
      `SquareIce.DKKLMIntermediateLevelGeometry.latticeRadius_le_of_mem_centeredFaceBox_native,
      `SquareIce.DKKLMIntermediateLevelGeometry.exists_axis_heightDisplacement_le_latticeRadius,
      `SquareIce.DKKLMIntermediateLevelGeometry.exists_axis_heightDisplacement_le_outerRadius,
      `SquareIce.DKKLMIntermediateLevelGeometry.abs_intermediateLevel_sub_height_seed_le_outerRadius,
      `SquareIce.DKKLMIntermediateLevelGeometry.ninetyEight_le_outerRadius_of_height_seed_zero,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.planarHeightFibre_apply_origin,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.intermediateLevelFamilyEvent_eq_empty_of_small_outerRadius,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.natCard_intermediateLevelFamilyEvent_eq_zero_of_small_outerRadius,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.delta_eq_zero_of_intermediateLevel_counting_small_outerRadius,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.delta_eq_zero_origin_false_of_outerRadius_lt_ninetyEight,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.delta_eq_zero_origin_true_of_outerRadius_lt_ninetySix]),
    (`SquareIce.TorusLimit.DKKLMIntermediateLevelScaleClient, #[
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.Client.concreteIntermediateLevelFamily_scale,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.Client.nonempty_radialIntermediateLevelFamily_iff_ninetyEight_le,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.Client.concrete_negative_circuit_has_horizontal_contact,
      `SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.Client.flatGauge32_outerRadius97_intermediate_count_delta_zero])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "private" else "publicGenerated"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"SCALE-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"SCALE-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err => throwError "axiom attribution unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms in {name}: {axioms.toList}"
      logInfo m!"SCALE-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axioms.toList}"
    logInfo m!"SCALE-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|axiomInfoUnavailable=0"
