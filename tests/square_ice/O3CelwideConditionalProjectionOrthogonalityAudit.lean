import SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonalityClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index, signature and axiom audit for disjoint-shell
resolvent/projection orthogonality and its actual native defect client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let S := `SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonality
  let C := `SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonalityClient
  let targets : Array Name := #[
    `SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonality,
    `SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonalityClient]
  let required : Array (Name × Name) := #[
    (targets[0]!, S ++ `CrossOrthogonal),
    (targets[0]!, S ++ `inner_walkResolvent_eq_zero_of_cross),
    (targets[0]!, S ++ `crossOrthogonal_regularizedCutoff_of_disjoint),
    (targets[0]!, S ++ `inner_translate_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint),
    (targets[0]!, S ++ `walkResolvent_translate),
    (targets[0]!, S ++ `inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint),
    (targets[0]!, S ++ `inner_regularizedCutoff_streamCorrectorOne_regularizedCutoff_eq_zero_of_disjoint),
    (targets[0]!, S ++ `inner_regularizedCutoff_streamCorrectorTwo_regularizedCutoff_eq_zero_of_disjoint),
    (targets[0]!, S ++ `inner_regularizedCutoff_walkResolvent_regularizedCutoff_eq_zero_of_disjoint),
    (targets[0]!, S ++ `inner_translate_regularizedCutoff_walkResolvent_regularizedCutoff_eq_zero_of_disjoint),
    (targets[0]!, S ++ `inner_streamCurrentOne_forwardGradient_walkResolvent_adjoint_streamCurrentOne_eq_zero_of_disjoint),
    (targets[0]!, S ++ `inner_streamCurrentTwo_forwardGradient_walkResolvent_adjoint_streamCurrentTwo_eq_zero_of_disjoint),
    (targets[0]!, S ++ `inner_starProjection_eq_zero_of_forwardGradient_approximants),
    (targets[0]!, S ++ `inner_starProjection_streamCurrentOne_regularizedCutoff_eq_zero_of_disjoint),
    (targets[0]!, S ++ `inner_starProjection_streamCurrentTwo_regularizedCutoff_eq_zero_of_disjoint),
    (targets[1]!, C ++ `actual_disjoint_shell_projected_orthogonality_and_massive_defect)]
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
        throwError "required declaration absent from {target}: {name}"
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
          logInfo m!"SHELL-ORTHO-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
          | _ => pure ()
      | none =>
          artifacts := artifacts + 1
          logInfo m!"SHELL-ORTHO-COMPILER-METADATA-NO-SIGNATURE|{target}|{visibility}|{name}|fullSignatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "compiler-attributed axiom information unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"SHELL-ORTHO-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      totalAll := totalAll + 1
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"SHELL-ORTHO-MODULE-OK|{target}"
    logInfo m!"SHELL-ORTHO-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"SHELL-ORTHO-AUDIT-OK|two modules"
  logInfo m!"SHELL-ORTHO-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
