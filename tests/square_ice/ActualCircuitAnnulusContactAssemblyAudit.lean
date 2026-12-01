import SquareIce.Components.ActualCircuitAnnulusContactAssemblyClient

open Lean Elab Command

/- Environment-level audit of the two new modules. `explicit` is used only for
the public/generated/private census; axioms and full types are checked for every
declaration reported by the elaborated environment, not parsed from source text. -/
run_cmd do
  let env ← getEnv
  let coreMod := `SquareIce.Components.ActualCircuitAnnulusContactAssembly
  let clientMod := `SquareIce.Components.ActualCircuitAnnulusContactAssemblyClient
  let targetMods : Array Name := #[coreMod, clientMod]
  let p := `SquareIce.OrderedRectangleCrossings
  let explicit : Array Name := #[
    p ++ `crossingOrder_bounds_of_mem_centeredFaceBox_sameCenter,
    p ++ `crossingOrder_bounds_of_mem_centeredFaceBox,
    p ++ `crossingOrder_bounds_of_circuitInAnnulus_sameCenter,
    p ++ `RectangleContactWindow,
    p ++ `RectangleContactWindow.reverse,
    p ++ `crossesFrom_start_of_contactWindow_forward,
    p ++ `crossesFrom_start_of_circuitInAnnulus_contactWindow,
    p ++ `hasOrderedCrossings_two_of_annulus_contactWindows,
    p ++ `two_le_orderedCrossingCount_of_annulus_contactWindows,
    p ++ `hasOrderedCrossings_two_of_jordanNestedAlternatingCircuits_contactWindows,
    p ++ `oddOuterTopContactWindow,
    p ++ `oddInnerTopContactWindow,
    p ++ `oddTopContactWindow_order,
    p ++ `oddTent_hasOrderedCrossings_two_of_annulus_contacts,
    p ++ `oddTent_two_le_orderedCrossingCount_of_annulus_contacts,
    p ++ `oddTentEnvironment_two_le_actualOrderedCrossingZ_of_annulus_contacts,
    p ++ `annulus_transverse_counterexample_large_radius,
    p ++ `annulus_transverse_counterexample_shifted_center]
  let entries := env.constants.toList.filter fun (n, _) =>
    match env.getModuleFor? n with
    | some m => targetMods.contains m
    | none => false
  for (n, ci) in entries do
    let axioms ← Lean.collectAxioms n
    let disallowed := axioms.filter fun a =>
      a != `propext && a != `Classical.choice && a != `Quot.sound
    unless disallowed.isEmpty do
      throwError "DISALLOWED AXIOMS for {n}: {disallowed.toList}"
    let kind := match ci with
      | ConstantInfo.axiomInfo _ => "axiom"
      | ConstantInfo.defnInfo _ => "definition"
      | ConstantInfo.thmInfo _ => "theorem"
      | ConstantInfo.opaqueInfo _ => "opaque"
      | ConstantInfo.quotInfo _ => "quotient"
      | ConstantInfo.inductInfo _ => "inductive"
      | ConstantInfo.ctorInfo _ => "constructor"
      | ConstantInfo.recInfo _ => "recursor"
    let visibility := if isPrivateName n then "private" else "public"
    let category := if isPrivateName n then "private" else
      if explicit.contains n then "explicit" else "generated"
    logInfo m!"DYNAMIC name={n} module={(env.getModuleFor? n).get!} kind={kind} visibility={visibility} category={category} axioms={axioms.qsort Name.lt |>.toList} FULL_TYPE={ci.type}"
  for m in targetMods do
    let es := entries.filter fun (n, _) => (env.getModuleFor? n) == some m
    let privateCount := (es.filter fun (n, _) => isPrivateName n).length
    let publicCount := (es.filter fun (n, _) => !isPrivateName n && explicit.contains n).length
    let generatedCount := es.length - privateCount - publicCount
    logInfo m!"CENSUS module={m} total={es.length} public={publicCount} generated={generatedCount} private={privateCount}"
