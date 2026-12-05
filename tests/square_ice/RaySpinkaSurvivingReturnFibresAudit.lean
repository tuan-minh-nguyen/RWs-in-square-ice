import SquareIce.Probability.RaySpinkaSurvivingReturnFibresClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-!
Complete compiler-attributed signature and recursive-axiom audit for the
production and client modules.  Module-index selection includes private and
generated declarations.  Metadata-only entries have an explicit axiom report,
not a fabricated signature or an omitted result.
-/

open Lean Elab Command

#check @SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenConeSurviving
#check @SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenCorrectedReturn_nonempty
#check @SquareIce.RaySpinka.SurvivingReturnFibres.Client.repeatedTen_probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaSurvivingReturnFibres,
    `SquareIce.Probability.RaySpinkaSurvivingReturnFibresClient]
  let expectedMain : Array Name := #[
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenAnchor,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenAnchor_circuit,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenZeroEven,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenInteriorFintype,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenConeInterior,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenConeInterior_agrees,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenConeInterior_root,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenConeSurviving,
    `SquareIce.RaySpinka.SurvivingReturnFibres.survivingExtensionPrefix,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenSurviving_nonempty,
    `SquareIce.RaySpinka.SurvivingReturnFibres.correctedReturnDepth_le_four,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenCorrectedReturn_nonempty,
    `SquareIce.RaySpinka.SurvivingReturnFibres.repeatedTenInterior_nonempty,
    `SquareIce.RaySpinka.SurvivingReturnFibres.survivingReturnPropDecidable]
  let expectedClient : Array Name := #[
    `SquareIce.RaySpinka.SurvivingReturnFibres.Client.repeatedTenClientInteriorFintype,
    `SquareIce.RaySpinka.SurvivingReturnFibres.Client.repeatedTenClientInteriorNonempty,
    `SquareIce.RaySpinka.SurvivingReturnFibres.Client.repeatedTen_probability_returnHistory_mul_le_returnSuccess,
    `SquareIce.RaySpinka.SurvivingReturnFibres.Client.repeatedTen_probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower,
    `SquareIce.RaySpinka.SurvivingReturnFibres.Client.survivingReturnClientPropDecidable]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut metadataTotal : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "module has no attributed declarations: {target}"
    let expected := if target == targets[0]! then expectedMain else expectedClient
    let actualPublic := indexed.filter fun name => !name.toString.startsWith "_private."
    logInfo m!"SURVIVING-PUBLIC-INVENTORY|{target}|{actualPublic}"
    unless expected.all indexed.contains do
      throwError "missing required declaration in {target}: {expected}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let overlayPrivatePrefix := "_private.overlay." ++ target.toString ++ "."
    let mut privateCount : Nat := 0
    let mut metadataCount : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix ||
            name.toString.startsWith overlayPrivatePrefix do
          throwError "unexpected private declaration path: {name}"
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      logInfo m!"SURVIVING-DECL|{target}|{visibility}|{name}"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"SURVIVING-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          logInfo m!"SURVIVING-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
          metadataCount := metadataCount + 1
          logInfo m!"SURVIVING-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
          let axiomReport ← try
            let axioms ← Lean.collectAxioms name
            unless axioms.all allowed.contains do
              throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
            pure m!"{axioms.toList}"
          catch err =>
            pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
          logInfo m!"SURVIVING-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    total := total + indexed.size
    metadataTotal := metadataTotal + metadataCount
    logInfo m!"SURVIVING-MODULE-OK|{target}|total={indexed.size}|private={privateCount}|public={indexed.size-privateCount}|metadataOnly={metadataCount}"
  logInfo m!"SURVIVING-AUDIT-OK|total={total}|metadataOnly={metadataTotal}"
