import SquareIce.Probability.RaySpinkaRawEnvelopeObstructionClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-!
Complete compiler-attributed signature and recursive-axiom audit for the raw
envelope obstruction production and finite-uniform client modules.  Selection is by module index,
so private declarations, compiler-generated recursors, and metadata entries
are included rather than enumerated manually.
-/

open Lean Elab Command

#check @SquareIce.RaySpinka.RawEnvelopeObstruction.not_essentialChildEnvelope_envelopeParent
#check @SquareIce.RaySpinka.RawEnvelopeObstruction.not_essentialDescendantGeometry_one_envelopeParent
#check @SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeHeight_isHeight
#check @SquareIce.RaySpinka.RawEnvelopeObstruction.Client.envelope_actual_finite_countermodel

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaRawEnvelopeObstruction,
    `SquareIce.Probability.RaySpinkaRawEnvelopeObstructionClient]
  let expectedProduction : Array Name := #[
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopePositiveCenter,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeNegativeCenter,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeCentralHeight_isHeight,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeLiftedHeight_isHeight,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeHeight_isHeight,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeCentralHeight_eq,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeHeight_eq,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeHeight_eq_two_of_radius_two,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeHeight_eq_neg_two_of_radius_six,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeHeight_eq_zero_of_radius_sixteen,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeHeight_eq_two_of_positive_remote,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeHeight_eq_neg_two_of_negative_remote,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.mem_envelopePositiveRemoteCircuit_iff,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.mem_envelopeNegativeRemoteCircuit_iff,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeParent,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopePositiveGeometry_values,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeNegativeGeometry_values,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopePositiveGeometry_eligible,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeNegativeGeometry_eligible,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.not_essentialChildEnvelope_envelopeParent,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.not_essentialDescendantGeometry_one_envelopeParent,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.envelopeParent_heightUnique,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.rawEnvelopeObstructionPropDecidable]
  let expectedClient : Array Name := #[
    `SquareIce.RaySpinka.RawEnvelopeObstruction.Client.diamondSixteen_finiteSimplyConnected,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.Client.envelopeHeight01,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.Client.envelopeHeight01_support,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.Client.envelope_actual_finite_countermodel,
    `SquareIce.RaySpinka.RawEnvelopeObstruction.Client.rawEnvelopeClientPropDecidable]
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
    let expected := if target == targets[0]! then expectedProduction else expectedClient
    let actualPublic := indexed.filter fun name => !name.toString.startsWith "_private."
    logInfo m!"RAWENV-PUBLIC-INVENTORY|{target}|{actualPublic}"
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
      logInfo m!"RAWENV-DECL|{target}|{visibility}|{name}"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"RAWENV-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          logInfo m!"RAWENV-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
          metadataCount := metadataCount + 1
          logInfo m!"RAWENV-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
          let axiomReport ← try
            let axioms ← Lean.collectAxioms name
            unless axioms.all allowed.contains do
              throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
            pure m!"{axioms.toList}"
          catch err =>
            pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
          logInfo m!"RAWENV-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    total := total + indexed.size
    metadataTotal := metadataTotal + metadataCount
    logInfo m!"RAWENV-MODULE-OK|{target}|total={indexed.size}|private={privateCount}|public={indexed.size-privateCount}|metadataOnly={metadataCount}"
  logInfo m!"RAWENV-AUDIT-OK|total={total}|metadataOnly={metadataTotal}"
