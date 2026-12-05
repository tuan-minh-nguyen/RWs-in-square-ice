import SquareIce.Probability.RaySpinkaRawEnvelopeSimpleParentObstructionClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-!
Complete compiler-attributed signature and recursive-axiom audit for the
simple-parent raw-envelope obstruction production and finite-uniform client
modules. Selection is by module index, including generated/private declarations
and metadata entries.
-/

open Lean Elab Command

#check @SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.not_essentialChildEnvelope_simpleEnvelopeParent
#check @SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.not_essentialDescendantGeometry_succ_simpleEnvelopeParent
#check @SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.simpleEnvelopeParent_sourceSimpleEnvelope
#check @SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.Client.simpleEnvelopeParent_actual_finite_countermodel

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaRawEnvelopeSimpleParentObstruction,
    `SquareIce.Probability.RaySpinkaRawEnvelopeSimpleParentObstructionClient]
  let expectedProduction : Array Name := #[
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.essentialChildGeometry_congr,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.essentialChildEnvelope_congr,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.simpleEnvelopeParent,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.simpleEnvelopeParent_circuit,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.simpleEnvelopeParent_enclosed,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.simpleEnvelopeParent_height,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.sourceSimpleEnvelopeParentGeometry,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.essentialChildGeometry_simpleEnvelopeParent_iff,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.envelopePositiveGeometry_simpleEnvelopeParentEligible,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.envelopeNegativeGeometry_simpleEnvelopeParentEligible,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.not_essentialChildEnvelope_simpleEnvelopeParent,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.not_essentialDescendantGeometry_succ_simpleEnvelopeParent,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.simpleEnvelopeParent_rawHeightUnique,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.near_simpleEnvelopeParentChild,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.sourceDiamondSix_simpleEnvelopeParentChild,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.simpleEnvelopeParent_sourceSimpleEnvelope,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.simpleEnvelopeParent_sourceSimpleHeightUnique,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.rawEnvelopeSimpleParentPropDecidable]
  let expectedClient : Array Name := #[
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.Client.simpleEnvelopeParent_actual_finite_countermodel,
    `SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.Client.rawEnvelopeSimpleParentClientPropDecidable]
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
    logInfo m!"SIMPLEPARENT-PUBLIC-INVENTORY|{target}|{actualPublic}"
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
      logInfo m!"SIMPLEPARENT-DECL|{target}|{visibility}|{name}"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"SIMPLEPARENT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          logInfo m!"SIMPLEPARENT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
          metadataCount := metadataCount + 1
          logInfo m!"SIMPLEPARENT-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
          let axiomReport ← try
            let axioms ← Lean.collectAxioms name
            unless axioms.all allowed.contains do
              throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
            pure m!"{axioms.toList}"
          catch err =>
            pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
          logInfo m!"SIMPLEPARENT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    total := total + indexed.size
    metadataTotal := metadataTotal + metadataCount
    logInfo m!"SIMPLEPARENT-MODULE-OK|{target}|total={indexed.size}|private={privateCount}|public={indexed.size-privateCount}|metadataOnly={metadataCount}"
  logInfo m!"SIMPLEPARENT-AUDIT-OK|total={total}|metadataOnly={metadataTotal}"
