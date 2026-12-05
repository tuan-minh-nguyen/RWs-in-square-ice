import SquareIce.Probability.RaySpinkaCoherentProtectedObstructionClient
import Lean.Util.CollectAxioms
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.RaySpinka.CoherentProtectedProcess.negativeFlatSample_charged_mass_ne_zero
#check @SquareIce.RaySpinka.CoherentProtectedProcess.negativeFlatSample_colors_ne
#check @SquareIce.RaySpinka.CoherentProtectedProcess.not_twoSearchCommonCap_commonAgreement
#check @SquareIce.RaySpinka.CoherentProtectedProcess.not_twoSearchCommonCap_sourceColorAgreement
#check @SquareIce.RaySpinka.CoherentProtectedProcess.Client.negativeFlatSample_actualSource_mass_and_disagreement
#check @SquareIce.RaySpinka.CoherentProtectedProcess.Client.no_twoSearchCommonCap_protectedHistoryInput_actualSource

/-- Complete compiler-attributed signature and recursive axiom inventory for
one requested module, including public, generated/private and metadata entries. -/
elab "audit_coherent_protected_module " mod:ident : command => do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := mod.getId
  let some index := env.getModuleIdx? target
    | throwError "module is not imported: {target}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "module has no attributed declarations: {target}"
  let mainRequired : Array Name := #[
    `SquareIce.RaySpinka.CoherentProtectedProcess.negativeAlternatingHeight,
    `SquareIce.RaySpinka.CoherentProtectedProcess.chargedHeightColor,
    `SquareIce.RaySpinka.CoherentProtectedProcess.chargedHeightColor_toAmbient,
    `SquareIce.RaySpinka.CoherentProtectedProcess.toAmbient_injective,
    `SquareIce.RaySpinka.CoherentProtectedProcess.sourceColorOfAmbient,
    `SquareIce.RaySpinka.CoherentProtectedProcess.sourceColorOfAmbient_toAmbient,
    `SquareIce.RaySpinka.CoherentProtectedProcess.positiveLowObservation_apply_of_mem,
    `SquareIce.RaySpinka.CoherentProtectedProcess.positiveHighObservation_apply_of_mem,
    `SquareIce.RaySpinka.CoherentProtectedProcess.twoSearchCommonCapSuccess,
    `SquareIce.RaySpinka.CoherentProtectedProcess.flatHistoryColors,
    `SquareIce.RaySpinka.CoherentProtectedProcess.historySourceColors,
    `SquareIce.RaySpinka.CoherentProtectedProcess.negativeFlatSample,
    `SquareIce.RaySpinka.CoherentProtectedProcess.negativeFlatSample_charged_mass_ne_zero,
    `SquareIce.RaySpinka.CoherentProtectedProcess.negativeFlatSample_twoSearchCommonCapSuccess,
    `SquareIce.RaySpinka.CoherentProtectedProcess.negativeFlatSample_colors_ne,
    `SquareIce.RaySpinka.CoherentProtectedProcess.negativeFlatSample_sourceColors_ne,
    `SquareIce.RaySpinka.CoherentProtectedProcess.not_twoSearchCommonCap_commonAgreement,
    `SquareIce.RaySpinka.CoherentProtectedProcess.not_twoSearchCommonCap_sourceColorAgreement]
  let clientRequired : Array Name := #[
    `SquareIce.RaySpinka.CoherentProtectedProcess.Client.negativeFlatSample_actualSource_mass_and_disagreement,
    `SquareIce.RaySpinka.CoherentProtectedProcess.Client.no_twoSearchCommonCap_protectedHistoryInput_actualSource]
  let required := if target == `SquareIce.Probability.RaySpinkaCoherentProtectedObstructionClient
    then clientRequired else mainRequired
  unless required.all declarations.contains do
    throwError "missing required declaration in {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut privateCount : Nat := 0
  let mut metadataCount : Nat := 0
  for name in declarations do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then privateCount := privateCount + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "FORBIDDEN AXIOMS|{name}|{axioms.toList}"
        logInfo m!"AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    | none =>
        metadataCount := metadataCount + 1
        logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
        let axiomReport ← try
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "FORBIDDEN AXIOMS|{name}|{axioms.toList}"
          pure m!"{axioms.toList}"
        catch err =>
          pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
        logInfo m!"AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
  logInfo m!"AUDITED_MODULE|{target}|DECLARATIONS={declarations.size}|PRIVATE={privateCount}|PUBLIC_OR_GENERATED={declarations.size-privateCount}|METADATA_ONLY={metadataCount}"

audit_coherent_protected_module SquareIce.Probability.RaySpinkaCoherentProtectedObstruction
audit_coherent_protected_module SquareIce.Probability.RaySpinkaCoherentProtectedObstructionClient
