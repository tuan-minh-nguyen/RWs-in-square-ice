import SquareIce.Analysis.B2A2MassZeroRawPhaseApproximation
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_firstFamilyB2A2_zero_mass
#check @SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_b2A2TorusMultiplication_zero_mass
#check @SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_b2A2MultiplierOperator_zero_mass
#check @SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_phaseMultiplier
#check @SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_massivePhaseMultiplier_zero_mass

/-- Complete dynamic signature and axiom audit of every compiler-index entry
attributed to the new module.  Canonical private/generated entries are kept;
metadata-only entries are labelled and any failed axiom lookup is counted. -/
elab "audit_b2a2_masszero_raw_phase_approximation " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "Candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then throwError "Module has no attributed entries: {module}"
  let expected : Array Name := #[
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.firstFamilyB2A2_eq_zero_of_massiveLambda_eq_zero,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_firstFamilyB2A2_zero_mass,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_b2A2SymbolTorus_zero_mass,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_b2A2SymbolTorus_zero_mass_seq,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_b2A2TorusMultiplication_zero_mass,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_b2A2MultiplierOperator_zero_mass,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_phaseMultiplier,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.massivePhaseMultiplier,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.massivePhaseMultiplier_zero,
    `SquareIce.MassiveMultiplier.MassZeroRawPhaseApproximation.tendsto_massivePhaseMultiplier_zero_mass
  ]
  unless expected.all indexed.contains do
    throwError "A required raw/phase approximation declaration is missing from {module}"
  let privatePrefix := "_private." ++ module.toString ++ "."
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifactCount : Nat := 0
  let mut artifactAxiomFailureCount : Nat := 0
  for declaration in indexed do
    let isPrivate := declaration.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless declaration.toString.startsWith privatePrefix do
        throwError "Noncanonical private declaration: {declaration}"
    else
      publicCount := publicCount + 1
    let visibility := if isPrivate then "private" else "publicGenerated"
    match fullEnv.find? declaration with
    | some info =>
        logInfo m! "RAW_PHASE_SIGNATURE|{module}|{visibility}|{declaration}|{info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifactCount := artifactCount + 1
        logInfo m! "RAW_PHASE_COMPILER_ARTIFACT_NO_CONSTANT_INFO|{module}|{visibility}|{declaration}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "Forbidden axioms in {declaration}: {axioms.toList}"
      pure m! "{axioms.toList}"
    catch err =>
      if (fullEnv.find? declaration).isSome then
        throwError "collectAxioms failed for declared constant {declaration}: {err.toMessageData}"
      artifactAxiomFailureCount := artifactAxiomFailureCount + 1
      pure m! "UNAVAILABLE_COMPILER_ARTIFACT: {err.toMessageData}"
    logInfo m! "RAW_PHASE_COLLECT_AXIOMS|{module}|{visibility}|{declaration}|{axiomReport}"
  logInfo m! "RAW_PHASE_AUDIT_OK|{module}"
  logInfo m! "RAW_PHASE_AUDIT_COUNTS|total={indexed.size}|publicGenerated={publicCount}|private={privateCount}|compilerArtifacts={artifactCount}|compilerArtifactAxiomMetadataUnavailable={artifactAxiomFailureCount}"

audit_b2a2_masszero_raw_phase_approximation SquareIce.Analysis.B2A2MassZeroRawPhaseApproximation
