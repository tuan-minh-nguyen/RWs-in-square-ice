import SquareIce.Analysis.NonperiodicDualSkewCovariance
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.Analysis.NonperiodicWalkEnergy.walkDualEnergy_evenLift_le_of_baseCovariance_le
#check @SquareIce.Analysis.NonperiodicWalkEnergy.dualSkewEnergy_eq_two_mul_walkDualEnergy_skew_reversibleMinimizer
#check @SquareIce.Analysis.NonperiodicWalkEnergy.dualSkewEnergy_eq_two_tsum_baseCovariance_skew_reversibleMinimizer
#check @SquareIce.Analysis.NonperiodicWalkEnergy.dualSkewEnergy_le_of_skew_baseCovariance_le

/-- Full dynamic signature and axiom audit for every module-index entry.
Canonical private and generated declarations are included.  Compiler-index
metadata without `ConstantInfo` is reported explicitly; `collectAxioms` is
still attempted and any unavailable metadata is counted rather than hidden. -/
elab "audit_nonperiodic_dual_skew_covariance " mod:ident : command => do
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
    `SquareIce.Analysis.NonperiodicWalkEnergy.walkDualEnergy_evenLift_le_of_baseCovariance_le,
    `SquareIce.Analysis.NonperiodicWalkEnergy.dualSkewEnergy_eq_two_mul_walkDualEnergy_skew_reversibleMinimizer,
    `SquareIce.Analysis.NonperiodicWalkEnergy.dualSkewEnergy_eq_two_tsum_baseCovariance_skew_reversibleMinimizer,
    `SquareIce.Analysis.NonperiodicWalkEnergy.dualSkewEnergy_le_of_skew_baseCovariance_le
  ]
  unless expected.all indexed.contains do
    throwError "A required covariance declaration is missing from {module}"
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
        logInfo m! "DUAL_SKEW_SIGNATURE|{module}|{visibility}|{declaration}|{info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifactCount := artifactCount + 1
        logInfo m! "DUAL_SKEW_COMPILER_ARTIFACT_NO_CONSTANT_INFO|{module}|{visibility}|{declaration}|signatureUnavailable=true"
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
    logInfo m! "DUAL_SKEW_COLLECT_AXIOMS|{module}|{visibility}|{declaration}|{axiomReport}"
  logInfo m! "DUAL_SKEW_AUDIT_OK|{module}"
  logInfo m! "DUAL_SKEW_AUDIT_COUNTS|total={indexed.size}|publicGenerated={publicCount}|private={privateCount}|compilerArtifacts={artifactCount}|compilerArtifactAxiomMetadataUnavailable={artifactAxiomFailureCount}"

audit_nonperiodic_dual_skew_covariance SquareIce.Analysis.NonperiodicDualSkewCovariance
