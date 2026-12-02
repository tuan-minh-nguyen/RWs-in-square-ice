import SquareIce.Analysis.B2A2MassZeroNonperiodicCovariance
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true
set_option warningAsError true

/-! Complete dynamic signature and axiom audit of the new nonperiodic raw
covariance module.  The compiler module index, not a hand-written whitelist,
drives the enumeration.  Private/generated entries are included and metadata
entries lacking `ConstantInfo` are explicitly labelled rather than omitted. -/

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Analysis.B2A2MassZeroNonperiodicCovariance
  let some index := env.getModuleIdx? target
    | throwError "new module is not imported: {target}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "no declarations attributed to {target}"
  let expected : Array Name := #[
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.characterMultiplication,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.characterMultiplication_mFourierLp,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.massZeroB2A2TorusMultiplication_character_comm,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.rawTranslation,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.rawTranslation_single,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.rawTranslation_apply,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.rawTranslation_massZeroB2A2MultiplierOperator,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.massZeroB2A2MultiplierOperator_rawTranslation_apply,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.kernelConvolution_periodicB2A2_zero_rawTranslation,
    `SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.norm_rawTranslation]
  unless expected.all declarations.contains do
    throwError "a required covariance declaration is missing"
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut total : Nat := 0
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  for declaration in declarations do
    if declaration.toString.startsWith "_private." then
      privateCount := privateCount + 1
      unless declaration.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {declaration}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? declaration with
    | some info =>
      logInfo m!"FULL_SIGNATURE @{declaration} : {info.type}"
    | none =>
      artifacts := artifacts + 1
      logInfo m!"COMPILER_ARTIFACT_NO_CONSTANT_INFO @{declaration}"
    let axioms ← Lean.collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {declaration}: {axioms.toList}"
    logInfo m!"COLLECT_AXIOMS {declaration}: {axioms.toList}"
    total := total + 1
  logInfo m!"MODULE_AUDIT_COUNT {target}: {declarations.size}"
  logInfo m!"DYNAMIC_AUDIT_OK module={target}; total={total}; publicGenerated={publicGenerated}; private={privateCount}; compilerArtifactsWithoutConstantInfo={artifacts}"

#print axioms SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.rawTranslation_massZeroB2A2MultiplierOperator
#print axioms SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.rawTranslation_apply
#print axioms SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.massZeroB2A2MultiplierOperator_rawTranslation_apply
#print axioms SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.kernelConvolution_periodicB2A2_zero_rawTranslation
#print axioms SquareIce.MassiveMultiplier.MassZeroNonperiodicCovariance.norm_rawTranslation
