import SquareIce.Analysis.B2A2MassZeroSpectralStrong
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.norm_convolution_sq_eq_integral_normSq
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.cauchySeq_convolution_of_spectral
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.cauchySeq_streamGradientTwo_one_spectral
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.cauchySeq_streamGradientTwo_three_spectral
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_strong_massZero_southwest_spectral
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_strong_massZero_north_spectral
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.tendsto_massZeroSouthwestStrongLimit
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.tendsto_massZeroNorthStrongLimit
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.norm_massZeroSouthwestStrongLimit_le
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.norm_massZeroNorthStrongLimit_le
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_strong_massZero_southwest_of_finiteCovariance
#check @SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_strong_massZero_north_of_finiteCovariance

/-- Complete dynamic signature and axiom audit of every compiler-index entry
attributed to the new module. Canonical private/generated entries are kept;
metadata-only entries are labelled and every entry is sent to collectAxioms. -/
elab "audit_b2a2_masszero_spectral_strong " mod:ident : command => do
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
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.inner_translate_lattice,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.periodicContinuousMap2,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.periodicContinuousMap2_coe,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.periodicContinuousMap2_representative,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.b2A2ContinuousSymbol,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.b2A2ContinuousSymbol_apply,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.mFourierCoeff_b2A2ContinuousSymbol,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.coefficientTransform_periodicB2A2Lattice,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.character_neg_argument,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.coefficientTransform_reflect,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.coefficientTransform_smoothB2A2,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.coefficientTransform_reflectedB2A2,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.coefficientTransform_streamGradientTwo_one,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.coefficientTransform_streamGradientTwo_three,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.summable_covariance_product,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.inner_convolution_convolution_eq_tsum,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.integral_conj_coefficientTransform_mul_eq_tsum,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.inner_convolution_convolution_eq_spectralIntegral,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.norm_convolution_sq_eq_spectralIntegral,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.norm_convolution_sq_eq_integral_normSq,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.norm_character_apply,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.cauchySeq_convolution_of_spectral,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.normSq_scaled_b2A2_sub_le,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.tendsto_scaled_b2A2_sub_zero,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.coefficientTransform_streamGradientTwo_one_sub,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.coefficientTransform_streamGradientTwo_three_sub,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.cauchySeq_streamGradientTwo_one_spectral,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.cauchySeq_streamGradientTwo_three_spectral,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_strong_massZero_southwest_spectral,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_strong_massZero_north_spectral,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.massZeroSouthwestStrongLimit,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.tendsto_massZeroSouthwestStrongLimit,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.norm_massZeroSouthwestStrongLimit_le,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.massZeroNorthStrongLimit,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.tendsto_massZeroNorthStrongLimit,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.norm_massZeroNorthStrongLimit_le,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_spectralMeasure_innerCovariance,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_strong_massZero_southwest_of_finiteCovariance,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.exists_strong_massZero_north_of_finiteCovariance
  ]
  unless expected.all indexed.contains do
    throwError "A required spectral strong declaration is missing from {module}"
  let covarianceModule := `SquareIce.Analysis.O2TranslationCovariance
  let some covarianceIndex := env.getModuleIdx? covarianceModule
    | throwError "The translation covariance module is not imported"
  let shared := #[
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.innerCovariance,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.positiveCovariance_innerCovariance,
    `SquareIce.MassiveMultiplier.MassZeroSpectralStrong.innerCovariance_neg
  ]
  unless shared.all (fun name => env.const2ModIdx.toArray.contains (name, covarianceIndex)) do
    throwError "A required covariance declaration is missing from {covarianceModule}"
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
        logInfo m! "SPECTRAL_STRONG_SIGNATURE|{module}|{visibility}|{declaration}|{info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifactCount := artifactCount + 1
        logInfo m! "SPECTRAL_STRONG_COMPILER_ARTIFACT_NO_CONSTANT_INFO|{module}|{visibility}|{declaration}|signatureUnavailable=true"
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
    logInfo m! "SPECTRAL_STRONG_COLLECT_AXIOMS|{module}|{visibility}|{declaration}|{axiomReport}"
  logInfo m! "SPECTRAL_STRONG_AUDIT_OK|{module}"
  logInfo m! "SPECTRAL_STRONG_AUDIT_COUNTS|total={indexed.size}|publicGenerated={publicCount}|private={privateCount}|compilerArtifacts={artifactCount}|compilerArtifactAxiomMetadataUnavailable={artifactAxiomFailureCount}"

audit_b2a2_masszero_spectral_strong SquareIce.Analysis.B2A2MassZeroSpectralStrong
