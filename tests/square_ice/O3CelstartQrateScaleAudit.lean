import SquareIce.Components.O3CelstartQrateScale
import Lean.Util.CollectAxioms

/-! Complete dynamic declaration and axiom audit for the explicit celstart
scale module.  Compiler artifacts without `ConstantInfo` are named rather
than silently omitted. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_two_pow_div_two_pow
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_two_pow_div_two_pow
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_two_pow_div_two_pow_le_of_rpow_le
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_two_pow_div_two_pow_le_of_rpow_le
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.rpow_log_sub_log_two_le_log_two_pow_div
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.rpow_log_sub_log_two_le_log_two_pow_div
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_pos_dyadic_rpow_band
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_pos_dyadic_rpow_band
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_unitDyadicRatio
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_unitDyadicRatio
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_unitDyadicRatio_le_log
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_unitDyadicRatio_le_log
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logWidth_qrateCompatible
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logWidth_qrateCompatible
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logarithmicBand
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logarithmicBand

open Lean Elab Command

/-- Audit every declaration attributed by the compiler to the candidate module,
not only the eight authored declarations. -/
elab "audit_celstart_qrate_scale " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "Candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {module}"
  let isPrivate := fun name : Name => name.toString.startsWith "_private."
  let privatePrefix := "_private." ++ module.toString ++ "."
  let expected : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_two_pow_div_two_pow,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_two_pow_div_two_pow_le_of_rpow_le,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.rpow_log_sub_log_two_le_log_two_pow_div,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_pos_dyadic_rpow_band,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_unitDyadicRatio,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.log_unitDyadicRatio_le_log,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logWidth_qrateCompatible,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logarithmicBand
  ]
  unless expected.all declarations.contains do
    throwError "A required explicit-scale declaration is missing"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut publicGeneratedCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifactCount : Nat := 0
  for declaration in declarations do
    if isPrivate declaration then
      privateCount := privateCount + 1
      unless declaration.toString.startsWith privatePrefix do
        throwError "Noncanonical private declaration: {declaration}"
    else
      publicGeneratedCount := publicGeneratedCount + 1
    match fullEnv.find? declaration with
    | some info => logInfo m!"FULL_SIGNATURE @{declaration} : {info.type}"
    | none =>
        artifactCount := artifactCount + 1
        logInfo m!"COMPILER_ARTIFACT_NO_CONSTANT_INFO @{declaration}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {declaration}: {axioms.toList}"
    logInfo m!"PRINT_AXIOMS {declaration}: {axioms.toList}"
  unless privateCount == 0 do
    throwError "Unexpected private declarations in explicit-scale module: {privateCount}"
  logInfo m!"CELSTART_QRATE_SCALE_AUDIT_OK module={module}"
  logInfo m!"declarations={declarations.size} authored={expected.size} publicGenerated={publicGeneratedCount} private={privateCount} compilerArtifacts={artifactCount}"

audit_celstart_qrate_scale SquareIce.Components.O3CelstartQrateScale
