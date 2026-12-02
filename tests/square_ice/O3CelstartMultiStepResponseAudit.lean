import SquareIce.Components.O3CelstartMultiStepResponse
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index inventory for the finite changing-datum
iteration of the joint `celstart` response.  Every compiler-attributed
declaration is checked, including private/generated entries; index metadata
lacking `ConstantInfo` is reported instead of being silently discarded. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartStepScale
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartStepResponse
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartStepOldResponse
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartStepSourceBudget
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_jointResponse_unitDyadic_multiStep

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.O3CelstartMultiStepResponse
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartStepScale,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartStepResponse,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartStepOldResponse,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartStepSourceBudget,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_jointResponse_unitDyadic_multiStep
  ]
  unless expected.all declarations.contains do
    throwError "a required multi-step celstart declaration is missing"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  for name in declarations do
    if name.toString.startsWith "_private." then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? name with
    | some info =>
      logInfo m!"FULL-SIGNATURE @{name} : {info.type}"
    | none =>
      artifacts := artifacts + 1
      logInfo m!"COMPILER-INDEX-METADATA-NO-CONSTANT-INFO @{name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden dependencies for {name}: {axioms}"
    logInfo m!"COLLECT-AXIOMS {name} : {axioms.toList}"
  logInfo m!"MULTISTEP-CELSTART-DYNAMIC-AUDIT-OK module={target}; total={declarations.size}; authored={expected.size}; publicGenerated={publicGenerated}; private={privateCount}; compilerIndexMetadataWithoutConstantInfo={artifacts}"
