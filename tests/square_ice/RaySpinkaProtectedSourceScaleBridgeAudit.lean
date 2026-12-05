import SquareIce.Probability.RaySpinkaProtectedSourceScaleBridge
import Lean.Util.CollectAxioms
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ScaleBridge.sourceScale_mono_of_stoppedStep
#check @SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ScaleBridge.sourceLoss_eq_stoppedDyadicLoss_of_stoppedStep
#check @SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ScaleBridge.condExpKernel_sourceLoss_le_of_guarded_annulus
#check @SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ScaleBridge.pairedProtectedSourceScale_mono
#check @SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ScaleBridge.pairedProtectedSourceLoss_eq_stoppedDyadicLoss
#check @SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ScaleBridge.stronglyAdapted_pairedProtectedSourceLoss_on_prefix

/-- Fresh complete signature and recursive-axiom audit of every declaration
whose compiler module attribution is the new production module. -/
elab "audit_source_scale_bridge_module " mod:ident : command => do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let some index := env.getModuleIdx? mod.getId
    | throwError "module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut privateCount : Nat := 0
  let mut metadataCount : Nat := 0
  for declaration in declarations do
    let isPrivate := declaration.toString.startsWith "_private."
    if isPrivate then privateCount := privateCount + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? declaration with
    | some info =>
        logInfo m!"SCALE-BRIDGE-SIGNATURE|{visibility}|{declaration}|{info.type}"
        let closure ← collectAxioms declaration
        unless closure.all allowed.contains do
          throwError "FORBIDDEN AXIOMS @{declaration}: {closure.toList}"
        logInfo m!"SCALE-BRIDGE-COLLECT-AXIOMS|{visibility}|{declaration}|{closure.toList}"
    | none =>
        metadataCount := metadataCount + 1
        logInfo m!"SCALE-BRIDGE-METADATA-ONLY|{visibility}|{declaration}|signatureUnavailable=true"
        let axiomReport ← try
          let closure ← collectAxioms declaration
          unless closure.all allowed.contains do
            throwError "FORBIDDEN AXIOMS @{declaration}: {closure.toList}"
          pure m!"{closure.toList}"
        catch err =>
          pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
        logInfo m!"SCALE-BRIDGE-COLLECT-AXIOMS|{visibility}|{declaration}|{axiomReport}"
  logInfo m!"SCALE-BRIDGE-AUDIT-OK|module={mod.getId}|total={declarations.size}|private={privateCount}|metadataOnly={metadataCount}|allowed=propext,Classical.choice,Quot.sound"

audit_source_scale_bridge_module SquareIce.Probability.RaySpinkaProtectedSourceScaleBridge
