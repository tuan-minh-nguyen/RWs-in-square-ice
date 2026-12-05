import SquareIce.Probability.RaySpinkaMaximalDomainCommonInteriorClient
import Lean.Util.CollectAxioms

/-! Compiler-attributed full-signature and recursive proof-closure audit for
all four introduced or repaired mathematical modules, including private and
generated declarations. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

elab "audit_o1_selection_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "module is not imported: {mod.getId}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "module has no declarations: {mod.getId}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut signatures : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  for name in declarations do
    if name.toString.startsWith "_private." then
      privateCount := privateCount + 1
    match fullEnv.find? name with
    | some info =>
      signatures := signatures + 1
      logInfo m!"DYNAMIC-SIGNATURE {name} : {info.type}"
    | none =>
      artifacts := artifacts + 1
      logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden proof closure for {name}: {axioms}"
    logInfo m!"COLLECT-AXIOMS {name} : {axioms.toList}"
  logInfo m!"DYNAMIC-AUDIT-OK module={mod.getId}; total={declarations.size}; signatures={signatures}; private={privateCount}; compilerArtifactsWithoutConstantInfo={artifacts}"

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Probability.RaySpinkaMaximalDomainCommonInteriorClient
  let some index := env.getModuleIdx? target
    | throwError "client module is not imported"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none)
  let expected : Array Name := #[
    `SquareIce.RaySpinka.MaximalDomainCommonInteriorClient.selectionReveal_bind_posterior,
    `SquareIce.RaySpinka.MaximalDomainCommonInteriorClient.commonInteriorSplice,
    `SquareIce.RaySpinka.MaximalDomainCommonInteriorClient.commonInteriorSplice_selection_fst,
    `SquareIce.RaySpinka.MaximalDomainCommonInteriorClient.commonInteriorSplice_selection_snd,
    `SquareIce.RaySpinka.MaximalDomainCommonInteriorClient.commonInteriorSplice_retained_fst,
    `SquareIce.RaySpinka.MaximalDomainCommonInteriorClient.commonInteriorSplice_retained_snd,
    `SquareIce.RaySpinka.MaximalDomainCommonInteriorClient.commonInteriorSplice_normalized,
    `SquareIce.RaySpinka.MaximalDomainCommonInteriorClient.commonInteriorSplice_colors]
  unless expected.all declarations.contains do
    throwError "a required new client declaration is missing"

audit_o1_selection_module SquareIce.Probability.RaySpinkaSignedExteriorSplice
audit_o1_selection_module SquareIce.Probability.RaySpinkaSearchExteriorPosterior
audit_o1_selection_module SquareIce.Probability.RaySpinkaMaximalDomainSelectionFibre
audit_o1_selection_module SquareIce.Probability.RaySpinkaMaximalDomainCommonInteriorClient
