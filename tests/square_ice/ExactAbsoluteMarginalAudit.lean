import SquareIce.Probability.RaySpinkaExactAbsoluteMarginalClient
import Lean.Util.CollectAxioms

/-! Dynamic recursive axiom and full-signature audit for every declaration
attributed by the compiler to the three candidate dependencies and the new
client.  This includes private and generated declarations. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

elab "audit_o1_exact_marginal_module " mod:ident : command => do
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
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"COLLECT-AXIOMS {name} : {axioms.toList}"
  logInfo m!"DYNAMIC-AUDIT-OK module={mod.getId}; total={declarations.size}; signatures={signatures}; private={privateCount}; compilerArtifactsWithoutConstantInfo={artifacts}"

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Probability.RaySpinkaExactAbsoluteMarginalClient
  let some index := env.getModuleIdx? target
    | throwError "client module is not imported"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none)
  let expected : Array Name := #[
    `SquareIce.RaySpinka.ExactAbsoluteObservation.exactAbsoluteLaw,
    `SquareIce.RaySpinka.ExactAbsoluteObservation.exactAbsoluteLaw_expect,
    `SquareIce.RaySpinka.ExactAbsoluteObservation.exactAbsoluteLaw_apply_toReal,
    `SquareIce.RaySpinka.ExactAbsoluteObservation.boundedProfileAt,
    `SquareIce.RaySpinka.ExactAbsoluteObservation.boundedProfileAt_absoluteOfSignedHom,
    `SquareIce.RaySpinka.ExactAbsoluteObservation.nextValueLaw_eq_map_exactAbsoluteLaw,
    `SquareIce.RaySpinka.ExactAbsoluteObservation.exists_nextValue_orderedPMF_exactAbsoluteLaw]
  unless expected.all declarations.contains do
    throwError "a required new client declaration is missing"

audit_o1_exact_marginal_module SquareIce.Probability.RaySpinkaObservationQuantile
audit_o1_exact_marginal_module SquareIce.Probability.RaySpinkaExactAbsoluteObservation
audit_o1_exact_marginal_module SquareIce.Probability.RaySpinkaExactOrderedObservation
audit_o1_exact_marginal_module SquareIce.Probability.RaySpinkaExactAbsoluteMarginalClient
