import SquareIce.InfiniteVolume.NativeO3WeakQlocal
import Lean.Util.CollectAxioms

/-! Dynamic signature and axiom audit for every declaration attributed by the
compiler to `NativeO3WeakQlocal`.  Missing module metadata and missing
`ConstantInfo` are reported as such; neither case is silently discarded. -/

set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.InfiniteVolume.NativeO3WeakQlocal
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.InfiniteVolume.NativeO3WeakQlocal.forwardGradient,
    `SquareIce.InfiniteVolume.NativeO3WeakQlocal.divergenceTestStencil,
    `SquareIce.InfiniteVolume.NativeO3WeakQlocal.sum_mul_backwardDifference_eq_forwardGradient,
    `SquareIce.InfiniteVolume.NativeO3WeakQlocal.sum_mul_divergence_eq_forwardGradient,
    `SquareIce.InfiniteVolume.NativeO3WeakQlocal.augmentedLocalDensity_weak,
    `SquareIce.InfiniteVolume.NativeO3WeakQlocal.canonicalExtendedDensity_weak]
  unless expected.all declarations.contains do
    throwError "a required weak qlocal declaration is missing"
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
      logInfo m!"DYNAMIC-SIGNATURE {name} : {info.type}"
    | none =>
      artifacts := artifacts + 1
      logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"COLLECT-AXIOMS {name} : {axioms.toList}"
  logInfo m!"DYNAMIC-AUDIT-OK module={target}; total={declarations.size}; publicGenerated={publicGenerated}; private={privateCount}; compilerArtifactsWithoutConstantInfo={artifacts}"
