import SquareIce.Components.O1SmallExponentIncrementTail
import Lean.Util.CollectAxioms

open Lean Elab Command
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true
set_option warningAsError true

/-- Dynamically audit every declaration attributed to a source module,
including private and compiler-generated declarations. -/
elab "audit_g_module " mod:ident : command => do
  let env ← getEnv
  let target := mod.getId
  let some index := env.getModuleIdx? target
    | throwError "missing imported G module: {target}"
  let names := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if names.isEmpty then
    throwError "empty declaration audit for {target}"
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut metadata : Nat := 0
  for name in names do
    match fullEnv.find? name with
    | some info =>
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError m!"forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"G_SIGNATURE {name} : {info.type}"
      logInfo m!"G_AXIOMS {name} : {axioms.toList}"
      count := count + 1
    | none =>
      logInfo m!"G_CODEGEN_EXTRA {name}"
      metadata := metadata + 1
  if count == 0 then
    throwError "empty recovered declaration audit for {target}"
  logInfo m!"G_AUDIT_OK module={target} declarations={count} metadata={metadata}"

audit_g_module SquareIce.Components.O1AEPhysicalCountMoments
audit_g_module SquareIce.Components.O1SmallExponentIncrementTail
