import SquareIce.TorusLimit.ExposedStartFibreObstruction
import Lean

open Lean Elab Command

/- Exact nonempty module scan, including compiler-generated declarations.
Adapted from the canonical verifier's `collectAxioms` pattern. -/
elab "audit_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}; only permitted axioms occur"

audit_module_axioms SquareIce.TorusLimit.ExposedStartFibreObstruction
