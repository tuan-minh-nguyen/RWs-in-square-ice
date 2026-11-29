import SquareIce.TorusLimit.ProjectedSignedAssociation
import Lean
open Lean Elab Command

/- Adapted from the canonical verifier at commit
`ec8ba5032b41d07f4ee33b0058542a3ac4ea3511`, path
`tests/square_ice/DKKLMLemma18_5TransportAxiomScan.lean`, Apache-2.0. -/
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

audit_module_axioms SquareIce.TorusLimit.ProjectedSignedAssociation
