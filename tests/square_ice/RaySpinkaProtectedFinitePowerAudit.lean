import SquareIce
import SquareIce.Probability.RaySpinkaProtectedFinitePowerClient

set_option warningAsError true

/-!
Full signature and axiom audit for the protected enclosure/iteration package.
The namespace-prefix enumeration includes public, local/private and generated
constants, including equation declarations and compiler-generated recursors.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst
  let selected := names.filter fun n =>
    (`SquareIce.RaySpinka.ProtectedIteration).isPrefixOf n
  for n in selected do
    let some ci := env.find? n | continue
    let axioms ← collectAxioms n
    logInfo m!"DECL {n}\nFULL_SIGNATURE_AT {ci.type}\nCOLLECT_AXIOMS {axioms}"
  logInfo m!"DECLARATION_COUNT {selected.length}"
