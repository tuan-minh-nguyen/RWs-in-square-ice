import SquareIce
import SquareIce.Probability.RaySpinkaPairedAdaptiveRecursionClient

set_option warningAsError true

/-!
Full signature and axiom audit.  The namespace prefix test deliberately
includes public, local/private, and compiler-generated declarations, including
constructors, projections, recursors, `_proof_*`, `.match_*`, and `.eq_def`.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst
  let selected := names.filter fun n =>
    (`SquareIce.RaySpinka.PairedAdaptiveRecursion).isPrefixOf n
  for n in selected do
    let some ci := env.find? n | continue
    let axioms ← collectAxioms n
    logInfo m!"DECL {n}\nFULL_SIGNATURE_AT {ci.type}\nCOLLECT_AXIOMS {axioms}"
  logInfo m!"DECLARATION_COUNT {selected.length}"
