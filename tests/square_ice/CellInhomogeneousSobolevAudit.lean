import SquareIce.Analysis.CellInhomogeneousSobolev
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.chain_sq_le_mean_add_variation
#print axioms SquareIce.CellGrid.Rect.chain_sq_le_mean_add_variation
#check @SquareIce.CellGrid.Rect.vertexFourth_le_inhomogeneous_square
#print axioms SquareIce.CellGrid.Rect.vertexFourth_le_inhomogeneous_square
#check @SquareIce.CellGrid.Rect.chain_sq_le_mean_add_variation._simp_1_1
#print axioms SquareIce.CellGrid.Rect.chain_sq_le_mean_add_variation._simp_1_1

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open FiniteCell.Response.Grid
open FiniteCell FiniteCell.Grid
open SquareIce.CellMoserConvex

noncomputable section

/-- Independent verbatim restatement of the original chain-bound interface. -/
example {N : ℕ} (hN : 0 < N)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    f i ^ 2 ≤ (N : ℝ)⁻¹ *
      (∑ j : Fin (N + 1), coordWeight N j * f j ^ 2) +
      2 * chainAbsSquareIncrement f := by
  exact chain_sq_le_mean_add_variation hN f i

/-- Independent verbatim restatement of the original square-bound interface. -/
example (U : Rect) (hU : U.m = U.n)
    (f : Vertex U → ℝ) :
    vertexFourth U f ≤
      2 * (U.m : ℝ)⁻¹ ^ 2 * vertexSq U f ^ 2 +
      32 * vertexSq U f * unnormalizedEnergy U (gradient U f) := by
  exact vertexFourth_le_inhomogeneous_square U hU f

end

end SquareIce.CellGrid.Rect

open Lean Elab Command

-- Select both public roots and all generated companions, plus the complete
-- canonical compiler-private module prefix.  Required-name and nonempty guards
-- prevent a stale prefix or an empty private query from passing silently.
run_cmd do
  let env ← getEnv
  let publicRoots : Array String := #[
    "SquareIce.CellGrid.Rect.chain_sq_le_mean_add_variation",
    "SquareIce.CellGrid.Rect.vertexFourth_le_inhomogeneous_square"]
  let publicDecls := env.constants.fold (init := #[]) fun decls name info =>
    if publicRoots.contains name.toString || publicRoots.any (fun root =>
        name.toString.startsWith (root ++ ".")) then
      decls.push (name, info)
    else
      decls
  unless publicDecls.size ≥ publicRoots.size do
    throwError "Missing public declarations: found only {publicDecls.size}"
  for root in publicRoots do
    unless publicDecls.any (fun entry => entry.1.toString == root) do
      throwError "Missing required public declaration {root}"
  for (name, info) in publicDecls do
    let axioms ← collectAxioms name
    logInfo m!"AUDITED_PUBLIC @{name} : {info.type}"
    logInfo m!"AUDITED_PUBLIC_AXIOMS {name}: {axioms.toList}"
    for axiomName in axioms do
      unless axiomName == ``propext || axiomName == ``Classical.choice ||
          axiomName == ``Quot.sound do
        throwError "Nonstandard axiom {axiomName} in {name}"
  let privateDecls := env.constants.fold (init := #[]) fun decls name info =>
    if name.toString.startsWith
        "_private.SquareIce.Analysis.CellInhomogeneousSobolev." then
      decls.push (name, info)
    else
      decls
  unless privateDecls.size > 0 do
    throwError "Empty canonical private declaration inventory"
  unless privateDecls.any (fun entry =>
      entry.1.toString.contains "chain_square_sub_zero_abs_le") do
    let found := privateDecls.map (fun entry => entry.1)
    throwError "Missing private chain helper; found {found}"
  for (name, info) in privateDecls do
    let axioms ← collectAxioms name
    logInfo m!"AUDITED_PRIVATE @{name} : {info.type}"
    logInfo m!"AUDITED_PRIVATE_AXIOMS {name}: {axioms.toList}"
    for axiomName in axioms do
      unless axiomName == ``propext || axiomName == ``Classical.choice ||
          axiomName == ``Quot.sound do
        throwError "Nonstandard axiom {axiomName} in {name}"
  let generatedPublic := publicDecls.filter fun (name, _) =>
    name.toString.contains "._"
  let generatedPrivate := privateDecls.filter fun (name, _) =>
    name.toString.contains "._"
  logInfo m!"AUDIT_COUNTS public={publicDecls.size} private={privateDecls.size} generatedPublic={generatedPublic.size} generatedPrivate={generatedPrivate.size}"
