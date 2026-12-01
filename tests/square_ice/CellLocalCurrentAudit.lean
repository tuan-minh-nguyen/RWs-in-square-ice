import SquareIce.Analysis.CellLocalCurrent
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.cellEdgeAverage
#print axioms SquareIce.CellGrid.Rect.cellEdgeAverage

#check @SquareIce.CellGrid.Rect.cellAverageMul
#print axioms SquareIce.CellGrid.Rect.cellAverageMul

#check @SquareIce.CellGrid.Rect.gradient_product_eq_cellAverageMul
#print axioms SquareIce.CellGrid.Rect.gradient_product_eq_cellAverageMul

#check @SquareIce.CellGrid.Rect.weightedPlaquetteCurrent
#print axioms SquareIce.CellGrid.Rect.weightedPlaquetteCurrent

#check @SquareIce.CellGrid.Rect.cellSkewCurrent
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_commutator
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_commutator

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_constant
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_constant

#check @SquareIce.CellGrid.Rect.cellAverageMul_add
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_add

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_polarization
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_polarization

#check @SquareIce.CellGrid.Rect.cellAverageMul_sub
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_sub

#check @SquareIce.CellGrid.Rect.cellAverageMul_inner_swap
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_inner_swap

#check @SquareIce.CellGrid.Rect.cellEnergyCurrent
#print axioms SquareIce.CellGrid.Rect.cellEnergyCurrent

#check @SquareIce.CellGrid.Rect.cellResidualCurrent
#print axioms SquareIce.CellGrid.Rect.cellResidualCurrent

#check @SquareIce.CellGrid.Rect.cellEnergyCurrent_weak
#print axioms SquareIce.CellGrid.Rect.cellEnergyCurrent_weak

#check @SquareIce.CellGrid.Rect.cellGradientResidual_weak
#print axioms SquareIce.CellGrid.Rect.cellGradientResidual_weak

#check @SquareIce.CellGrid.Rect.cellResidualCurrent_weak
#print axioms SquareIce.CellGrid.Rect.cellResidualCurrent_weak

#check @SquareIce.CellGrid.Rect.exists_centered_localCurrent_weak
#print axioms SquareIce.CellGrid.Rect.exists_centered_localCurrent_weak

#check @SquareIce.CellGrid.Rect.cellVertexIndicator
#print axioms SquareIce.CellGrid.Rect.cellVertexIndicator

#check @SquareIce.CellGrid.Rect.cellProductDensity
#print axioms SquareIce.CellGrid.Rect.cellProductDensity

#check @SquareIce.CellGrid.Rect.cellGradientAdjoint
#print axioms SquareIce.CellGrid.Rect.cellGradientAdjoint

#check @SquareIce.CellGrid.Rect.cellProductDensity_indicator
#print axioms SquareIce.CellGrid.Rect.cellProductDensity_indicator

#check @SquareIce.CellGrid.Rect.cellGradientAdjoint_indicator
#print axioms SquareIce.CellGrid.Rect.cellGradientAdjoint_indicator

#check @SquareIce.CellGrid.Rect.cellEnergyCurrent_pointwise
#print axioms SquareIce.CellGrid.Rect.cellEnergyCurrent_pointwise

#check @SquareIce.CellGrid.Rect.cellResidualCurrent_pointwise
#print axioms SquareIce.CellGrid.Rect.cellResidualCurrent_pointwise

#check @SquareIce.CellGrid.Rect.exists_centered_localCurrent_pointwise
#print axioms SquareIce.CellGrid.Rect.exists_centered_localCurrent_pointwise

namespace SquareIce.CellGrid.Rect

open scoped InnerProductSpace

noncomputable section

private def currentAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

-- Arbitrary boundary tests and arbitrary fields on a nonempty unit cell.
example (g : Face currentAuditCell → ℝ) (A : EdgeField currentAuditCell)
    (η : Vertex currentAuditCell → ℝ) :
    inner ℝ (cellAverageMul currentAuditCell η A)
        (streamOperator currentAuditCell g A) =
      inner ℝ (gradient currentAuditCell η) (cellSkewCurrent currentAuditCell g A) :=
  cellSkewCurrent_commutator currentAuditCell g A η

end

end SquareIce.CellGrid.Rect

#check @SquareIce.CellGrid.Rect.cellFaceEdgeSq
#print axioms SquareIce.CellGrid.Rect.cellFaceEdgeSq

#check @SquareIce.CellGrid.Rect.sum_cellFaceEdgeSq
#print axioms SquareIce.CellGrid.Rect.sum_cellFaceEdgeSq

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_pairing
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_pairing

#check @SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_scaled
#print axioms SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_scaled

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_norm_le
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_norm_le

#check @SquareIce.CellGrid.Rect.abs_cellEdgeAverage_le
#print axioms SquareIce.CellGrid.Rect.abs_cellEdgeAverage_le

#check @SquareIce.CellGrid.Rect.cellAverageMul_norm_le
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_norm_le

#check @SquareIce.CellGrid.Rect.abs_gradient_le_two_of_bound
#print axioms SquareIce.CellGrid.Rect.abs_gradient_le_two_of_bound

#check @SquareIce.CellGrid.Rect.normalized_edgeFourth_le
#print axioms SquareIce.CellGrid.Rect.normalized_edgeFourth_le

#check @SquareIce.CellGrid.Rect.cellPrimalResidualFourth_le
#print axioms SquareIce.CellGrid.Rect.cellPrimalResidualFourth_le

#check @SquareIce.CellGrid.Rect.cellEnergyResidualCurrent_norm_le
#print axioms SquareIce.CellGrid.Rect.cellEnergyResidualCurrent_norm_le

#check @SquareIce.CellGrid.Rect.sum_weighted_cellEdgeAverage
#print axioms SquareIce.CellGrid.Rect.sum_weighted_cellEdgeAverage

#check @SquareIce.CellGrid.Rect.cellProductDensity_vertexSq_le
#print axioms SquareIce.CellGrid.Rect.cellProductDensity_vertexSq_le

#check @SquareIce.CellGrid.Rect.cellProductDensity_normalized_sq_le
#print axioms SquareIce.CellGrid.Rect.cellProductDensity_normalized_sq_le

#check @SquareIce.CellGrid.Rect.cellProductDensity_mean_eq_inner
#print axioms SquareIce.CellGrid.Rect.cellProductDensity_mean_eq_inner

#check @SquareIce.CellGrid.Rect.sum_weighted_cellGradientAdjoint_eq_zero
#print axioms SquareIce.CellGrid.Rect.sum_weighted_cellGradientAdjoint_eq_zero

#check @SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_of_test_bound
#print axioms SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_of_test_bound

#check @SquareIce.CellGrid.Rect.abs_localized_stream_le
#print axioms SquareIce.CellGrid.Rect.abs_localized_stream_le

/-! ## Definition bodies used by the local-current normalization. -/
#print SquareIce.CellGrid.Rect.cellEdgeAverage
#print SquareIce.CellGrid.Rect.cellAverageMul
#print SquareIce.CellGrid.Rect.weightedPlaquetteCurrent
#print SquareIce.CellGrid.Rect.cellSkewCurrent
#print SquareIce.CellGrid.Rect.cellEnergyCurrent
#print SquareIce.CellGrid.Rect.cellResidualCurrent
#print SquareIce.CellGrid.Rect.cellVertexIndicator
#print SquareIce.CellGrid.Rect.cellProductDensity
#print SquareIce.CellGrid.Rect.cellGradientAdjoint
#print SquareIce.CellGrid.Rect.cellFaceEdgeSq

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The zero datum is a concrete input to the actual coefficient-one cell
minimizer, not a vacuous generic-cell interface check. -/
example : ∃ ψ : Vertex currentAuditCell → ℝ, vertexMean currentAuditCell ψ = 0 := by
  obtain ⟨ψ, hmean, _, _⟩ := exists_centered_localCurrent_pointwise
    currentAuditCell (fun _ => 0) (0 : FiniteCell.Datum2)
  exact ⟨ψ, hmean⟩

example (v w : Vertex currentAuditCell → ℝ) :
    gradient currentAuditCell (fun x => v x * w x) =
      cellAverageMul currentAuditCell v (gradient currentAuditCell w) +
        cellAverageMul currentAuditCell w (gradient currentAuditCell v) :=
  gradient_product_eq_cellAverageMul currentAuditCell v w

example (g : Face currentAuditCell → ℝ) (p : Fin 2 → ℝ) :
    cellSkewCurrent currentAuditCell g (constantField currentAuditCell p) = 0 :=
  cellSkewCurrent_constant currentAuditCell g p

example (A : EdgeField currentAuditCell) :
    (∑ z : Face currentAuditCell, cellFaceEdgeSq currentAuditCell A z) =
      2 * unnormalizedEnergy currentAuditCell A :=
  sum_cellFaceEdgeSq currentAuditCell A

example (g : Face currentAuditCell → ℝ) (A : EdgeField currentAuditCell)
    {H M : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hg : ∀ z, |g z| ≤ H) (hA : ∀ e, |A e| ≤ M) :
    ‖cellSkewCurrent currentAuditCell g A‖ ≤
      4 * H * M * ‖A‖ :=
  cellSkewCurrent_norm_le currentAuditCell g A hH hM hg hA

example (A B : EdgeField currentAuditCell) :
    (area currentAuditCell)⁻¹ * (∑ x : Vertex currentAuditCell,
      vertexWeight currentAuditCell x *
        cellProductDensity currentAuditCell A B x) = inner ℝ A B :=
  cellProductDensity_mean_eq_inner currentAuditCell A B

example (V : EdgeField currentAuditCell) :
    (∑ x : Vertex currentAuditCell, vertexWeight currentAuditCell x *
      cellGradientAdjoint currentAuditCell V x) = 0 :=
  sum_weighted_cellGradientAdjoint_eq_zero currentAuditCell V

end

end SquareIce.CellGrid.Rect

open Lean Elab Command

/-! Audit every public declaration rooted at one of the 43 canonical names,
including generated companions, every canonical compiler-private declaration,
and all axioms reached by either inventory.  The required-name and cardinality
checks make stale or empty environment queries fail loudly. -/
run_cmd do
  let env ← getEnv
  let publicRoots : Array String := #[
    "SquareIce.CellGrid.Rect.cellEdgeAverage",
    "SquareIce.CellGrid.Rect.cellAverageMul",
    "SquareIce.CellGrid.Rect.gradient_product_eq_cellAverageMul",
    "SquareIce.CellGrid.Rect.weightedPlaquetteCurrent",
    "SquareIce.CellGrid.Rect.cellSkewCurrent",
    "SquareIce.CellGrid.Rect.cellSkewCurrent_commutator",
    "SquareIce.CellGrid.Rect.cellSkewCurrent_constant",
    "SquareIce.CellGrid.Rect.cellAverageMul_add",
    "SquareIce.CellGrid.Rect.cellSkewCurrent_polarization",
    "SquareIce.CellGrid.Rect.cellAverageMul_sub",
    "SquareIce.CellGrid.Rect.cellAverageMul_inner_swap",
    "SquareIce.CellGrid.Rect.cellEnergyCurrent",
    "SquareIce.CellGrid.Rect.cellResidualCurrent",
    "SquareIce.CellGrid.Rect.cellEnergyCurrent_weak",
    "SquareIce.CellGrid.Rect.cellGradientResidual_weak",
    "SquareIce.CellGrid.Rect.cellResidualCurrent_weak",
    "SquareIce.CellGrid.Rect.exists_centered_localCurrent_weak",
    "SquareIce.CellGrid.Rect.cellVertexIndicator",
    "SquareIce.CellGrid.Rect.cellProductDensity",
    "SquareIce.CellGrid.Rect.cellGradientAdjoint",
    "SquareIce.CellGrid.Rect.cellProductDensity_indicator",
    "SquareIce.CellGrid.Rect.cellGradientAdjoint_indicator",
    "SquareIce.CellGrid.Rect.cellEnergyCurrent_pointwise",
    "SquareIce.CellGrid.Rect.cellResidualCurrent_pointwise",
    "SquareIce.CellGrid.Rect.exists_centered_localCurrent_pointwise",
    "SquareIce.CellGrid.Rect.cellFaceEdgeSq",
    "SquareIce.CellGrid.Rect.sum_cellFaceEdgeSq",
    "SquareIce.CellGrid.Rect.cellSkewCurrent_pairing",
    "SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_scaled",
    "SquareIce.CellGrid.Rect.cellSkewCurrent_norm_le",
    "SquareIce.CellGrid.Rect.abs_cellEdgeAverage_le",
    "SquareIce.CellGrid.Rect.cellAverageMul_norm_le",
    "SquareIce.CellGrid.Rect.abs_gradient_le_two_of_bound",
    "SquareIce.CellGrid.Rect.normalized_edgeFourth_le",
    "SquareIce.CellGrid.Rect.cellPrimalResidualFourth_le",
    "SquareIce.CellGrid.Rect.cellEnergyResidualCurrent_norm_le",
    "SquareIce.CellGrid.Rect.sum_weighted_cellEdgeAverage",
    "SquareIce.CellGrid.Rect.cellProductDensity_vertexSq_le",
    "SquareIce.CellGrid.Rect.cellProductDensity_normalized_sq_le",
    "SquareIce.CellGrid.Rect.cellProductDensity_mean_eq_inner",
    "SquareIce.CellGrid.Rect.sum_weighted_cellGradientAdjoint_eq_zero",
    "SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_of_test_bound",
    "SquareIce.CellGrid.Rect.abs_localized_stream_le"]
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
  let privateRoots : Array String := #[
    "curBottom", "curTop", "curLeft", "curRight", "curA0", "curA1",
    "current_edge_selector", "weightedPlaquetteCurrent_pairing",
    "cellAverageMul_inner_move", "cellFaceEdgeSq_nonneg",
    "current_triple_bound", "current_face_pairing_bound",
    "cellVertexIndicator_sum", "cellEdgeAverage_indicator_sum",
    "cellEdgeAverage_indicator_nonneg",
    "sum_weighted_cellEdgeAverage_indicator"]
  let privateDecls := env.constants.fold (init := #[]) fun decls name info =>
    if name.toString.startsWith
        "_private.SquareIce.Analysis.CellLocalCurrent." then
      decls.push (name, info)
    else
      decls
  unless privateDecls.size > 0 do
    throwError "Empty canonical private declaration inventory"
  for root in privateRoots do
    unless privateDecls.any (fun entry => entry.1.toString.contains root) do
      let found := privateDecls.map (fun entry => entry.1)
      throwError "Missing canonical private declaration {root}; found {found}"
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
  unless generatedPublic.size > 0 do
    throwError "Empty generated public declaration inventory"
  unless generatedPrivate.size > 0 do
    throwError "Empty generated private declaration inventory"
  logInfo m!"AUDIT_COUNTS public={publicDecls.size} requiredPublic={publicRoots.size} private={privateDecls.size} requiredPrivate={privateRoots.size} generatedPublic={generatedPublic.size} generatedPrivate={generatedPrivate.size}"
