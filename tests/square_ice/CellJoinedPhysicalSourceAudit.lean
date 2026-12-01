import SquareIce.Analysis.CellJoinedPhysicalSource
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.joinedPhysicalSource
#print axioms SquareIce.CellGrid.Rect.joinedPhysicalSource

#check @SquareIce.CellGrid.Rect.joinedPhysicalPotential
#print axioms SquareIce.CellGrid.Rect.joinedPhysicalPotential

#check @SquareIce.CellGrid.Rect.joinedPhysicalSource_pairing
#print axioms SquareIce.CellGrid.Rect.joinedPhysicalSource_pairing

#check @SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalSource
#print axioms SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalSource

#check @SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalSource_all_powers
#print axioms SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalSource_all_powers

#check @SquareIce.CellGrid.Rect.streamOperator_constantField_abs_le
#print axioms SquareIce.CellGrid.Rect.streamOperator_constantField_abs_le

#check @SquareIce.CellGrid.Rect.joinedPhysicalSource_abs_le
#print axioms SquareIce.CellGrid.Rect.joinedPhysicalSource_abs_le

#check @SquareIce.CellGrid.Rect.joinedSource_negative_power
#print axioms SquareIce.CellGrid.Rect.joinedSource_negative_power

#check @SquareIce.CellGrid.Rect.joinedMoser_abs_sq_le_of_stream_source
#print axioms SquareIce.CellGrid.Rect.joinedMoser_abs_sq_le_of_stream_source

#check @SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalMaximum_of_rate_bound
#print axioms SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalMaximum_of_rate_bound

#check @SquareIce.CellGrid.Rect.joinedPhysicalPotential_normalized_sq
#print axioms SquareIce.CellGrid.Rect.joinedPhysicalPotential_normalized_sq

#check @SquareIce.CellGrid.Rect.exists_centered_cellMaximum_sq_of_adjacent_faces
#print axioms SquareIce.CellGrid.Rect.exists_centered_cellMaximum_sq_of_adjacent_faces

#check @SquareIce.CellGrid.Rect.exists_centered_cellMaximum_of_adjacent_faces
#print axioms SquareIce.CellGrid.Rect.exists_centered_cellMaximum_of_adjacent_faces

#check @SquareIce.CellGrid.Rect.cellFaceData_adjacent_bound
#print axioms SquareIce.CellGrid.Rect.cellFaceData_adjacent_bound

#check @SquareIce.CellGrid.Rect.fieldCellFaceData_adjacent_bound
#print axioms SquareIce.CellGrid.Rect.fieldCellFaceData_adjacent_bound


namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce FiniteCell FiniteCell.Grid

noncomputable section

/-- Original binder spelling: the candidate differs only by the permitted
proof-only alpha rename `hM` to `_hM` in the source declaration. -/
example (U : Rect)
    (g : Face U → ℝ) (p : Fin 2 → ℝ) {H M : ℝ}
    (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hg : ∀ z, |g z| ≤ H) (hp : ∀ j, |p j| ≤ M)
    (e : Edge U) :
    |streamOperator U g (constantField U p) e| ≤ 2 * H * M := by
  exact streamOperator_constantField_abs_le U g p hH hM hg hp e

/-- A concrete nondegenerate one-by-one cell used to prevent a vacuous audit. -/
private def physicalSourceAuditCell : Rect where
  m := 1
  n := 1
  hm := Nat.zero_lt_succ 0
  hn := Nat.zero_lt_succ 0

private def physicalSourceAuditP : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 2]

private def physicalSourceAuditQ : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3, 4]

private def physicalSourceAuditDatum : Datum2 :=
  FiniteCell.pair physicalSourceAuditP physicalSourceAuditQ

/-- On an actual finite cell, zero stream leaves exactly the physical flux datum. -/
example (z : Bool × Edge physicalSourceAuditCell) :
    joinedPhysicalSource physicalSourceAuditCell (fun _ => 0)
      physicalSourceAuditDatum z = datumConstant physicalSourceAuditCell
        physicalSourceAuditQ z.2 := by
  have hK : streamOperator physicalSourceAuditCell (fun _ => 0)
      (datumConstant physicalSourceAuditCell physicalSourceAuditP) = 0 := by
    apply ext_inner_left ℝ
    intro F
    rw [streamOperator_inner]
    simp [streamForm]
  change datumConstant physicalSourceAuditCell physicalSourceAuditQ z.2 -
    streamOperator physicalSourceAuditCell (fun _ => 0)
      (datumConstant physicalSourceAuditCell physicalSourceAuditP) z.2 = _
  rw [hK]
  simp

end

end SquareIce.CellGrid.Rect

open Lean Elab Command

/- Audit the complete exact-module inventory, including public, generated and
canonical compiler-private declarations. Every axiom collection is separate. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.CellJoinedPhysicalSource
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let required : Array Name := #[
    `SquareIce.CellGrid.Rect.joinedPhysicalSource,
    `SquareIce.CellGrid.Rect.joinedPhysicalPotential,
    `SquareIce.CellGrid.Rect.joinedPhysicalSource_pairing,
    `SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalSource,
    `SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalSource_all_powers,
    `SquareIce.CellGrid.Rect.streamOperator_constantField_abs_le,
    `SquareIce.CellGrid.Rect.joinedPhysicalSource_abs_le,
    `SquareIce.CellGrid.Rect.joinedSource_negative_power,
    `SquareIce.CellGrid.Rect.joinedMoser_abs_sq_le_of_stream_source,
    `SquareIce.CellGrid.Rect.exists_centered_joinedPhysicalMaximum_of_rate_bound,
    `SquareIce.CellGrid.Rect.joinedPhysicalPotential_normalized_sq,
    `SquareIce.CellGrid.Rect.exists_centered_cellMaximum_sq_of_adjacent_faces,
    `SquareIce.CellGrid.Rect.exists_centered_cellMaximum_of_adjacent_faces,
    `SquareIce.CellGrid.Rect.cellFaceData_adjacent_bound,
    `SquareIce.CellGrid.Rect.fieldCellFaceData_adjacent_bound]
  for name in required do
    unless declarations.contains name do
      throwError "Missing required declaration {name}"
  let privateDeclarations := declarations.filter
    (fun name => name.toString.startsWith
      "_private.SquareIce.Analysis.CellJoinedPhysicalSource.")
  if privateDeclarations.isEmpty then
    throwError "No canonical compiler-private declarations found"
  for helper in ["physicalPotential_boundaryAgree", "joinedShiftPowerMoment_two_le_abs",
      "o3_remove_positive_shift"] do
    unless privateDeclarations.any (fun name => name.toString.contains helper) do
      throwError "Missing canonical private helper {helper}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if declaration.toString.startsWith "_private..ultramath" then
      throwError "Noncanonical private declaration name: {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"MODULE DECLARATION @{declaration} : {info.type}"
      match info with
      | .defnInfo value => logInfo m!"DEFINITION BODY {declaration} : {value.value}"
      | .thmInfo value =>
          if privateDeclarations.contains declaration then
            logInfo m!"PRIVATE THEOREM BODY {declaration} : {value.value}"
      | _ => pure ()
    else
      throwError "Declaration missing from exporting=false environment: {declaration}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"MODULE AXIOMS {declaration}: {axioms.toList}"
  let publicDeclarations := declarations.filter (fun name => required.contains name ||
    required.any (fun root => name.toString.startsWith (root.toString ++ ".")))
  logInfo m!"CELL_JOINED_PHYSICAL_SOURCE_AUDIT_OK declarations={declarations.size} publicAndGenerated={publicDeclarations.size} private={privateDeclarations.size}"
