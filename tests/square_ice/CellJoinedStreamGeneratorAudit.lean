import SquareIce.Analysis.CellJoinedStreamGenerator
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.joinedPlaquetteRate
#print axioms SquareIce.CellGrid.Rect.joinedPlaquetteRate

#check @SquareIce.CellGrid.Rect.joinedStreamRate
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate

#check @SquareIce.CellGrid.Rect.joinedStreamRate_skew
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_skew

#check @SquareIce.CellGrid.Rect.joinedStreamRate_row
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_row

#check @SquareIce.CellGrid.Rect.joinedStreamRate_col
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_col

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_row
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_row

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_col
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_col

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_offDiag_nonneg_of_bound
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_offDiag_nonneg_of_bound

#check @SquareIce.CellGrid.Rect.weightedHalfPowerSum_joinedStream_eq_two_bondHalfPowerSum
#print axioms SquareIce.CellGrid.Rect.weightedHalfPowerSum_joinedStream_eq_two_bondHalfPowerSum

#check @SquareIce.CellGrid.Rect.joinedStreamRate_pairing
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_pairing

#check @SquareIce.CellGrid.Rect.joinedGenerator_pairing_eq
#print axioms SquareIce.CellGrid.Rect.joinedGenerator_pairing_eq

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_pairing_eq
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_pairing_eq

#check @SquareIce.CellGrid.Rect.cellEdgeCirculation
#print axioms SquareIce.CellGrid.Rect.cellEdgeCirculation

#check @SquareIce.CellGrid.Rect.joinedBondSkew
#print axioms SquareIce.CellGrid.Rect.joinedBondSkew

#check @SquareIce.CellGrid.Rect.joinedStreamRate_eq_sum_edgeCirculation
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_eq_sum_edgeCirculation

#check @SquareIce.CellGrid.Rect.cellEdgeCirculation_horizontal
#print axioms SquareIce.CellGrid.Rect.cellEdgeCirculation_horizontal

#check @SquareIce.CellGrid.Rect.cellEdgeCirculation_vertical
#print axioms SquareIce.CellGrid.Rect.cellEdgeCirculation_vertical

#check @SquareIce.CellGrid.Rect.joinedBondSkew_zero_of_boundary
#print axioms SquareIce.CellGrid.Rect.joinedBondSkew_zero_of_boundary

#check @SquareIce.CellGrid.Rect.cellEdgeCirculation_abs_le_of_adjacent_faces
#print axioms SquareIce.CellGrid.Rect.cellEdgeCirculation_abs_le_of_adjacent_faces

#check @SquareIce.CellGrid.Rect.joinedStreamRate_abs_le_of_adjacent_faces
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_abs_le_of_adjacent_faces

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_offDiag_nonneg_of_adjacent_faces
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_offDiag_nonneg_of_adjacent_faces

-- Print every meaning-bearing public definition, not only its type.
#print SquareIce.CellGrid.Rect.joinedPlaquetteRate
#print SquareIce.CellGrid.Rect.joinedStreamRate
#print SquareIce.CellGrid.Rect.joinedStreamGenerator
#print SquareIce.CellGrid.Rect.cellEdgeCirculation
#print SquareIce.CellGrid.Rect.joinedBondSkew

-- The environment audit below additionally prints the canonical-private
-- plaquette orientation and joined-edge definition values by their suffixes.

open Lean Elab Command

/-- Discover every declaration introduced by this exact module, including
canonical-private and generated declarations.  Also collect axioms recursively
instead of relying only on the public reports above. -/
elab "audit_smx450hj0_m1_stream_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let bodySuffixes := #[".cycleRate", ".o3Bottom", ".o3Top", ".o3Left",
    ".o3Right", ".o3FaceBondSign", ".o3CopyBondSkew"]
  for declaration in declarations do
    if declaration.toString.startsWith "_private..ultramath" then
      throwError "Noncanonical private declaration name: {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
      if bodySuffixes.any fun suffix => declaration.toString.endsWith suffix then
        let some value := info.value?
          | throwError "Expected a definition value for {declaration}"
        logInfo m!"{declaration} := {value}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"{declaration} axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

audit_smx450hj0_m1_stream_module SquareIce.Analysis.CellJoinedStreamGenerator

namespace SquareIce.CellGrid.Rect

noncomputable section

private def auditUnitCell : Rect := ⟨1, 1, by decide, by decide⟩
private def auditTwoCell : Rect := ⟨2, 2, by decide, by decide⟩

-- The rate bound requires no upper bound on the constant stream, even on
-- the smallest positive cell.
example (c : ℝ) (x y : JoinedVertex auditUnitCell) :
    |joinedStreamRate auditUnitCell (fun _ => c) x y| ≤
      joinedConductance auditUnitCell x y := by
  apply joinedStreamRate_abs_le_of_adjacent_faces
  intro z w _
  simp

-- A nonconstant stream on a cell with a genuine interior vertex.
example (x y : JoinedVertex auditTwoCell) :
    |joinedStreamRate auditTwoCell (fun z => (z.1.val : ℝ)) x y| ≤
      joinedConductance auditTwoCell x y := by
  apply joinedStreamRate_abs_le_of_adjacent_faces
  intro z w h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · rw [h]
    norm_num
  · have hh : (w.1.val : ℝ) = (z.1.val : ℝ) + 1 := by exact_mod_cast h.symm
    rw [hh]
    ring_nf; norm_num

-- Boundary identification doubles exactly the common copy's mass; an
-- interior second-copy vertex retains its original mass.
example (U : Rect) (x : Vertex U) (hx : onBoundary U x) :
    joinedWeight U (copyVertex U true x) = 2 * vertexWeight U x := by
  simp [copyVertex, joinedWeight, hx]

example (U : Rect) (x : Vertex U) (hx : ¬ onBoundary U x) :
    joinedWeight U (copyVertex U true x) = vertexWeight U x := by
  simp [copyVertex, joinedWeight, hx]

private def auditHeight (z : Face auditTwoCell) : ℝ :=
  (z.1.val : ℝ) + 10 * (z.2.val : ℝ)

-- On a concrete interior horizontal edge, counterclockwise circulation is
-- upper face minus lower face.  On a vertical edge it is left minus right.
example :
    cellEdgeCirculation auditTwoCell auditHeight
      (Sum.inl (⟨0, by decide⟩, ⟨1, by decide⟩)) = 10 := by
  rw [cellEdgeCirculation_horizontal auditTwoCell auditHeight
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)]
  norm_num [auditHeight, auditTwoCell]

example :
    cellEdgeCirculation auditTwoCell auditHeight
      (Sum.inr (⟨1, by decide⟩, ⟨0, by decide⟩)) = -1 := by
  rw [cellEdgeCirculation_vertical auditTwoCell auditHeight
    ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)]
  norm_num [auditHeight, auditTwoCell]

example (x : JoinedVertex auditTwoCell) :
    (∑ y, joinedStreamGenerator auditTwoCell auditHeight x y) = 0 :=
  joinedStreamGenerator_row auditTwoCell auditHeight x

end

end SquareIce.CellGrid.Rect
