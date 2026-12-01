import SquareIce.Analysis.CellCanonicalResidual
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.canonicalCellResidual
#print axioms SquareIce.CellGrid.Rect.canonicalCellResidual

#check @SquareIce.CellGrid.Rect.canonicalCellResidual_mean
#print axioms SquareIce.CellGrid.Rect.canonicalCellResidual_mean

#check @SquareIce.CellGrid.Rect.canonicalCellResidual_gradient
#print axioms SquareIce.CellGrid.Rect.canonicalCellResidual_gradient

#check @SquareIce.CellGrid.Rect.centeredResidual_unique_square
#print axioms SquareIce.CellGrid.Rect.centeredResidual_unique_square

#check @SquareIce.CellGrid.Rect.canonicalCellResidual_eq
#print axioms SquareIce.CellGrid.Rect.canonicalCellResidual_eq

#check @SquareIce.CellGrid.Rect.canonicalCellResidual_density
#print axioms SquareIce.CellGrid.Rect.canonicalCellResidual_density

#check @SquareIce.CellGrid.Rect.canonicalCellResidual_pointwise_sq_le
#print axioms SquareIce.CellGrid.Rect.canonicalCellResidual_pointwise_sq_le

#check @SquareIce.CellGrid.Rect.cellBaseEnergyDensity
#print axioms SquareIce.CellGrid.Rect.cellBaseEnergyDensity

#check @SquareIce.CellGrid.Rect.cellBaseResidualDensity
#print axioms SquareIce.CellGrid.Rect.cellBaseResidualDensity

#check @SquareIce.CellGrid.Rect.cellBaseDensities_vertexSq_le
#print axioms SquareIce.CellGrid.Rect.cellBaseDensities_vertexSq_le

#print SquareIce.CellGrid.Rect.canonicalCellResidual
#print SquareIce.CellGrid.Rect.cellBaseEnergyDensity
#print SquareIce.CellGrid.Rect.cellBaseResidualDensity

open Lean Elab Command

/-- Audit every declaration attributed to this exact module, including public,
compiler-generated and canonical-private declarations.  Module attribution is
needed because the authored declarations share `CellGrid.Rect` with other
modules. -/
elab "audit_smx450hj0_m4_canonical_residual_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let privatePrefix := "_private.SquareIce.Analysis.CellCanonicalResidual."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  if publicDeclarations.isEmpty then
    throwError "No public/generated declarations found in {mod.getId}"
  if privateDeclarations.isEmpty then
    throwError "No canonical-private declarations found in {mod.getId}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
      match info with
      | .defnInfo value => logInfo m!"{declaration} value: {value.value}"
      | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"{declaration} axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} total, {publicDeclarations.size} public/generated, and {privateDeclarations.size} canonical-private declarations in {mod.getId}"

audit_smx450hj0_m4_canonical_residual_module SquareIce.Analysis.CellCanonicalResidual

-- Concrete finite-cell clients use a nonzero face map on a real 1×1 cell.
namespace SquareIce.CellGrid.Rect

open SquareIce FiniteCell FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial

local instance canonicalResidualAuditNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance canonicalResidualAuditNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance canonicalResidualAuditVertexNonempty (U : Rect) : Nonempty (Vertex U) := ⟨(0, 0)⟩

private def canonicalResidualAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

noncomputable example (P : Datum2) :
    vertexMean canonicalResidualAuditCell
      (canonicalCellResidual canonicalResidualAuditCell (fun _ => (3 : ℝ)) P) = 0 :=
  canonicalCellResidual_mean _ _ _

noncomputable example (P : Datum2) :
    gradient canonicalResidualAuditCell
      (canonicalCellResidual canonicalResidualAuditCell (fun _ => (3 : ℝ)) P) =
    FiniteCell.residual 1 (streamOperator canonicalResidualAuditCell (fun _ => (3 : ℝ)))
      (localPrimalMinimizer canonicalResidualAuditCell 1 one_pos (fun _ => (3 : ℝ)) P) :=
  canonicalCellResidual_gradient _ _ _

noncomputable example (x : Vertex canonicalResidualAuditCell) :
    canonicalCellResidual canonicalResidualAuditCell (fun _ => (3 : ℝ)) 0 x ^ 2 +
      (localPotential canonicalResidualAuditCell 1 one_pos (fun _ => (3 : ℝ)) 0).1 x ^ 2 ≤
      (2 : ℝ)^17 * (canonicalResidualAuditCell.m : ℝ)^2 *
        (localCellEnergy canonicalResidualAuditCell (fun _ => (3 : ℝ)) 0 +
          (0 + 2 * 3 * 0)^2) := by
  refine canonicalCellResidual_pointwise_sq_le canonicalResidualAuditCell rfl
    (fun _ => (3 : ℝ)) 0 ?_ (H := 3) (M := 0) (N := 0)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ x
  · intro z w hzw
    norm_num
  · intro z
    norm_num
  · intro j
    simp
  · intro j
    simp

noncomputable example :
    vertexInner canonicalResidualAuditCell
        (cellBaseEnergyDensity canonicalResidualAuditCell (fun _ => (3 : ℝ)) 0)
        (cellBaseEnergyDensity canonicalResidualAuditCell (fun _ => (3 : ℝ)) 0) +
      vertexInner canonicalResidualAuditCell
        (cellBaseResidualDensity canonicalResidualAuditCell (fun _ => (3 : ℝ)) 0 1)
        (cellBaseResidualDensity canonicalResidualAuditCell (fun _ => (3 : ℝ)) 0 1) ≤
      1024 * ((1 : ℝ)^2 + 3^2) *
        localCellEnergy canonicalResidualAuditCell (fun _ => (3 : ℝ)) 0 := by
  refine cellBaseDensities_vertexSq_le canonicalResidualAuditCell (fun _ => (3 : ℝ)) 0
    (s := 1) (H := 3) (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro z
    norm_num
  · intro j
    simp
  · intro j
    simp

noncomputable example (P : Datum2) (x : Vertex canonicalResidualAuditCell) :
    cellBaseResidualDensity canonicalResidualAuditCell (fun _ => (3 : ℝ)) P 1 x =
      cellBaseEnergyDensity canonicalResidualAuditCell (fun _ => (3 : ℝ)) P x -
        2 * cellProductDensity canonicalResidualAuditCell
          (datumConstant canonicalResidualAuditCell (WithLp.fst P))
          (localFlux canonicalResidualAuditCell 1 one_pos (fun _ => (3 : ℝ)) P) x := by
  simp [cellBaseResidualDensity]

end SquareIce.CellGrid.Rect
