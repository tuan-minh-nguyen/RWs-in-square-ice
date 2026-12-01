import SquareIce.InfiniteVolume.NativeO3PotentialMoments
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotentialMaxSq
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotentialMaxSq

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotentialMaxSq_nonneg
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotentialMaxSq_nonneg

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotential_pointwise_sq_le_max
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotential_pointwise_sq_le_max

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotentialMaxSq_le
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotentialMaxSq_le

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.exists_nativeCellPotentialMaxSq_four_bound
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.exists_nativeCellPotentialMaxSq_four_bound

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.exists_nativeCellBaseDensities_sq_bound
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.exists_nativeCellBaseDensities_sq_bound

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.canonicalCellCurrent_norm_le
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.canonicalCellCurrent_norm_le

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.nonnegative_triple_le_fourth_second
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.nonnegative_triple_le_fourth_second

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.nativeCellCurrentSq
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.nativeCellCurrentSq

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.nativeCellCurrentSq_le_normalized
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.nativeCellCurrentSq_le_normalized

#check @SquareIce.InfiniteVolume.NativeO3PotentialMoments.exists_nativeCellCurrentSq_bound
#print axioms SquareIce.InfiniteVolume.NativeO3PotentialMoments.exists_nativeCellCurrentSq_bound

-- Meaning-bearing definitions are printed in full, not merely name-checked.
#print SquareIce.InfiniteVolume.NativeO3PotentialMoments.cellPotentialMaxSq
#print SquareIce.InfiniteVolume.NativeO3PotentialMoments.nativeCellCurrentSq

open Lean Elab Command

-- Discover authored, compiler-generated and compiler-private declarations.
-- Both guards are deliberately nonempty on Lean 4.33.1: the local instances
-- generate canonical private declarations in addition to the public tag.
elab "audit_smx463c85_m3_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let visibleDecls := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDecls := declarations.filter isCompilerPrivate
  if visibleDecls.isEmpty then
    throwError "Module has no public/generated declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if isCompilerPrivate declaration &&
        !declaration.toString.startsWith "_private.SquareIce." then
      throwError "Noncanonical private declaration name: {declaration}"
    let some info := (env.setExporting false).find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"@{declaration} : {info.type}"
    match info with
    | .defnInfo value => logInfo m!"@{declaration} value: {value.value}"
    | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"{declaration} axioms: {axioms.toList}"
  logInfo m!"AUDIT_MODULE_OK module={mod.getId} declarations={declarations.size} publicGenerated={visibleDecls.size} private={privateDecls.size}"

audit_smx463c85_m3_module SquareIce.InfiniteVolume.NativeO3PotentialMoments

-- A concrete nonzero face map on an actual rectangle.
namespace SquareIce.InfiniteVolume.NativeO3PotentialMoments

open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.NativeO3MaximumMoments

local instance potentialAuditNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance potentialAuditNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance potentialAuditVertexNonempty (U : Rect) : Nonempty (Vertex U) := ⟨(0, 0)⟩

private def potentialAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

private def potentialAuditFaceData : Face potentialAuditCell → ℝ := fun _ => 3

example : 0 ≤ cellPotentialMaxSq potentialAuditCell potentialAuditFaceData 0 :=
  cellPotentialMaxSq_nonneg _ _ _

example :
    canonicalCellResidual potentialAuditCell potentialAuditFaceData 0 (0, 0) ^ 2 +
        (localPotential potentialAuditCell 1 one_pos potentialAuditFaceData 0).1 (0, 0) ^ 2 ≤
      cellPotentialMaxSq potentialAuditCell potentialAuditFaceData 0 :=
  cellPotential_pointwise_sq_le_max _ _ _ _

-- A concrete instance checks the dependent argument order and all hypotheses
-- of the deterministic estimate, not merely its nonnegativity corollary.
example :
    cellPotentialMaxSq potentialAuditCell potentialAuditFaceData 0 ≤
      (2 : ℝ) ^ 22 * (potentialAuditCell.m : ℝ) ^ 2 *
        (localCellEnergy potentialAuditCell potentialAuditFaceData 0 + 1 ^ 2 +
          cellFaceMaxSq potentialAuditCell potentialAuditFaceData) := by
  exact cellPotentialMaxSq_le potentialAuditCell rfl potentialAuditFaceData 0
    (s := 1) (by norm_num) (by norm_num) (by norm_num) (by
      intro z w _
      simp [potentialAuditFaceData])

-- The numerical values are nonzero, so this does not reduce to 0 ≤ 0.
example : (105 : ℝ) ≤ 201 := by
  convert nonnegative_triple_le_fourth_second (a := 3) (b := 5) (c := 7)
    (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num

end SquareIce.InfiniteVolume.NativeO3PotentialMoments
