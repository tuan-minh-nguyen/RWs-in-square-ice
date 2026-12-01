import SquareIce.InfiniteVolume.NativeO3MaximumMoments
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_pow_le_sum
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_pow_le_sum

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.integral_cellFaceMaxSq_pow_le_of_high_moment
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.integral_cellFaceMaxSq_pow_le_of_high_moment

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.factorial_cast_le_self_pow
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.factorial_cast_le_self_pow

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.exists_nativeCellFace_factorial_bound
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.exists_nativeCellFace_factorial_bound

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.exists_nativeCellFaceMaxSq_pow_bound
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.exists_nativeCellFaceMaxSq_pow_bound

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.localPrimalResidual_fourthEnergy_le
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.localPrimalResidual_fourthEnergy_le

#check @SquareIce.InfiniteVolume.NativeO3MaximumMoments.exists_nativeLocalPrimalResidual_fourth_bound
#print axioms SquareIce.InfiniteVolume.NativeO3MaximumMoments.exists_nativeLocalPrimalResidual_fourth_bound

-- Meaning-bearing definitions are printed in full, not merely name-checked.
#print SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq

open Lean Elab Command

/-- Audit exactly the declarations attributed to a canonical module, including
compiler-generated and compiler-private declarations.  A module with no source
`private` declarations legitimately reports private=0; the full and visible
inventories must both be nonempty. -/
elab "audit_smx463c85_m2_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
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
    let some info := fullEnv.find? declaration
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

audit_smx463c85_m2_module SquareIce.InfiniteVolume.NativeO3MaximumMoments

-- A nonzero real-object consumer on the actual rectangular face type.
namespace SquareIce.InfiniteVolume.NativeO3MaximumMoments

open CellGrid CellGrid.Rect

private def maxAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

example : (9 : ℝ) ≤ cellFaceMaxSq maxAuditCell (fun _ => 3) := by
  norm_num [cellFaceMaxSq, maxAuditCell]

end SquareIce.InfiniteVolume.NativeO3MaximumMoments
