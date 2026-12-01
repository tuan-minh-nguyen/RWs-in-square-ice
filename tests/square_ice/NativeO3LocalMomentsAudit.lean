import SquareIce.InfiniteVolume.NativeO3LocalMoments
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_cumulativeOriginalNormalizedValue_even_bound
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_cumulativeOriginalNormalizedValue_even_bound

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.integral_cumulativePhase_even_eq_original
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.integral_cumulativePhase_even_eq_original

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_nativeCellFace_even_bound
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_nativeCellFace_even_bound

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_nativeLocalEnergy_even_bound
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_nativeLocalEnergy_even_bound

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.ae_cumulativePhase_adjacent_abs_le_one
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.ae_cumulativePhase_adjacent_abs_le_one

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.ae_nativeCellFace_adjacent_abs_le_one
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.ae_nativeCellFace_adjacent_abs_le_one

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_nativeLocalEnergy_even_bound_of_scale
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_nativeLocalEnergy_even_bound_of_scale

-- Meaning-bearing definitions are printed in full, not merely name-checked.

open Lean Elab Command

/-- Audit exactly the declarations attributed to a canonical module, including
compiler-generated and compiler-private declarations. The full, visible, and
canonical-private inventories must all be nonempty; private names must carry
this module's canonical prefix, not merely a generic SquareIce prefix. -/
elab "audit_smx4jxxv5_m1_module " mod:ident : command => do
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
  if privateDecls.isEmpty then
    throwError "Module has no canonical-private declarations: {mod.getId}"
  let privatePrefix := "_private." ++ mod.getId.toString ++ "."
  logInfo m!"AUDIT_MODULE_BEGIN module={mod.getId} declarations={declarations.size}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if isCompilerPrivate declaration &&
        !declaration.toString.startsWith privatePrefix then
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

audit_smx4jxxv5_m1_module SquareIce.InfiniteVolume.NativeO3LocalMoments

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.integral_normalizedCoarse_sq_le
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.integral_normalizedCoarse_sq_le

#check @SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_nativeFixedPhase_normalizedCoarse_sq_bound
#print axioms SquareIce.InfiniteVolume.NativeO3LocalMoments.exists_nativeFixedPhase_normalizedCoarse_sq_bound
