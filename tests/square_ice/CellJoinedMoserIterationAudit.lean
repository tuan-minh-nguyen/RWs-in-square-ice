import SquareIce.Analysis.CellJoinedMoserIteration
import SquareIce.Analysis.CellJoinedQjoin
import Lean.Util.CollectAxioms

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.dyadic_moser_sequence_bound
#print axioms SquareIce.CellGrid.Rect.dyadic_moser_sequence_bound

#check @SquareIce.CellGrid.Rect.dyadic_moser_pointwise_bound
#print axioms SquareIce.CellGrid.Rect.dyadic_moser_pointwise_bound

#check @SquareIce.CellGrid.Rect.joinedMoser_shift_sq_le_of_generator
#print axioms SquareIce.CellGrid.Rect.joinedMoser_shift_sq_le_of_generator

#check @SquareIce.CellGrid.Rect.qjoin_at_one_centered_forall_tests
#print axioms SquareIce.CellGrid.Rect.qjoin_at_one_centered_forall_tests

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

audit_smx463c85_m2_module SquareIce.Analysis.CellJoinedMoserIteration
audit_smx463c85_m2_module SquareIce.Analysis.CellJoinedQjoin

namespace SquareIce.CellGrid.Rect

/-- A nonzero scalar consumer checks the dyadic recurrence at its first stage. -/
example : (2 : ℝ) ^ (2 * 0 + 16) * 1 ≤ ((2 : ℝ) ^ 16 * 1) ^ (2 ^ 0) := by
  have h := dyadic_moser_sequence_bound (fun _ : ℕ => (1 : ℝ))
    (fun _ => zero_le_one) (fun j => by
      simpa only [one_pow, mul_one] using
        (one_le_pow₀ (a := (2 : ℝ)) (n := 14 + 2 * j) (by norm_num))) 0
  norm_num at h ⊢

end SquareIce.CellGrid.Rect
