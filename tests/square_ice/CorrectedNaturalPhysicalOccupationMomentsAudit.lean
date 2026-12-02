import SquareIce.Probability.CorrectedNaturalPhysicalOccupationMoments
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.normalizedSecondMoment_eq_re_scaled_integral_occupation_sub
#check @SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.scaled_integral_occupation_self_sub_im_eq_zero
#check @SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.scaled_integral_occupation_self_sub_nonneg
#check @SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.norm_scaled_integral_occupation_sub_sq_le
#check @SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.sum_norm_scaled_integral_occupation_sub_mesh_sq_le

/-- Exhaustive dynamic audit of every compiler-indexed declaration attributed
 to the new module. Entries lacking `ConstantInfo` are labelled explicitly,
 not filtered out or mistaken for checked declarations. -/
elab "audit_physical_occupation_moments " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "Candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  let declarations := indexed.filter fun name => fullEnv.constants.contains name
  let indexOnly := indexed.filter fun name => !fullEnv.constants.contains name
  if declarations.isEmpty then
    throwError "Candidate module has no declarations: {module}"
  let expected : Array Name := #[
    `SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.normalizedSecondMoment_eq_re_scaled_integral_occupation_sub,
    `SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.scaled_integral_occupation_self_sub_im_eq_zero,
    `SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.scaled_integral_occupation_self_sub_nonneg,
    `SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.norm_scaled_integral_occupation_sub_sq_le,
    `SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalOccupationMoments.sum_norm_scaled_integral_occupation_sub_mesh_sq_le]
  unless expected.all declarations.contains do
    throwError "A required physical occupation-moment declaration is missing"
  let privatePrefix := "_private." ++ module.toString ++ "."
  for name in indexOnly do
    logInfo m!"PHYSICAL_OCCUPATION_AUDIT_INDEX_ONLY|{module}|{name}|ConstantInfo unavailable in full environment"
  for declaration in declarations do
    let isPrivate := declaration.toString.startsWith "_private."
    if isPrivate && !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration in {module}: {declaration}"
    let visibility := if isPrivate then "private" else "publicGenerated"
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"PHYSICAL_OCCUPATION_AUDIT_BEGIN|{module}|{visibility}|{declaration}"
    logInfo m!"PHYSICAL_OCCUPATION_AUDIT_SIGNATURE|{module}|{visibility}|{declaration}|{info.type}"
    let stx := mkIdent declaration
    elabCommand (← `(command| #check @$stx))
    elabCommand (← `(command| #print axioms $stx))
    let axioms ← collectAxioms declaration
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {declaration}: {axioms.toList}"
    logInfo m!"PHYSICAL_OCCUPATION_AUDIT_AXIOMS|{module}|{visibility}|{declaration}|{axioms.toList}"
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith "_private."
  let privateCount := privateDeclarations.size
  logInfo m!"PHYSICAL_OCCUPATION_AUDIT_DONE|{module}|total={declarations.size}|publicGenerated={declarations.size - privateCount}|private={privateCount}|indexOnly={indexOnly.size}|required={expected.size}"

audit_physical_occupation_moments SquareIce.Probability.CorrectedNaturalPhysicalOccupationMoments
