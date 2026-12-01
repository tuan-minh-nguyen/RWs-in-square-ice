import SquareIce.Analysis.O3FinalExpectationClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_dualEnergy_bounds
#print axioms SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_dualEnergy_bounds

#check @SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_dualEnergy_le
#print axioms SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_dualEnergy_le

#check @SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_localized_adjoint_le
#print axioms SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_localized_adjoint_le

#check @SquareIce.FiniteCell.Grid.integral_tileCoarseGap_eq_of_stationary
#print axioms SquareIce.FiniteCell.Grid.integral_tileCoarseGap_eq_of_stationary

#check @SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_dualEnergy_contraction
#print axioms SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_dualEnergy_contraction

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3FinalExpectation
  let some index := env.getModuleIdx? modName
    | throwError "Module is not imported: {modName}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {modName}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let requiredPublic := #[
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_dualEnergy_bounds,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_dualEnergy_le,
    `SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_localized_adjoint_le,
    `SquareIce.FiniteCell.Grid.integral_tileCoarseGap_eq_of_stationary,
    `SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_dualEnergy_contraction]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedPublic := #[
    `SquareIce.FiniteCell.Grid.dualCellEnergy.congr_simp,
    `SquareIce.FiniteCell.Grid.dualCellEnergy.eq_1,
    `SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_dualEnergy_contraction,
    `SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_localized_adjoint_le,
    `SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_localized_adjoint_le._simp_1_1,
    `SquareIce.FiniteCell.Grid.integral_tileCoarseGap_eq_of_stationary,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_dualEnergy_le,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_dualEnergy_bounds].qsort
      (fun a b => a.toString < b.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate : Array String := #[
    "_private.SquareIce.Analysis.O3FinalExpectation.0.SquareIce.FiniteCell.Grid.integrable_indicator_sqrt_mul_and_integral_le",
    "_private.SquareIce.Analysis.O3FinalExpectation.0.SquareIce.FiniteCell.Grid.integral_indicator_mul_le_sqrt_sq",
    "_private.SquareIce.Analysis.O3FinalExpectation.0.SquareIce.FiniteCell.Grid.integral_sqrt_mul_le",
    "_private.SquareIce.Analysis.O3FinalExpectation.0.SquareIce.FiniteCell.Grid.scalar_contraction_with_linear_term",
    "_private.SquareIce.Analysis.O3FinalExpectation.0.SquareIce.FiniteCell.Grid.tileActualFluxEnergy_eq_normalized"].qsort
      (fun a b => a < b)
  unless publicDeclarations == expectedPublic do
    throwError "Unexpected public/generated declaration inventory: {publicDeclarations}"
  unless privateNames == expectedPrivate do
    throwError "Unexpected canonical-private declaration inventory: {privateNames}"
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    let kind := if isCompilerPrivate declaration then "AUDITED_PRIVATE" else "AUDITED_PUBLIC"
    logInfo m!"{kind} @{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"{kind}_AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"AUDIT_COUNTS declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} private={privateDeclarations.size}"
