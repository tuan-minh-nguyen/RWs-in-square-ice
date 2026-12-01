import SquareIce.Analysis.O3SingleScaleLocalizedClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation
#print axioms SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation

#check @SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le
#print axioms SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le

open Lean Elab Command

/- Enumerate the exact imported module, including generated and canonical
compiler-private declarations. Every full signature and axiom set is checked. -/
run_cmd do
  let env ← getEnv
  let modName := `SquareIce.Analysis.O3SingleScaleLocalized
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
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le]
  for declaration in requiredPublic do
    unless declarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  let isCompilerPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publicDeclarations := declarations.filter (fun name => !isCompilerPrivate name)
  let privateDeclarations := declarations.filter isCompilerPrivate
  let expectedPublic := #[
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le._simp_1_1,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le._simp_1_2,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le._simp_1_3,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le._simp_1_4,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le._simp_1_5,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le._simp_1_6,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_localized_adjoint_le._simp_1_7,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation._simp_1_1,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation._simp_1_2,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation._simp_1_3,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation._simp_1_4,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation._simp_1_5,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation._simp_1_6,
    `SquareIce.FiniteCell.Grid.polynomial_cutoff_oscillation._simp_1_7].qsort (fun a b => a.toString < b.toString)
  let privateNames := (privateDeclarations.map fun name => name.toString).qsort
    (fun a b => a < b)
  let expectedPrivate : Array String := #[]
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
