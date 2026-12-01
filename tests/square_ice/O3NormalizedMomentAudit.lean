import SquareIce.Analysis.O3NestedNormalizedContraction
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-- Audit the complete dynamic declaration inventory, including generated and
canonical-private declarations, print every full signature, and independently
collect every declaration's axioms. -/
elab "audit_normalized_moment " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {mod.getId}"
  let privatePrefix := "_private." ++ mod.getId.toString ++ "."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Uncategorized declaration in {mod.getId}"
  let expectedPublic : Array String :=
    if mod.getId == `SquareIce.Analysis.O3NormalizedMoment then #[
      "SquareIce.FiniteCell.Grid.dualCellEnergy_normalized_add",
      "SquareIce.FiniteCell.Grid.dualCellEnergy_normalized_le",
      "SquareIce.FiniteCell.Grid.sqrt_integral_dualCellEnergy_normalized_sq_le"]
    else if mod.getId == `SquareIce.Analysis.O3NormalizedMomentClient then #[
      "SquareIce.FiniteCell.Grid.integral_polynomial_cutoff_dualEnergy_contraction_with_operator_moment"]
    else if mod.getId == `SquareIce.Analysis.O3NestedPoincare then #[
      "SquareIce.FiniteCell.Grid.actual_tiled_adjointHarmonic_poincare_sq_of_scale",
      "SquareIce.FiniteCell.Grid.nested_actual_dualGradient_cutoff_oscillation",
      "SquareIce.FiniteCell.Grid.nested_adjointHarmonic_local_poincare_sq",
      "SquareIce.FiniteCell.Grid.nested_polynomial_cutoff_oscillation"]
    else if mod.getId == `SquareIce.Analysis.O3NestedNormalizedContraction then #[
      "SquareIce.FiniteCell.Grid.integral_nested_dualEnergy_contraction_with_operator_moment"]
    else #[]
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory in {mod.getId}: {actualPublic}"
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate.isEmpty do
    throwError "Unexpected canonical-private inventory in {mod.getId}: {actualPrivate}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut indexOnly : Array Name := #[]
  for name in publicDeclarations do
    logInfo m!"INVENTORY_PUBLIC module={mod.getId} {name}"
  for name in privateDeclarations do
    logInfo m!"INVENTORY_PRIVATE module={mod.getId} {name}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
    match fullEnv.find? declaration with
    | none =>
        indexOnly := indexOnly.push declaration
        logInfo m!"COMPILER_INDEX_ONLY @{declaration}: no axiom-free claim"
    | some info =>
        let kind := if declaration.toString.startsWith "_private." then
          "AUDITED_PRIVATE" else "AUDITED_PUBLIC"
        logInfo m!"{kind} @{declaration} : {info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        let axioms ← collectAxioms declaration
        unless axioms.all allowed.contains do
          throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
        logInfo m!"{kind}_AXIOMS @{declaration}: {axioms.toList}"
  unless indexOnly.isEmpty do
    throwError "Unexpected compiler-index-only entries: {indexOnly}"
  logInfo m!"AUDIT_COUNTS module={mod.getId} declarations={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size} compilerIndexOnly={indexOnly.size}"

audit_normalized_moment SquareIce.Analysis.O3NestedPoincare
audit_normalized_moment SquareIce.Analysis.O3NormalizedMoment
audit_normalized_moment SquareIce.Analysis.O3NormalizedMomentClient
audit_normalized_moment SquareIce.Analysis.O3NestedNormalizedContraction
