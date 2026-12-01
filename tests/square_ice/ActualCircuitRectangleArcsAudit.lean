import SquareIce.Components.ActualCircuitRectangleArcsClient
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-- Audit every declaration indexed to the new source/client modules, including
private/generated entries.  Missing constant data and unexpected inventories
are errors rather than axiom-free claims. -/
elab "audit_circuit_rectangle_arcs " mod:ident : command => do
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
  let targetModule := `SquareIce.Components.ActualCircuitRectangleArcs
  let clientModule := `SquareIce.Components.ActualCircuitRectangleArcsClient
  let expectedPublic : Array String :=
    if mod.getId == targetModule then #[
      "SquareIce.OrderedRectangleCrossings.crossesFrom_of_signedAgreementCircuit_infix",
      "SquareIce.OrderedRectangleCrossings.crossesFrom_of_signedAgreementPath_infix",
      "SquareIce.OrderedRectangleCrossings.disjoint_arcs_of_jordanNestedAlternatingCircuits",
      "SquareIce.OrderedRectangleCrossings.disjoint_signedAgreementPath_infix_one_neg_one",
      "SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_two",
      "SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_two_of_jordanNestedAlternatingCircuits",
      "SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_two_of_signedAgreementCircuits",
      "SquareIce.OrderedRectangleCrossings.signedAgreementPath_of_isInfix",
      "SquareIce.OrderedRectangleCrossings.two_le_actualOrderedCrossingZ",
      "SquareIce.OrderedRectangleCrossings.two_le_actualOrderedCrossingZ_of_signedAgreementCircuits",
      "SquareIce.OrderedRectangleCrossings.two_le_orderedCrossingCount"]
    else if mod.getId == clientModule then #[
      "SquareIce.OrderedRectangleCrossings.chargedHeight_hasOrderedCrossings_two_via_arcAssembly",
      "SquareIce.OrderedRectangleCrossings.chargedPaths_disjoint_via_infix",
      "SquareIce.OrderedRectangleCrossings.chargedState_two_le_actualOrderedCrossingZ"]
    else #[]
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory: {actualPublic}"
  let expectedPrivate : Array String := #[]
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {actualPrivate}"
  let requiredPublic : Array Name :=
    if mod.getId == targetModule then #[
      `SquareIce.OrderedRectangleCrossings.signedAgreementPath_of_isInfix,
      `SquareIce.OrderedRectangleCrossings.crossesFrom_of_signedAgreementPath_infix,
      `SquareIce.OrderedRectangleCrossings.crossesFrom_of_signedAgreementCircuit_infix,
      `SquareIce.OrderedRectangleCrossings.disjoint_signedAgreementPath_infix_one_neg_one,
      `SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_two,
      `SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_two_of_signedAgreementCircuits,
      `SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_two_of_jordanNestedAlternatingCircuits,
      `SquareIce.OrderedRectangleCrossings.disjoint_arcs_of_jordanNestedAlternatingCircuits,
      `SquareIce.OrderedRectangleCrossings.two_le_actualOrderedCrossingZ,
      `SquareIce.OrderedRectangleCrossings.two_le_actualOrderedCrossingZ_of_signedAgreementCircuits,
      `SquareIce.OrderedRectangleCrossings.two_le_orderedCrossingCount]
    else #[
      `SquareIce.OrderedRectangleCrossings.chargedHeight_hasOrderedCrossings_two_via_arcAssembly,
      `SquareIce.OrderedRectangleCrossings.chargedPaths_disjoint_via_infix,
      `SquareIce.OrderedRectangleCrossings.chargedState_two_le_actualOrderedCrossingZ]
  for declaration in requiredPublic do
    unless publicDeclarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut indexOnly : Array Name := #[]
  for name in publicDeclarations do
    logInfo m!"INVENTORY_PUBLIC {name}"
  for name in privateDeclarations do
    logInfo m!"INVENTORY_PRIVATE {name}"
  for declaration in declarations do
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
  logInfo m!"AUDIT_COUNTS module={mod.getId} declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} private={privateDeclarations.size} compilerIndexOnly={indexOnly.size}"

audit_circuit_rectangle_arcs SquareIce.Components.ActualCircuitRectangleArcs
audit_circuit_rectangle_arcs SquareIce.Components.ActualCircuitRectangleArcsClient
