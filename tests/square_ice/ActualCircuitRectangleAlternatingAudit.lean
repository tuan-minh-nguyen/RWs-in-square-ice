import SquareIce.Components.ActualCircuitRectangleAlternatingClient
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-- Audit every declaration indexed to the new source/client modules, including
private/generated entries.  Missing constant data and unexpected inventories
are errors rather than axiom-free claims. -/
elab "audit_circuit_rectangle_alternating " mod:ident : command => do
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
  let targetModule := `SquareIce.Components.ActualCircuitRectangleAlternating
  let clientModule := `SquareIce.Components.ActualCircuitRectangleAlternatingClient
  let expectedPublic : Array String :=
    if mod.getId == targetModule then #[
      "SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_alternating",
      "SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_alternating._proof_1_2",
      "SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_alternating_of_signedAgreementPaths",
      "SquareIce.OrderedRectangleCrossings.rectangleAlternatingStarts",
      "SquareIce.OrderedRectangleCrossings.rectangleAlternatingStarts._proof_1",
      "SquareIce.OrderedRectangleCrossings.rectangleAlternatingStarts._proof_2",
      "SquareIce.OrderedRectangleCrossings.rectangleAlternatingStarts.eq_1",
      "SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts",
      "SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts._proof_1_1",
      "SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts._proof_1_2",
      "SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts._proof_1_4",
      "SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts._proof_1_5",
      "SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts._proof_1_6",
      "SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts._proof_1_7",
      "SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts._proof_1_8",
      "SquareIce.OrderedRectangleCrossings.two_mul_le_actualOrderedCrossingZ",
      "SquareIce.OrderedRectangleCrossings.two_mul_le_orderedCrossingCount"]
    else if mod.getId == clientModule then #[
      "SquareIce.OrderedRectangleCrossings.chargedHeight_hasOrderedCrossings_four",
      "SquareIce.OrderedRectangleCrossings.chargedHeight_hasOrderedCrossings_four._proof_1_1",
      "SquareIce.OrderedRectangleCrossings.chargedMinusPathLower",
      "SquareIce.OrderedRectangleCrossings.chargedMinusPathLower.eq_1",
      "SquareIce.OrderedRectangleCrossings.chargedMinusPathLower_crosses",
      "SquareIce.OrderedRectangleCrossings.chargedMinusPathLower_crosses._simp_1_2",
      "SquareIce.OrderedRectangleCrossings.chargedMinusPathLower_signed",
      "SquareIce.OrderedRectangleCrossings.chargedPlusPathLower",
      "SquareIce.OrderedRectangleCrossings.chargedPlusPathLower.eq_1",
      "SquareIce.OrderedRectangleCrossings.chargedPlusPathLower_crosses",
      "SquareIce.OrderedRectangleCrossings.chargedPlusPathLower_crosses._simp_1_2",
      "SquareIce.OrderedRectangleCrossings.chargedPlusPathLower_signed",
      "SquareIce.OrderedRectangleCrossings.chargedState_four_le_actualOrderedCrossingZ"]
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
      `SquareIce.OrderedRectangleCrossings.rectangleAlternatingStarts,
      `SquareIce.OrderedRectangleCrossings.strictMono_rectangleAlternatingStarts,
      `SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_alternating,
      `SquareIce.OrderedRectangleCrossings.hasOrderedCrossings_alternating_of_signedAgreementPaths,
      `SquareIce.OrderedRectangleCrossings.two_mul_le_orderedCrossingCount,
      `SquareIce.OrderedRectangleCrossings.two_mul_le_actualOrderedCrossingZ]
    else #[
      `SquareIce.OrderedRectangleCrossings.chargedPlusPathLower,
      `SquareIce.OrderedRectangleCrossings.chargedMinusPathLower,
      `SquareIce.OrderedRectangleCrossings.chargedPlusPathLower_signed,
      `SquareIce.OrderedRectangleCrossings.chargedMinusPathLower_signed,
      `SquareIce.OrderedRectangleCrossings.chargedPlusPathLower_crosses,
      `SquareIce.OrderedRectangleCrossings.chargedMinusPathLower_crosses,
      `SquareIce.OrderedRectangleCrossings.chargedHeight_hasOrderedCrossings_four,
      `SquareIce.OrderedRectangleCrossings.chargedState_four_le_actualOrderedCrossingZ]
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

audit_circuit_rectangle_alternating SquareIce.Components.ActualCircuitRectangleAlternating
audit_circuit_rectangle_alternating SquareIce.Components.ActualCircuitRectangleAlternatingClient
