import SquareIce.Components.ActualCircuitRectangleExtractionClient
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-- Audit every declaration indexed to the new extraction source/client,
including generated and private declarations. -/
elab "audit_circuit_rectangle_extraction " mod:ident : command => do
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
  let targetModule := `SquareIce.Components.ActualCircuitRectangleExtraction
  let clientModule := `SquareIce.Components.ActualCircuitRectangleExtractionClient
  let numbered (stem : String) (count : Nat) : Array String :=
    (List.range count).toArray.map fun k => stem ++ toString (k + 1)
  let extractionStem := "SquareIce.OrderedRectangleCrossings."
  let expectedPublic : Array String :=
    (if mod.getId == targetModule then #[
      extractionStem ++ "crossingProgress_step",
      extractionStem ++ "exists_crossesFrom_of_signedAgreementCircuit_indices",
      extractionStem ++ "exists_crossesFrom_of_signedAgreementCircuit_reverse_indices",
      extractionStem ++ "exists_crossesFrom_of_signedAgreementPath_indices",
      extractionStem ++ "exists_crossesFrom_of_signedAgreementPath_reverse_indices",
      extractionStem ++ "exists_index_eq_of_isChain",
      extractionStem ++ "exists_index_eq_of_unitSteps"] ++
      numbered (extractionStem ++ "crossingProgress_step._proof_1_") 6 ++
      numbered (extractionStem ++ "exists_crossesFrom_of_signedAgreementPath_indices._proof_1_") 18 ++
      numbered (extractionStem ++ "exists_crossesFrom_of_signedAgreementPath_reverse_indices._proof_1_") 6 ++
      numbered (extractionStem ++ "exists_index_eq_of_isChain._proof_1_") 3 ++
      numbered (extractionStem ++ "exists_index_eq_of_unitSteps._proof_1_") 11
    else if mod.getId == clientModule then #[
      extractionStem ++ "rectangleExtractionCircuit",
      extractionStem ++ "rectangleExtractionCircuit.eq_1",
      extractionStem ++ "rectangleExtractionCircuit_canonical_cut",
      extractionStem ++ "rectangleExtractionCircuit_canonical_cut._proof_1_2",
      extractionStem ++ "rectangleExtractionCircuit_canonical_cut._proof_1_3",
      extractionStem ++ "rectangleExtractionCircuit_order",
      extractionStem ++ "rectangleExtractionCircuit_reverse_cut",
      extractionStem ++ "rectangleExtractionCircuit_signed",
      extractionStem ++ "rectangleExtractionCircuit_signed._simp_1_2"]
    else #[]).qsort (fun a b => a < b)
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory: {actualPublic}"
  let expectedPrivate : Array String := #[]
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {actualPrivate}"
  let requiredPublic : Array Name :=
    if mod.getId == targetModule then #[
      `SquareIce.OrderedRectangleCrossings.crossingProgress_step,
      `SquareIce.OrderedRectangleCrossings.exists_crossesFrom_of_signedAgreementCircuit_indices,
      `SquareIce.OrderedRectangleCrossings.exists_crossesFrom_of_signedAgreementCircuit_reverse_indices,
      `SquareIce.OrderedRectangleCrossings.exists_crossesFrom_of_signedAgreementPath_indices,
      `SquareIce.OrderedRectangleCrossings.exists_crossesFrom_of_signedAgreementPath_reverse_indices,
      `SquareIce.OrderedRectangleCrossings.exists_index_eq_of_isChain,
      `SquareIce.OrderedRectangleCrossings.exists_index_eq_of_unitSteps]
    else #[
      `SquareIce.OrderedRectangleCrossings.rectangleExtractionCircuit,
      `SquareIce.OrderedRectangleCrossings.rectangleExtractionCircuit_canonical_cut,
      `SquareIce.OrderedRectangleCrossings.rectangleExtractionCircuit_order,
      `SquareIce.OrderedRectangleCrossings.rectangleExtractionCircuit_reverse_cut,
      `SquareIce.OrderedRectangleCrossings.rectangleExtractionCircuit_signed]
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
        logInfo m!"COMPILER_INDEX_ONLY @{declaration}: no declaration-assumptions claim"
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

audit_circuit_rectangle_extraction SquareIce.Components.ActualCircuitRectangleExtraction
audit_circuit_rectangle_extraction SquareIce.Components.ActualCircuitRectangleExtractionClient
