import SquareIce.Analysis.O3ActualCellCenteringClient

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/- Discover the complete module-index inventory, including generated and
canonical-private declarations. Index entries without ConstantInfo are reported
separately and are never described as axiom-free. -/
elab "audit_o3_cell_centering " mod:ident : command => do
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
  let targetModule := `SquareIce.Analysis.O3ActualCellCentering
  let expectedPublic : Array String :=
    if mod.getId == targetModule then #[
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.cumulativeCellObservable",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.cumulativeCellObservable.congr_simp",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integrable_cumulativeCellObservable_centered_mul",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integrable_cumulativeCellObservable_mul",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_gridAverage_sq",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_gridAverage_sq._simp_1_2",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_gridAverage_sq._simp_1_3",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_gridAverage_sq._simp_1_4",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_gridAverage_sq._simp_1_5",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_gridAverage_sq._simp_1_6",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_gridAverage_sq._simp_1_7",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_gridAverage_sq._simp_1_8",
      "SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_cumulativeCellObservable_centered_mul"]
    else #[
      "SquareIce.ComponentBandBridge.O3ActualCellCenteringClient.native_actualCoarse_centered_integrable"]
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory: {actualPublic}"
  let expectedPrivate : Array String :=
    if mod.getId == targetModule then #[
      "_private.SquareIce.Analysis.O3ActualCellCentering.0.SquareIce.ComponentBandBridge.O3ActualCellCentering.actualCellMap",
      "_private.SquareIce.Analysis.O3ActualCellCentering.0.SquareIce.ComponentBandBridge.O3ActualCellCentering.actualCellMap.congr_simp",
      "_private.SquareIce.Analysis.O3ActualCellCentering.0.SquareIce.ComponentBandBridge.O3ActualCellCentering.actualCellMap_apply",
      "_private.SquareIce.Analysis.O3ActualCellCentering.0.SquareIce.ComponentBandBridge.O3ActualCellCentering.integral_centered_mul_eq_of_integrable"]
    else #[]
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {actualPrivate}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut indexOnly : Array Name := #[]
  for name in publicDeclarations do
    logInfo m!"O3_PUBLIC {name}"
  for name in privateDeclarations do
    logInfo m!"O3_PRIVATE {name}"
  for declaration in declarations do
    match fullEnv.find? declaration with
    | none =>
        indexOnly := indexOnly.push declaration
        logInfo m!"O3_INDEX_ONLY {declaration}"
    | some info =>
        logInfo m!"O3_SIGNATURE @{declaration} : {info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        let axioms ← collectAxioms declaration
        unless axioms.all allowed.contains do
          throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
        logInfo m!"O3_AXIOM_GUARD @{declaration}: {axioms.toList}"
  unless indexOnly.isEmpty do
    throwError "Unexpected compiler-index-only entries: {indexOnly}"
  logInfo m!"O3_DISCOVERY_COUNTS module={mod.getId} total={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size} indexOnly={indexOnly.size}"

audit_o3_cell_centering SquareIce.Analysis.O3ActualCellCentering
audit_o3_cell_centering SquareIce.Analysis.O3ActualCellCenteringClient
