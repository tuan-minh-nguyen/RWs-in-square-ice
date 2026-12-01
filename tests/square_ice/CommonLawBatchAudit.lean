import SquareIce.TorusLimit.CommonLawBatch

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/- Audit every declaration attributed to the canonical-relative module.  The
literal checks below include canonical-private names via `mkIdent`; the
independent recursive axiom guard covers the whole exact inventory. -/
elab "audit_o1_common_law " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {mod.getId}"
  let privatePrefix := "_private.SquareIce.TorusLimit.CommonLawBatch."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  if publicDeclarations.isEmpty then
    throwError "No public/generated declarations found in {mod.getId}"
  if privateDeclarations.isEmpty then
    throwError "No canonical-private declarations found in {mod.getId}"
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Uncategorized declaration in {mod.getId}"
  let expectedPublic : Array String := #[
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.agreementDiagonal_iff_of_selectedField_eq",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.coherentE3_of_commonLimit",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.embeddedAgreementEdges_eq_of_selectedField_eq",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.integral_markedSignEvent_fixedStratum",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.integral_markedSignEvent_of_commonLimit",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.measurePreserving_nativeFlip_of_commonLimit",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.planarExternalBoundaryEdges_eq_of_selectedField_eq",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.planarRadiusGt_iff_of_selectedField_eq",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.simultaneous_markedSignLaw_of_commonLimit",
    "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.simultaneous_nativeE1_DLR_coherentE3_of_commonLimit",
    "SquareIce.TorusLimit.CommonLimitConstruction.exists_commonLimit_heightVariance_coherentE3",
    "SquareIce.TorusLimit.CommonLimitConstruction.exists_commonLimit_nativeDLR_coherentE3",
    "SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_balancedLimit_and_transpose.congr_simp",
    "SquareIce.TorusLimit.O1PlanarBatch.closure_subset_fill",
    "SquareIce.TorusLimit.O1PlanarBatch.closure_subset_fill._simp_1_1",
    "SquareIce.TorusLimit.O1PlanarBatch.closure_subset_fill._simp_1_2",
    "SquareIce.TorusLimit.O1PlanarBatch.externalEdge_subset_fill",
    "SquareIce.TorusLimit.O1PlanarBatch.measure_inter_radius_gt_le_of_source_conditional",
    "SquareIce.TorusLimit.O1PlanarBatch.measure_inter_radius_gt_le_source_defect",
    "SquareIce.TorusLimit.O1PlanarBatch.planarComponent_eq_of_local_agreement",
    "SquareIce.TorusLimit.O1PlanarBatch.planarRadiusGt_iff_of_component_eq"]
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory: {actualPublic}"
  let expectedPrivate : Array String := #[
    "_private.SquareIce.TorusLimit.CommonLawBatch.0.SquareIce.TorusLimit.CommonLimitConstruction.of_balancedLimitAndTranspose_law"]
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {actualPrivate}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
  for name in publicDeclarations do
    logInfo m!"O1_PUBLIC {name}"
  for name in privateDeclarations do
    logInfo m!"O1_PRIVATE {name}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"O1_SIGNATURE @{declaration} : {info.type}"
    let stx := mkIdent declaration
    elabCommand (← `(command| #check @$stx))
    elabCommand (← `(command| #print axioms $stx))
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"O1_AXIOM_GUARD @{declaration}: {axioms.toList}"
  logInfo m!"O1_DISCOVERY_COUNTS total={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size}"

audit_o1_common_law SquareIce.TorusLimit.CommonLawBatch
