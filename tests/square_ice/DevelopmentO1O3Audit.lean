import SquareIce.Components.CoherentBandAndShear
import development.O1O3.EnclosingCircuitProtection
import Lean

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

/-! Independent dynamic declaration, full-signature and recursive-axiom audit
for the repaired development modules and their modified direct dependency. -/

open Lean Elab Command

private def coherentRequired : Array Name := #[
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.radiusActiveBetween_iff_of_selectedField_eq,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.selectedFieldCoherent_conditionalNormalizedBandBetween,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_normalizedBandBetween_le_of_source_bound_coherent,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.exists_normalizedBandBetween_factorial_bound_coherent,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.exists_cumulativeOriginalNormalizedValue_factorial_bound_coherent,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_originalMixed_mul_cumulativeInterval_eq_zero_coherent,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.finiteComponentAt_iff_of_selectedField_eq,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.componentPotentialOrZero_eq_of_selectedField_eq,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.isActiveAt_iff_of_selectedField_eq,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.shellConstantBetween_iff_of_selectedField_eq,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound_coherent,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_cumulativeInterval_potentialShearDatum_linearCorrection_eq_zero_coherent,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_quadraticShear_le_pureFlux_coherent,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.integral_protective_coarse_difference_eq_quadratic_coherent]

private def protectiveRequired : Array Name := #[
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_centeredFaceBox_twice,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.circuitInAnnulus_recenter_zero,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_le_of_enclosing_circuit,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_eq_of_mem,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.large_component_disjoint_of_enclosing_circuit,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.componentPotential_eq_of_path_disjoint,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_enclosing_circuit]

private def protectedCutoffRequired : Array Name := #[
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.potentialShear_flux_norm_sq,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.observableCoarse_potentialShear_le,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.integral_protective_quadraticShear_le_pureFlux,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.integral_protective_coarse_difference_eq_quadratic,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.integral_indicator_response_le,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.integral_indicator_response_le_of_sq_bound]

elab "#audit_m7_development" : command => do
  let env ← getEnv
  let modules : Array (Name × Array Name) := #[
    (`SquareIce.Components.CoherentBandAndShear, coherentRequired),
    (`development.O1O3.EnclosingCircuitProtection, protectiveRequired),
    (`SquareIce.Components.O3ProtectedCutoffComparison, protectedCutoffRequired)]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (mod, required) in modules do
    let some index := env.getModuleIdx? mod
      | throwError "Required module is not imported: {mod}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "No declarations discovered for {mod}"
    let publicDeclarations := (env.header.moduleData[index]!.constNames.filter fun declaration =>
      (declaration.toString.splitOn "_private.").length = 1).qsort
      (fun a b => a.toString < b.toString)
    let privateDeclarations := declarations.filter fun declaration =>
      (declaration.toString.splitOn "_private.").length > 1
    for declaration in required do
      unless publicDeclarations.contains declaration do
        throwError "Required public declaration is absent from {mod}: {declaration}"
    logInfo m!"M7_MODULE module={mod} declarations={declarations.size} public={publicDeclarations.size} canonicalPrivate={privateDeclarations.size}"
    logInfo m!"M7_PUBLIC_DYNAMIC module={mod} declarations={publicDeclarations.toList}"
    logInfo m!"M7_CANONICAL_PRIVATE_DYNAMIC module={mod} declarations={privateDeclarations.toList}"
    for declaration in declarations do
      let some info := (env.setExporting false).find? declaration
        | throwError "Discovered declaration absent from environment: {declaration}"
      logInfo m!"@{declaration} : {info.type}"
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "Forbidden recursive axiom dependency in {declaration}: {axioms.toList}"
      logInfo m!"M7_AUDIT_AXIOMS_OK module={mod} declaration={declaration} axioms={axioms.toList}"
      let stx := mkIdent declaration
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    logInfo m!"M7_AUDIT_OK module={mod} declarations={declarations.size} public={publicDeclarations.size} canonicalPrivate={privateDeclarations.size}"

#audit_m7_development
