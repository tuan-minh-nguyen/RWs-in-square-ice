import SquareIce.Components.CoherentBandAndShear
import SquareIce.Components.EnclosingCircuitProbability
import Lean

/-! We check the declarations and their axiom dependencies in the proofs of the
band estimates, the enclosing circuit bounds and the cutoff comparison. -/

open Lean Elab Command

private def momentsRequired : Array Name := #[
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.radiusActiveBetween_iff_of_selectedField_eq,
  `SquareIce.ComponentBandBridge.O1O3CoherentBatch.selectedFieldCoherent_conditionalNormalizedBandBetween]

private def coherentRequired : Array Name := #[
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

private def geometryRequired : Array Name := #[
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_centeredFaceBox_twice,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.circuitInAnnulus_recenter_zero,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_le_of_enclosing_circuit,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_adjacent_of_not_mem,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_path]

private def protectiveRequired : Array Name := #[
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_eq_of_mem,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.large_component_disjoint_of_enclosing_circuit,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.componentPotential_eq_of_path_disjoint,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_enclosing_circuit,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualNestedSignedCircuitEvent,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualTwoOrientationNestedCircuitEvent,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_twoOrientationNestedCircuit_le_measure_protective,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_of_twoOrientation_failure,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_nestedSignedCircuit_le_measure_protective,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_pos_of_nestedSignedCircuit_mass_pos,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_one_sub_of_nestedSignedCircuit_mass,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_of_uniformPositiveInput,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_pos_of_uniformPositiveInput,
  `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput_adjacent]

private def protectedCutoffRequired : Array Name := #[
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.potentialShear_flux_norm_sq,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.observableCoarse_potentialShear_le,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.integral_protective_quadraticShear_le_pureFlux,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.integral_protective_coarse_difference_eq_quadratic,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.integral_indicator_response_le,
  `SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison.integral_indicator_response_le_of_sq_bound]

elab "#audit_band_and_circuit" : command => do
  let env ← getEnv
  let modules : Array (Name × Array Name) := #[
    (`SquareIce.Components.CoherentBandMomentsAE, momentsRequired),
    (`SquareIce.Components.CoherentBandAndShear, coherentRequired),
    (`SquareIce.Components.EnclosingCircuitGeometry, geometryRequired),
    (`SquareIce.Components.EnclosingCircuitProbability, protectiveRequired),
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
    if mod == `SquareIce.Components.EnclosingCircuitProbability then
      let privateSuffixes := #[
        "SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.latticeRadius_le_of_mem_centeredFaceBox",
        "SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.self_mem_centeredFaceBox"]
      unless privateDeclarations.size == privateSuffixes.size do
        throwError "Canonical-private declaration count changed: {privateDeclarations.toList}"
      for suffix in privateSuffixes do
        unless privateDeclarations.any (fun declaration => declaration.toString.endsWith suffix) do
          throwError "Missing canonical-private declaration with suffix {suffix}: {privateDeclarations.toList}"
    for declaration in declarations do
      let some _ := (env.setExporting false).find? declaration
        | throwError "Discovered declaration absent from environment: {declaration}"
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "Forbidden recursive axiom dependency in {declaration}: {axioms.toList}"
      let stx := mkIdent declaration
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    logInfo m!"AUDIT_OK module={mod} declarations={declarations.size} public={publicDeclarations.size} canonicalPrivate={privateDeclarations.size}"

#audit_band_and_circuit
