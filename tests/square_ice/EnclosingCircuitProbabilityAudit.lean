import SquareIce.Components.EnclosingCircuitProbability
import Lean

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

/-! Independent full-signature and axiom audit for the candidate module. -/

#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_centeredFaceBox_twice
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_centeredFaceBox_twice
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.circuitInAnnulus_recenter_zero
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.circuitInAnnulus_recenter_zero
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_le_of_enclosing_circuit
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_le_of_enclosing_circuit
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_eq_of_mem
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_eq_of_mem
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.large_component_disjoint_of_enclosing_circuit
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.large_component_disjoint_of_enclosing_circuit
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.componentPotential_eq_of_path_disjoint
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.componentPotential_eq_of_path_disjoint
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_enclosing_circuit
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_enclosing_circuit
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_adjacent_of_not_mem
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_adjacent_of_not_mem
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_path
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_path
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualNestedSignedCircuitEvent
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualNestedSignedCircuitEvent
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualTwoOrientationNestedCircuitEvent
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualTwoOrientationNestedCircuitEvent
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_twoOrientationNestedCircuit_le_measure_protective
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_twoOrientationNestedCircuit_le_measure_protective
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_of_twoOrientation_failure
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_of_twoOrientation_failure
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_nestedSignedCircuit_le_measure_protective
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_nestedSignedCircuit_le_measure_protective
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_pos_of_nestedSignedCircuit_mass_pos
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_pos_of_nestedSignedCircuit_mass_pos
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_one_sub_of_nestedSignedCircuit_mass
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_one_sub_of_nestedSignedCircuit_mass
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_of_uniformPositiveInput
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_of_uniformPositiveInput
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_pos_of_uniformPositiveInput
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_pos_of_uniformPositiveInput
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput_adjacent
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput_adjacent

open Lean Elab Command

elab "#audit_enclosing_circuit_probability" : command => do
  let env ← getEnv
  let mod := `SquareIce.Components.EnclosingCircuitProbability
  let some index := env.getModuleIdx? mod
    | throwError "Candidate module is not imported: {mod}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Candidate module has no declarations: {mod}"
  let publicDeclarations := (env.header.moduleData[index]!.constNames.filter fun declaration =>
    (declaration.toString.splitOn "_private.").length = 1).qsort
    (fun a b => a.toString < b.toString)
  if publicDeclarations.isEmpty then
    throwError "Public dynamic discovery is empty: {mod}"
  let privateDeclarations := declarations.filter fun declaration =>
    (declaration.toString.splitOn "_private.").length > 1
  if privateDeclarations.isEmpty then
    throwError "Canonical-private dynamic discovery is empty: {mod}"
  let expectedPublic : Array Name := #[
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.circuitInAnnulus_recenter_zero,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.componentPotential_eq_of_path_disjoint,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_eq_of_mem,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_le_of_enclosing_circuit,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.large_component_disjoint_of_enclosing_circuit,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_nestedSignedCircuit_le_measure_protective,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_of_twoOrientation_failure,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_of_uniformPositiveInput,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_compl_le_one_sub_of_nestedSignedCircuit_mass,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput_adjacent,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput_adjacent._simp_1_1,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_ge_of_uniformPositiveInput_adjacent._simp_1_2,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_pos_of_nestedSignedCircuit_mass_pos,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_protective_pos_of_uniformPositiveInput,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.measure_twoOrientationNestedCircuit_le_measure_protective,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_adjacent_of_not_mem,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_path,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_centeredFaceBox_twice,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_centeredFaceBox_twice._proof_1_1,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_enclosing_circuit,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualNestedSignedCircuitEvent,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualNestedSignedCircuitEvent._proof_1_1,
    `SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_mem_actualTwoOrientationNestedCircuitEvent]
  let expectedPublic := expectedPublic.qsort (fun a b => a.toString < b.toString)
  unless publicDeclarations == expectedPublic do
    throwError "Public/generated declaration set changed. Expected {expectedPublic.toList}, got {publicDeclarations.toList}"
  let privateSuffixes := #[
    "SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.latticeRadius_le_of_mem_centeredFaceBox",
    "SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.self_mem_centeredFaceBox"]
  unless privateDeclarations.size == privateSuffixes.size do
    throwError "Canonical-private declaration count changed: {privateDeclarations.toList}"
  for suffix in privateSuffixes do
    unless privateDeclarations.any (fun declaration => declaration.toString.endsWith suffix) do
      throwError "Missing canonical-private declaration with suffix {suffix}: {privateDeclarations.toList}"
  logInfo m!"PUBLIC_DYNAMIC_DISCOVERY count={publicDeclarations.size}: {publicDeclarations.toList}"
  logInfo m!"CANONICAL_PRIVATE_DYNAMIC_DISCOVERY count={privateDeclarations.size}: {privateDeclarations.toList}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let some info := (env.setExporting false).find? declaration
      | throwError "Discovered declaration is absent from canonical environment: {declaration}"
    logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"AUDIT_AXIOMS_OK declaration={declaration} axioms={axioms.toList}"
    let stx := mkIdent declaration
    elabCommand (← `(command| #check @$stx))
    elabCommand (← `(command| #print axioms $stx))
  logInfo m!"AUDIT_OK declarations={declarations.size} public={publicDeclarations.size} canonicalPrivate={privateDeclarations.size}"

#audit_enclosing_circuit_probability
