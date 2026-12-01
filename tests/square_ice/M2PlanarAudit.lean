import SquareIce.Components.HeightGauge
import SquareIce.Components.BoundedOddComponent
import SquareIce.TorusLimit.AgreementPlanarGeometry
import SquareIce.TorusLimit.FilledPlanarRegion
import SquareIce.TorusLimit.OddFaceInPlanarComponent
import SquareIce.TorusLimit.PlaneAgreementComponents
import SquareIce.TorusLimit.PlanarComponentRadius
import SquareIce.TorusLimit.PlanarExternalBoundary
import SquareIce.TorusLimit.UnpinnedComponentFiniteness
import SquareIce.TorusLimit.M2PlanarRadiusPaperClient

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-- Exact fresh inventory captured from the integrated sources. Any addition,
deletion, rename, or module move fails `M2PlanarAudit`. -/
private def m2ExpectedInventory : Array (String × Array String) := #[
  ("SquareIce.Components.HeightGauge", #[
    "SquareIce.AgreementDiagonal.eq_1",
    "SquareIce.OddOpenStep.eq_1",
    "SquareIce.ZeroStep.eq_1",
    "SquareIce.agreementDiagonal_sub_even_iff",
    "SquareIce.complementComponent_normalizedHeight_eq_of_heightRep",
    "SquareIce.complementComponent_sub_even",
    "SquareIce.dualFill_sub_even",
    "SquareIce.dualFill_sub_even._simp_1_2",
    "SquareIce.dualRadius_sub_even",
    "SquareIce.evenSpin_sub_even",
    "SquareIce.evenSpin_sub_even._proof_1_1",
    "SquareIce.normalizedHeight_eq_sub_origin",
    "SquareIce.oddOpenStep_sub_even_iff",
    "SquareIce.oddSpin_sub_even",
    "SquareIce.oddSpin_sub_even._proof_1_1",
    "_private.SquareIce.Components.HeightGauge.0.SquareIce.signPow_ne_zero"
  ]),
  ("SquareIce.Components.BoundedOddComponent", #[
    "SquareIce.BoundedOddComponent",
    "SquareIce.BoundedOddComponent.complementComponent_representative",
    "SquareIce.BoundedOddComponent.fill",
    "SquareIce.BoundedOddComponent.fill_ofSeed",
    "SquareIce.BoundedOddComponent.finite_complementComponent_representative",
    "SquareIce.BoundedOddComponent.ofSeed",
    "SquareIce.BoundedOddComponent.ofSeed._boxed",
    "SquareIce.BoundedOddComponent.ofSeed._proof_1",
    "SquareIce.BoundedOddComponent.ofSeed_eq_of_mem",
    "SquareIce.BoundedOddComponent.potential",
    "SquareIce.BoundedOddComponent.potential_ofSeed",
    "SquareIce.BoundedOddComponent.representative",
    "SquareIce.BoundedOddComponent.representative._proof_1"
  ]),
  ("SquareIce.TorusLimit.AgreementPlanarGeometry", #[
    "SquareIce.TorusLimit.agreementDiagonal_of_componentBoundary",
    "SquareIce.TorusLimit.embeddedAgreementEdges",
    "SquareIce.TorusLimit.embeddedAgreementEdges.eq_1",
    "SquareIce.TorusLimit.embeddedAgreementEdges_sub_even",
    "SquareIce.TorusLimit.finite_complementComponent_of_isBounded_planar",
    "SquareIce.TorusLimit.finite_complementComponent_of_isBounded_planar._simp_1_1",
    "SquareIce.TorusLimit.finite_complementComponent_of_isBounded_planar._simp_1_2",
    "SquareIce.TorusLimit.finite_complementComponent_of_isBounded_planar._simp_1_3",
    "SquareIce.TorusLimit.finite_complementComponent_of_isBounded_planar._simp_1_4",
    "SquareIce.TorusLimit.oddOpenStep_segment_subset_agreementComplement",
    "SquareIce.TorusLimit.toReal_mem_planarComponent_of_mem_complementComponent",
    "_private.SquareIce.TorusLimit.AgreementPlanarGeometry.0.SquareIce.TorusLimit.oddFace_mem_agreementComplement",
    "_private.SquareIce.TorusLimit.AgreementPlanarGeometry.0.SquareIce.TorusLimit.oddFace_mem_agreementComplement._abel_1_1",
    "_private.SquareIce.TorusLimit.AgreementPlanarGeometry.0.SquareIce.TorusLimit.oddFace_mem_agreementComplement._proof_1_2"
  ]),
  ("SquareIce.TorusLimit.FilledPlanarRegion", #[
    "SquareIce.TorusLimit.connectedComponentIn_subset_closedBall_of_isBounded",
    "SquareIce.TorusLimit.filledPlanarRegion",
    "SquareIce.TorusLimit.filledPlanarRegion_eq_compl_exterior",
    "SquareIce.TorusLimit.filledPlanarRegion_subset_closedBall",
    "SquareIce.TorusLimit.subset_filledPlanarRegion",
    "SquareIce.TorusLimit.subset_filledPlanarRegion._simp_1_1",
    "SquareIce.TorusLimit.subset_filledPlanarRegion._simp_1_2",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.isPreconnected_compl_planarClosedBall",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.isPreconnected_compl_planarClosedBall._simp_1_1",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.isPreconnected_compl_planarClosedBall._simp_1_2",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.isPreconnected_compl_planarClosedBall._simp_1_3",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.isPreconnected_compl_planarClosedBall._simp_1_4",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.isPreconnected_compl_planarClosedBall._simp_1_5",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.isPreconnected_compl_planarClosedBall._simp_1_6",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.isPreconnected_compl_planarClosedBall._simp_1_7",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.not_isBounded_compl_planarClosedBall",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.not_isBounded_compl_planarClosedBall._simp_1_1",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.not_isBounded_compl_planarClosedBall._simp_1_2",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.not_isBounded_compl_planarClosedBall._simp_1_3",
    "_private.SquareIce.TorusLimit.FilledPlanarRegion.0.SquareIce.TorusLimit.not_isBounded_connectedComponentIn_of_outside"
  ]),
  ("SquareIce.TorusLimit.OddFaceInPlanarComponent", #[
    "SquareIce.TorusLimit.exists_oddFace_mem_planarComponent",
    "SquareIce.TorusLimit.exists_oddFace_segment_subset_agreementComplement",
    "SquareIce.TorusLimit.exists_oddFace_segment_subset_agreementComplement._proof_1_1",
    "SquareIce.TorusLimit.isBounded_planarComponent_of_allOddFaces",
    "_private.SquareIce.TorusLimit.OddFaceInPlanarComponent.0.SquareIce.TorusLimit.convex_combination_mem_open_interval",
    "_private.SquareIce.TorusLimit.OddFaceInPlanarComponent.0.SquareIce.TorusLimit.even_line_of_mem_embeddedAgreementEdges",
    "_private.SquareIce.TorusLimit.OddFaceInPlanarComponent.0.SquareIce.TorusLimit.even_line_of_mem_embeddedAgreementEdges._proof_1_1",
    "_private.SquareIce.TorusLimit.OddFaceInPlanarComponent.0.SquareIce.TorusLimit.even_line_of_mem_embeddedAgreementEdges._proof_1_2",
    "_private.SquareIce.TorusLimit.OddFaceInPlanarComponent.0.SquareIce.TorusLimit.not_even_between",
    "_private.SquareIce.TorusLimit.OddFaceInPlanarComponent.0.SquareIce.TorusLimit.not_even_between._proof_1_1"
  ]),
  ("SquareIce.TorusLimit.PlaneAgreementComponents", #[
    "SquareIce.TorusLimit.HasSurroundingAgreementCircuit",
    "SquareIce.TorusLimit.hasSurroundingAgreementCircuit_of_jordanNested",
    "SquareIce.TorusLimit.measure_componentRadiusTop_gt_le_no_surroundingCircuit",
    "SquareIce.TorusLimit.measure_componentRadiusTop_gt_le_of_nested_circuit_tail",
    "SquareIce.TorusLimit.measure_componentRadiusTop_gt_le_of_nested_circuit_tail._proof_1_1",
    "SquareIce.TorusLimit.planarComponent_subset_of_surroundingAgreementCircuit",
    "SquareIce.TorusLimit.planarComponent_subset_of_surroundingAgreementCircuit._proof_1_1",
    "_private.SquareIce.TorusLimit.PlaneAgreementComponents.0.SquareIce.TorusLimit.componentRadiusTop_of_unpinned_heightRep"
  ]),
  ("SquareIce.TorusLimit.PlanarComponentRadius", #[
    "SquareIce.TorusLimit.PlanarComponentRadiusGt",
    "SquareIce.TorusLimit.ae_allPlanarComponents_bounded_of_circuit_tail",
    "SquareIce.TorusLimit.filledPlanarComponent_radius_le_of_surroundingAgreementCircuit",
    "SquareIce.TorusLimit.filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit",
    "SquareIce.TorusLimit.measure_filledPlanarComponent_radius_gt_le_circuit_defect",
    "SquareIce.TorusLimit.measure_filledPlanarComponent_radius_gt_le_power",
    "SquareIce.TorusLimit.measure_filledPlanarComponent_radius_gt_le_power._proof_1_1",
    "_private.SquareIce.TorusLimit.PlanarComponentRadius.0.SquareIce.TorusLimit.hasSurroundingAgreementCircuit_sub_even_iff",
    "_private.SquareIce.TorusLimit.PlanarComponentRadius.0.SquareIce.TorusLimit.measurableSet_hasSurroundingAgreementCircuit",
    "_private.SquareIce.TorusLimit.PlanarComponentRadius.0.SquareIce.TorusLimit.signedAgreementCircuit_of_spin_mul_on_vertices",
    "_private.SquareIce.TorusLimit.PlanarComponentRadius.0.SquareIce.TorusLimit.signedAgreementCircuit_of_spin_mul_on_vertices._proof_1_1",
    "_private.SquareIce.TorusLimit.PlanarComponentRadius.0.SquareIce.TorusLimit.toReal_mem_closedBall_of_mem_centeredFaceBox",
    "_private.SquareIce.TorusLimit.PlanarComponentRadius.0.SquareIce.TorusLimit.toReal_mem_closedBall_of_mem_centeredFaceBox._simp_1_1",
    "_private.SquareIce.TorusLimit.PlanarComponentRadius.0.SquareIce.TorusLimit.toReal_mem_closedBall_of_mem_centeredFaceBox._simp_1_2"
  ]),
  ("SquareIce.TorusLimit.PlanarExternalBoundary", #[
    "SquareIce.TorusLimit.planarExternalBoundaryEdges",
    "SquareIce.TorusLimit.planarExternalBoundaryEdges.eq_1",
    "SquareIce.TorusLimit.planarExternalBoundaryEdges_eq_of_exteriorPoint",
    "SquareIce.TorusLimit.planarExternalBoundaryEdges_finite",
    "SquareIce.TorusLimit.planarExternalBoundaryEdges_swap"
  ]),
  ("SquareIce.TorusLimit.UnpinnedComponentFiniteness", #[
    "SquareIce.TorusLimit.ae_allOddFacesFinite_of_unpinned_agreementComponents",
    "SquareIce.TorusLimit.ae_finiteComponentAt_of_unpinned_agreementComponents",
    "SquareIce.TorusLimit.measurableSet_complementComponent_eq_finite"
  ]),
  ("SquareIce.TorusLimit.M2PlanarRadiusPaperClient", #[
    "SquareIce.TorusLimit.ae_allPlanarComponents_bounded_of_two_mul_circuit_tail",
    "SquareIce.TorusLimit.measure_filledPlanarComponent_radius_gt_le_two_mul_power",
    "SquareIce.TorusLimit.measure_filledPlanarComponent_radius_gt_le_two_mul_power._proof_1_1"
  ])
]

/-- Discover every declaration attributed to each exact canonical-relative
module, including generated and canonical-private declarations. Print a full
explicit signature and an individual axiom report, then independently compute
the recursive axiom closure. -/
elab "audit_m2_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {mod.getId}"
  let some expected := m2ExpectedInventory.find? fun entry => entry.1 == mod.getId.toString
    | throwError "No frozen inventory for {mod.getId}"
  let actualNames := declarations.map fun name => name.toString
  unless actualNames == expected.2 do
    throwError "Unexpected declaration inventory in {mod.getId}: {actualNames}"
  let privatePrefix := "_private." ++ mod.getId.toString ++ "."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Noncanonical or uncategorized private declaration in {mod.getId}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  logInfo m! "M2_MODULE {mod.getId} total={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size}"
  for declaration in declarations do
    logInfo m! "M2_DISCOVER @{declaration}"
    match fullEnv.find? declaration with
    | some info =>
      logInfo m! "M2_SIGNATURE @{declaration} : {info.type}"
      let stx := mkIdent declaration
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
      logInfo m! "M2_AXIOM_GUARD @{declaration}: {axioms.toList}"
    | none =>
      -- `const2ModIdx` also contains compiler IR `extraConstNames`, which
      -- deliberately have no kernel declaration or kernel signature.
      logInfo m! "M2_CODEGEN_EXTRA @{declaration} (no kernel declaration)"
  logInfo m! "M2_MODULE_DONE {mod.getId}"

audit_m2_module SquareIce.Components.HeightGauge
audit_m2_module SquareIce.Components.BoundedOddComponent
audit_m2_module SquareIce.TorusLimit.AgreementPlanarGeometry
audit_m2_module SquareIce.TorusLimit.FilledPlanarRegion
audit_m2_module SquareIce.TorusLimit.OddFaceInPlanarComponent
audit_m2_module SquareIce.TorusLimit.PlaneAgreementComponents
audit_m2_module SquareIce.TorusLimit.PlanarComponentRadius
audit_m2_module SquareIce.TorusLimit.PlanarExternalBoundary
audit_m2_module SquareIce.TorusLimit.UnpinnedComponentFiniteness
audit_m2_module SquareIce.TorusLimit.M2PlanarRadiusPaperClient
