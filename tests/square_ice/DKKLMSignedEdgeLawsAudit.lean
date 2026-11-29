import SquareIce.TorusLimit.DKKLMSignedEdgeLaws
import Lean

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.ConstantZModFields
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.ConstantZModFields
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.dualConstraintGraph
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.dualConstraintGraph
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.zmodTwoToBool
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.zmodTwoToBool
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.boolToZmodTwo
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.boolToZmodTwo
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.boolToZmodTwo_zmodTwoToBool
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.boolToZmodTwo_zmodTwoToBool
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.zmodTwoToBool_boolToZmodTwo
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.zmodTwoToBool_boolToZmodTwo
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.zmodTwoBoolEquiv
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.zmodTwoBoolEquiv
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.constantZModFieldsEquivComponentSigns
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.constantZModFieldsEquivComponentSigns
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.constantSpinCount_eq_card_componentSigns
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.constantSpinCount_eq_card_componentSigns
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.constantSpinCount_eq_two_pow_components
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.constantSpinCount_eq_two_pow_components
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.edgeState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.edgeState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusOddDiagonal_fst_val
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusOddDiagonal_fst_val
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusOddDiagonal_snd_val
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusOddDiagonal_snd_val
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.dualConstraintGraph_torusOddDiagonal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.dualConstraintGraph_torusOddDiagonal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.constantSpinCount_torusOddDiagonal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.constantSpinCount_torusOddDiagonal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.oddSpinCompletionCount_congr
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.oddSpinCompletionCount_congr
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.componentSpinState_valid_of_subset
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.componentSpinState_valid_of_subset
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.oddSpinCompletionCount_of_subset
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.oddSpinCompletionCount_of_subset
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.two_mul_oddSpinCompletionCount
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.two_mul_oddSpinCompletionCount
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusSignedCoupling_empty
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusSignedCoupling_empty
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.signedEdgeFactorPair_empty
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.signedEdgeFactorPair_empty
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.prod_open_closed_factor
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.prod_open_closed_factor
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.signedEdgeProduct_empty
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.signedEdgeProduct_empty
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.coe_evenSpinOpenWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.coe_evenSpinOpenWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.coe_finEventWeight_fixedEvenSpin_eq_dualIsingWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.coe_finEventWeight_fixedEvenSpin_eq_dualIsingWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.positiveEdges_subset_openPlusEdges_of_reveal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.positiveEdges_subset_openPlusEdges_of_reveal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.negativeEdges_subset_openMinusEdges_of_reveal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.negativeEdges_subset_openMinusEdges_of_reveal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.notMem_of_mem_closedEdges_of_reveal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.notMem_of_mem_closedEdges_of_reveal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusSignedCoupling_of_notMem
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusSignedCoupling_of_notMem
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.signedEdgeFactorPair_reveal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.signedEdgeFactorPair_reveal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.revealSourceScalar
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.revealSourceScalar
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.prod_revealSourceEdgeFactor
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.prod_revealSourceEdgeFactor
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.revealSourceScalar_mul_signedEdgeProduct
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.revealSourceScalar_mul_signedEdgeProduct
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.finEventWeight_revealWeight_fixedEvenSpinEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.finEventWeight_revealWeight_fixedEvenSpinEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.coe_finEventWeight_reveal_fixedEvenSpin_eq_dualIsingWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.coe_finEventWeight_reveal_fixedEvenSpin_eq_dualIsingWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.sum_dualIsingWeight_torus
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.sum_dualIsingWeight_torus
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusSignedDualWeight_fkg
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusSignedDualWeight_fkg
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusPlusCoupling_monotone
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusPlusCoupling_monotone
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusMinusCoupling_antitone
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusMinusCoupling_antitone
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusPlus_dualIsingExpectation_le
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusPlus_dualIsingExpectation_le
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusMinus_dualIsingExpectation_le_reversed
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.torusMinus_dualIsingExpectation_le_reversed
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.coe_finEventWeight_reveal_fixedEvenSpin_div
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws.coe_finEventWeight_reveal_fixedEvenSpin_div

open Lean Elab Command

elab "audit_signed_edge_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    logInfo m!"module declaration {declaration} axioms {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

audit_signed_edge_module SquareIce.TorusLimit.DKKLMSignedEdgeLaws
