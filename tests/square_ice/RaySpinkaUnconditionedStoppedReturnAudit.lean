import SquareIce.Probability.RaySpinkaUnconditionedStoppedReturn

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-- Frozen inventory of every declaration attributed to the new module,
including compiler-generated and canonical-private declarations. -/
private def m2ExpectedInventory : Array String := #[
    "SquareIce.RaySpinka.GenuineExplorationHistory.survivingUniformLaw.congr_simp",
    "SquareIce.RaySpinka.GenuineExplorationLawM2.interiorUniformLaw.congr_simp",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.CompleteBoundedGoodCor43History",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.CompleteGoodCor43History",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.HasExactZeroFirstInsideOnInterior",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.IsStoppedTrace",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.IsStoppedTrace.eq_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.StoppedBoundedGoodCor43History",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.boundedGood_stageHistory_of_completeBoundedGood",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.boundedGood_stageHistory_of_completeBoundedGood._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length._proof_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length._proof_1_3",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length._proof_1_4",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length._proof_1_5",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length._proof_1_6",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length._proof_1_7",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.exists_firstInsideZeroModSix_eq_zero_of_return_of_length._proof_1_8",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideIndex?_eq_of_take",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideIndex?_eq_of_take._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideIndex?_eq_of_take._proof_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideIndex?_take",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideIndex?_take._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideIndex?_take._proof_1_3",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideIndex?_take._proof_1_4",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideIndex?_take._simp_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideZeroModSixIndex?_of_take",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.firstInsideZeroModSixIndex?_of_take._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.genuineEssentialTrace_eq_of_isStoppedTrace_of_le",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.genuineEssentialTrace_take_of_le",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.genuineOutermostEssentialGeometry?_none_of_isStoppedTrace",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.goodCor43History_domains_take",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.goodCor43History_domains_take._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.goodCor43History_domains_take._proof_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.goodCor43History_domains_take._proof_1_3",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.goodCor43History_domains_take._proof_1_4",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.good_stageHistory_of_completeGood",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.good_stageHistory_of_completeGood._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.hasExactZeroFirstInsideOnInterior_of_returnSuccessEvent",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.hasExactZeroFirstInsideOnInterior_of_returnSuccessEvent._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.hasExactZeroFirstInsideOnInterior_of_returnSuccessEvent._proof_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.instDecidable_squareIce",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.interiorUniformLaw_probability_survivingFibrePreimage",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.interiorUniformLaw_probability_survivingFibrePreimage._aux_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.interiorUniformLaw_probability_survivingFibrePreimage._aux_1_1._boxed",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.interiorUniformLaw_probability_survivingFibrePreimage._aux_1_1._redArg",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.interiorUniformLaw_probability_survivingFibrePreimage._aux_1_1._redArg._boxed",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.interiorUniformLaw_probability_survivingFibrePreimage._proof_1_3",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.mem_returnHistoryEvent_of_good",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.mem_returnHistoryEvent_of_good._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.mem_returnHistoryEvent_of_good._proof_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.mem_returnHistoryEvent_of_good._proof_1_3",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower._proof_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_comp_of_map",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_eq_sum_of_bounded_partition",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_eq_sum_of_bounded_partition._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_eq_sum_of_bounded_partition._proof_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_initialHeight01_completeBoundedGood_exactZeroFirstInside_uniform_lower",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_returnHistory_mul_le_returnSuccess",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_returnHistory_mul_le_returnSuccess._proof_1_5",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_returnHistory_mul_le_returnSuccess._proof_1_6",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_returnHistory_mul_le_returnSuccess._proof_1_7",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_returnHistory_mul_le_returnSuccess._proof_1_8",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_sourceDomain_unconditioned_stopped_returnDepth_exactZeroFirstInside_uniform_lower",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_sourceDomain_unconditioned_stopped_returnDepth_exactZeroFirstInside_uniform_lower._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_stoppedBoundedGood_exactZeroFirstInsideOnInterior_pos",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_stoppedBoundedGood_exactZeroFirstInsideOnInterior_uniform_lower",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.returnHistoryEvent",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.returnHistoryEvent.eq_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.returnHistoryFibre",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.returnHistoryFibre.eq_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.returnSignFibre",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.returnSignFibre.eq_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.returnSuccessEvent",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.returnSuccessEvent.eq_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.survivingFibrePreimage",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.survivingUniformLaw_probability_returnSignFibre",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_expect_subtype",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_expect_subtype._simp_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_expect_subtype._simp_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_expect_subtype._simp_1_3",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_expect_subtype._simp_1_4",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_expect_subtype._simp_1_5",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_expect_subtype._simp_1_6",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_expect_subtype._simp_1_7",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.uniform_probability_subtype",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.zeroHeightWalkLength_mono",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.zeroHeightWalkLength_mono._proof_1_1",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.zeroHeightWalkLength_mono._proof_1_2",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.zeroHeightWalkLength_mono._proof_1_3",
    "SquareIce.RaySpinka.UnconditionedStoppedReturn.zeroHeightWalkLength_mono._proof_1_4",
    "_private.SquareIce.Probability.RaySpinkaUnconditionedStoppedReturn.0.SquareIce.RaySpinka.UnconditionedStoppedReturn.mem_take_of_getElem?_of_lt",
    "_private.SquareIce.Probability.RaySpinkaUnconditionedStoppedReturn.0.SquareIce.RaySpinka.UnconditionedStoppedReturn.probability_eq_expect_ite"
]

elab "audit_m2_unconditioned_return" : command => do
  let env ← getEnv
  let mod := `SquareIce.Probability.RaySpinkaUnconditionedStoppedReturn
  let some index := env.getModuleIdx? mod
    | throwError "Module is not imported: {mod}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  let actualNames := declarations.map fun name => name.toString
  unless actualNames == m2ExpectedInventory do
    throwError "Unexpected declaration inventory: {actualNames}"
  let privatePrefix := "_private.SquareIce.Probability.RaySpinkaUnconditionedStoppedReturn."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Noncanonical or uncategorized private declaration"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  logInfo m! "M2_MODULE total={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size}"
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
      logInfo m! "M2_CODEGEN_EXTRA @{declaration} (no kernel declaration)"
  logInfo m! "M2_MODULE_DONE total={declarations.size}"

audit_m2_unconditioned_return
