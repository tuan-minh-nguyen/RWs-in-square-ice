import SquareIce.Probability.DCKMOHighHeightCombinatoricsClient
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"{declaration} does not depend on any axioms"
    else
      logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

#check @SquareIce.DCKMOHighHeightCombinatorics.pairedLength
#check @SquareIce.DCKMOHighHeightCombinatorics.exists_pairedLength_mul_le
#check @SquareIce.DCKMOHighHeightCombinatorics.exists_pairedLength_le_div
#check @SquareIce.DCKMOHighHeightCombinatorics.sum_card_le_of_pairwise_disjoint
#check @SquareIce.DCKMOHighHeightCombinatorics.sum_length_le_of_pairwise_disjoint
#check @SquareIce.DCKMOHighHeightCombinatorics.exists_pairedLength_le_div_of_disjoint
#check @SquareIce.DCKMOHighHeightCombinatorics.LongArc
#check @SquareIce.DCKMOHighHeightCombinatorics.TightTriple
#check @SquareIce.DCKMOHighHeightCombinatorics.twelve_mul_card_longArc_lt
#check @SquareIce.DCKMOHighHeightCombinatorics.lt_two_mul_card_tightTriple
#check @SquareIce.DCKMOHighHeightCombinatorics.Client.client_short_pair_forced
#check @SquareIce.DCKMOHighHeightCombinatorics.Client.client_disjoint_short_pair
#check @SquareIce.DCKMOHighHeightCombinatorics.Client.clientArcs_zero_long
#check @SquareIce.DCKMOHighHeightCombinatorics.Client.clientArcs_zero_not_tight
#check @SquareIce.DCKMOHighHeightCombinatorics.Client.client_majority_with_long_arc

audit_module_axioms SquareIce.Probability.DCKMOHighHeightCombinatorics
audit_module_axioms SquareIce.Probability.DCKMOHighHeightCombinatoricsClient
