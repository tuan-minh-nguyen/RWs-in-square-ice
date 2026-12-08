import SquareIce.Probability.FullCellResidualCombinatoricsClient

set_option warningAsError true
set_option autoImplicit false

open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Combinatorics
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Combinatorics.Client

-- Every additional exact finite-geometry declaration, in source order.
#print axioms fullCellResidualEquiv
#print axioms fullCellResidual_card_geometry
#print axioms fixedCellResidual_card_geometry
#print axioms mem_goodFullCellResidualFinset_iff
#print axioms goodFullCellResidualFinset_card
#print axioms excludedFullCellResidualFinset
#print axioms mem_excludedFullCellResidualFinset_iff
#print axioms excludedFullCellResidualFinset_card
#print axioms fixedCellResidualDensity_eq_good_card_div
#print axioms one_sub_fixedCellResidualDensity_eq_excluded_card_div
#print axioms excludedCellPhaseContribution_univ_eq_excluded_card_div
#print axioms fullCellAxisPhase_val
#print axioms fullCellPhaseCandidate_injective

-- Every concrete actual-law structural client declaration, in source order.
#print axioms good_card_4_1
#print axioms excluded_card_4_1
#print axioms excludedCellPhaseContribution_univ_4_2_1
#print axioms density_4_1
#print axioms one_sub_density_4_1
