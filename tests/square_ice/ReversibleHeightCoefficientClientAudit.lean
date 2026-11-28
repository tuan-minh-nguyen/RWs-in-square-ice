/- Private full-root full-@ signature audit. -/
import SquareIce
import SquareIce.Analysis.ReversibleHeightCoefficientAuditClient

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

-- Source: 28 declarations.
#check @SquareIce.Analysis.AppendixBAudit.diagonalEnvironment
#check @SquareIce.Analysis.AppendixBAudit.normalizedHeight_diagonalEnvironment
#check @SquareIce.Analysis.AppendixBAudit.translate_diagonalEnvironment
#check @SquareIce.Analysis.AppendixBAudit.diagonalModel
#check @SquareIce.Analysis.AppendixBAudit.diagonalModel_pi
#check @SquareIce.Analysis.AppendixBAudit.normalizedHeight_at_diagonal
#check @SquareIce.Analysis.AppendixBAudit.diagonal_secondMoment
#check @SquareIce.Analysis.AppendixBAudit.diagonal_phi_zero
#check @SquareIce.Analysis.AppendixBAudit.diagonal_phi_one
#check @SquareIce.Analysis.AppendixBAudit.diagonal_reversibleEnergy_zero
#check @SquareIce.Analysis.AppendixBAudit.diagonal_reversibleEnergy_one
#check @SquareIce.Analysis.AppendixBAudit.heightBackIncrement
#check @SquareIce.Analysis.AppendixBAudit.measurable_heightBackIncrement
#check @SquareIce.Analysis.AppendixBAudit.heightBackIncrement_zero
#check @SquareIce.Analysis.AppendixBAudit.heightBackIncrement_one
#check @SquareIce.Analysis.AppendixBAudit.norm_heightBackIncrement
#check @SquareIce.Analysis.AppendixBAudit.heightBack
#check @SquareIce.Analysis.AppendixBAudit.coeFn_heightBack
#check @SquareIce.Analysis.AppendixBAudit.heightBackIncrement_at_diagonal
#check @SquareIce.Analysis.AppendixBAudit.diagonal_heightBack
#check @SquareIce.Analysis.AppendixBAudit.diagonal_correction_zero
#check @SquareIce.Analysis.AppendixBAudit.diagonal_two_corrections_zero
#check @SquareIce.Analysis.AppendixBAudit.diagonal_heightSecondMoment_zero
#check @SquareIce.Analysis.AppendixBAudit.diagonal_heightSecondMoment_laplacian
#check @SquareIce.Analysis.AppendixBAudit.diagonal_geometricHeightMoment
#check @SquareIce.Analysis.AppendixBAudit.diagonal_two_reversibleEnergies
#check @SquareIce.Analysis.AppendixBAudit.diagonal_energy_geometric_agreement
#check @SquareIce.Analysis.AppendixBAudit.diagonal_appendixB_coefficient_check
-- Client: 2 declarations.
#check @SquareIce.Analysis.AppendixBAudit.diagonal_energy_sum_at_one
#check @SquareIce.Analysis.AppendixBAudit.diagonal_correction_at_one

#print axioms SquareIce.Analysis.AppendixBAudit.diagonalEnvironment
#print axioms SquareIce.Analysis.AppendixBAudit.normalizedHeight_diagonalEnvironment
#print axioms SquareIce.Analysis.AppendixBAudit.translate_diagonalEnvironment
#print axioms SquareIce.Analysis.AppendixBAudit.diagonalModel
#print axioms SquareIce.Analysis.AppendixBAudit.diagonalModel_pi
#print axioms SquareIce.Analysis.AppendixBAudit.normalizedHeight_at_diagonal
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_secondMoment
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_phi_zero
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_phi_one
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_reversibleEnergy_zero
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_reversibleEnergy_one
#print axioms SquareIce.Analysis.AppendixBAudit.heightBackIncrement
#print axioms SquareIce.Analysis.AppendixBAudit.measurable_heightBackIncrement
#print axioms SquareIce.Analysis.AppendixBAudit.heightBackIncrement_zero
#print axioms SquareIce.Analysis.AppendixBAudit.heightBackIncrement_one
#print axioms SquareIce.Analysis.AppendixBAudit.norm_heightBackIncrement
#print axioms SquareIce.Analysis.AppendixBAudit.heightBack
#print axioms SquareIce.Analysis.AppendixBAudit.coeFn_heightBack
#print axioms SquareIce.Analysis.AppendixBAudit.heightBackIncrement_at_diagonal
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_heightBack
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_correction_zero
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_two_corrections_zero
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_heightSecondMoment_zero
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_heightSecondMoment_laplacian
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_geometricHeightMoment
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_two_reversibleEnergies
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_energy_geometric_agreement
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_appendixB_coefficient_check
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_energy_sum_at_one
#print axioms SquareIce.Analysis.AppendixBAudit.diagonal_correction_at_one
