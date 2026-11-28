import SquareIce.Analysis.ReversibleHeightCoefficientAudit

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.AppendixBAudit

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.DissipativeSkewPair

noncomputable section

/-- Numerical specialization of the actual diagonal-model energy calculation. -/
theorem diagonal_energy_sum_at_one :
    diagonalModel.dissipativeSkewPair.hMinusEnergy (by norm_num : (0 : ℝ) < 1)
        (diagonalModel.phi 0) +
      diagonalModel.dissipativeSkewPair.hMinusEnergy (by norm_num : (0 : ℝ) < 1)
        (diagonalModel.phi 1) = 2 := by
  have h := diagonal_two_reversibleEnergies (lambda := 1) (by norm_num)
  norm_num at h
  exact h

/-- Both Appendix B corrections vanish in this coefficient diagnostic. -/
theorem diagonal_correction_at_one :
    (1 / 4 : ℝ) * (diagonalModel.dissipativeSkewPair.hMinusEnergy
        (by norm_num : (0 : ℝ) < 1)
        (heightBack diagonalModel 1 - diagonalModel.translateL (-step 0)
          (heightBack diagonalModel 1)) +
      diagonalModel.dissipativeSkewPair.hMinusEnergy
        (by norm_num : (0 : ℝ) < 1)
        (heightBack diagonalModel 0 - diagonalModel.translateL (-step 1)
          (heightBack diagonalModel 0))) = 0 := by
  exact diagonal_two_corrections_zero (by norm_num)

end
end SquareIce.Analysis.AppendixBAudit
