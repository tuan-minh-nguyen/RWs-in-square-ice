import SquareIce.Analysis.DualSkewDirectObstruction

/-!
# Evaluated nonzero direct-skew client

At physical mass one on the unchanged `rowModel`, the reversible energy is
`1/2`, the dual-skew energy is `1/8`, the direct three-halves estimate holds
with constant one, and the sufficient left-increment premise with that same
constant is false.  The example is nonzero but periodic; it is not presented as
small-mass evidence for the intended nonperiodic full-plane model.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DualSkewDirectObstruction.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.RowBandGeometricTimeClient
open SquareIce.Analysis.RowBandPhysicalResponse
open SquareIce.Analysis.DualSkewDirectObstruction

/-- Exact nonzero values and the direct/secant distinction at mass one. -/
theorem rowModel_mass_one_exact_threeHalves_data :
    let hlambda : (0 : ℝ) < 1 := by norm_num
    (rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) = 1 / 2) ∧
    (rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) = 1 / 8) ∧
    (rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) ≤
      1 * rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) *
        Real.sqrt (rowModel.dissipativeSkewPair.hMinusEnergy hlambda
          (rowModel.phi 0))) ∧
    ¬ (4 * (rowModel.dissipativeSkewPair.dualEnergyAtMass
          (rowModel.phi 0) (1 / 2) -
        rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1) ≤
      (1 - 1 / 2) *
        (1 * rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1 *
          Real.sqrt (rowModel.dissipativeSkewPair.dualEnergyAtMass
            (rowModel.phi 0) 1))) := by
  dsimp only
  have hmain := rowModel_threeHalves_K_one_and_leftIncrement_failure
  refine ⟨?_, rowModel_dualSkewEnergy_one, hmain.1, hmain.2⟩
  rw [rowModel_hMinusEnergy_phi_zero_exact (by norm_num : (0 : ℝ) < 1)]
  norm_num

end SquareIce.Analysis.DualSkewDirectObstruction.Client
