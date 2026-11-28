import SquareIce.Analysis.ReversibleHeightResolvent
import SquareIce.Analysis.RowBandSmallMassSpectrum
import SquareIce.Analysis.ReversibleSimpleWalk

/-!
# Nonzero row-model client for the reversible resolvent interface

The source is the repository's literal horizontal drift `rowModel.phi 0`.
The periodic row orbit is used only as a concrete model check.  Nothing here
identifies it with the intended nonperiodic full-plane square-ice law or proves
a logarithmic height/response law.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleHeightResolvent.Client

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleHeightResolvent
open SquareIce.Analysis.ReversibleHeightResolvent.SimpleWalk
open SquareIce.Analysis.RowBandPhysicalResponse
open SquareIce.Analysis.RowBandSmallMassSpectrum

noncomputable section

/-- The source is nontrivial at the usual row-model root `lambda = 1`. -/
lemma rowModel_reversibleEnergy_ne_zero :
    rowModel.dissipativeSkewPair.hMinusEnergy (by norm_num : (0 : ℝ) < 1)
      (rowModel.phi 0) ≠ 0 := by
  rw [rowModel_hMinusEnergy_phi_zero (by norm_num : (0 : ℝ) < 1)]
  have hphi : rowModel.phi 0 ≠ 0 := rowModel_phi_zero_ne_zero
  have hnorm : 0 < ‖rowModel.phi 0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hphi)
  exact ne_of_gt (div_pos hnorm (by norm_num))

/-- Exact Neumann-covariance formula for the literal horizontal row drift. -/
lemma rowModel_hMinusEnergy_phi_zero_geometric_covariance
    {lambda : ℝ} (hlambda : 0 < lambda) :
    rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) =
      (lambda + 2)⁻¹ * ∑' n : ℕ, geometricRatio lambda ^ n *
        re ⟪rowModel.phi 0,
          (latticeAverage rowModel ^ n) (rowModel.phi 0)⟫_ℂ := by
  exact stationaryModel_hMinusEnergy_eq_geometric_covariance rowModel hlambda
    (rowModel.phi 0)

/-- Nonzero-source check of the augmented-mass conversion `m = 2 lambda`,
`F = -2 Phi`.  The right side is symmetric-reversible, not the full row-model
nonreversible response. -/
lemma rowModel_augmentedMass_two_neg_phi_zero
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (rowModel.dissipativeSkewPair.scaleSymmetric 2
        (by norm_num : (0 : ℝ) ≤ 2)).hMinusEnergy
        (show 0 < 2 * lambda by positivity) (-(2 : ℂ) • rowModel.phi 0) =
      2 * (‖rowModel.phi 0‖ ^ 2 / (lambda + 1)) := by
  rw [augmentedMass_two_neg_source_hMinusEnergy _ hlambda]
  rw [rowModel_hMinusEnergy_phi_zero hlambda]

/-- The concrete walk ratio at the client's unit-mass root. -/
lemma geometricRatio_one_client : geometricRatio 1 = (2 / 3 : ℝ) := by
  norm_num [geometricRatio]

/-- The explicit finite path space has `4² = 16` two-step paths. -/
lemma two_step_path_card_client : Fintype.card (Fin 2 → Axis × Bool) = 16 := by
  rw [card_walkPaths]
  norm_num

end

end SquareIce.Analysis.ReversibleHeightResolvent.Client
