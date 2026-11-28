import SquareIce.Analysis.ReversibleGeometricTime
import SquareIce.Analysis.RowBandGeometricTimeClient

/-!
# Clients for the reversible geometric-time identity

The general theorem concerns the original full-plane `StationaryModel.phi`.
The row-band checks concern only the unchanged periodic `rowModel`; their
nonzero values are numerical validation, not evidence for the nonperiodic law.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.ReversibleGeometricTimeClient

open SquareIce SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
open SquareIce.Analysis.ReversibleGeometricTime
open SquareIce.Analysis.ReversibleHeightIdentity
open SquareIce.Analysis.ReversibleHeightResolvent
open SquareIce.Analysis.ReversibleSimpleWalk
open SquareIce.Analysis.RowBandPhysicalResponse
open SquareIce.Analysis.ReversibleSourceLargeMass
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.RowBandGeometricTimeClient

noncomputable section

/-- The Appendix-B identity written directly for the actual `reversibleEnergy`
function, rather than its positive-mass `hMinusEnergy` presentation. -/
theorem sum_reversibleEnergy_eq_geometricTimeWeight_sub_corrections
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑ i : Axis, reversibleEnergy D i lambda) =
      (∑' n, geometricTimeWeight lambda n * walkExpected (V D) n) -
        (1 / 4 : ℝ) *
          (D.dissipativeSkewPair.hMinusEnergy hlambda
              (b D 1 - D.translateL (-step 0) (b D 1)) +
           D.dissipativeSkewPair.hMinusEnergy hlambda
              (b D 0 - D.translateL (-step 1) (b D 0))) := by
  simp_rw [reversibleEnergy_eq_hMinusEnergy D _ hlambda]
  exact sum_phi_hMinusEnergy_eq_geometricTimeWeight_sub_corrections D hlambda

/-- Real-part form of the exact row-model covariance at displacement `2e₂`.
The horizontal index is literally zero and `step 1` is the vertical step. -/
theorem rowModel_horizontal_re_covariance_two_vertical :
    re (inner ℂ (rowModel.phi 0)
      (rowModel.translateL (2 • InfiniteVolume.step 1) (rowModel.phi 0))) = -1 := by
  exact rowModel_re_covariance_phi_zero_two_vertical

/-- Accepted exact periodic horizontal data, re-exported without changing the
row model or its proof. -/
theorem rowModel_horizontal_data_client {lambda : ℝ} (hlambda : 0 < lambda) :
    drift 0 (rowSampleEnv 0) = 1 ∧
      directSkewDrift 0 (rowSampleEnv 0) = -1 ∧
      rowModel.expectation (rowModel.phi 0) = 0 ∧
      inner ℂ (rowModel.phi 0)
        (rowModel.translateL (2 • InfiniteVolume.step 1) (rowModel.phi 0)) = -1 ∧
      rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) =
        (1 + lambda)⁻¹ ∧
      rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) =
        (1 + lambda)⁻¹ ^ 3 :=
  rowModel_appendixB_horizontal_data hlambda

/-- Accepted exact periodic secant threshold and squared dual norm at mass one. -/
theorem rowModel_secant_data_client :
    rowModel.dissipativeSkewPair.dualSkewEnergy
        (by norm_num : (0 : ℝ) < 1) (rowModel.phi 0) = 1 / 8 ∧
      ∀ K : ℝ,
        4 * (rowModel.dissipativeSkewPair.dualEnergyAtMass
            (rowModel.phi 0) (1 / 2) -
          rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1) ≤
        (1 - 1 / 2) *
          (K * rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1 *
            Real.sqrt (rowModel.dissipativeSkewPair.dualEnergyAtMass
              (rowModel.phi 0) 1)) ↔
        8 * Real.sqrt 2 / 3 ≤ K :=
  rowModel_appendixB_secant_data

end

end SquareIce.Analysis.ReversibleGeometricTimeClient
