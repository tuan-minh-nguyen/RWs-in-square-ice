import SquareIce.Analysis.RowBandExactObservables

/-!
# Nonzero Appendix-B row-band validation client

The two theorems collect the exact horizontal-current and finite-secant checks
on the unchanged canonical `rowModel`.  They validate constants and signs of
the reversible operator interfaces only.  They do not establish the Appendix-B
height/resolvent identity, any full-plane covariance formula, or a logarithmic
response law.
-/

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section

namespace SquareIce.Analysis.RowBandGeometricTimeClient

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.TorusLimit SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleSourceLargeMass
open SquareIce.Analysis.RowBandPhysicalResponse

/-- Horizontal drift index zero has base drift `+1` and base direct skew drift
`-1`; its mean and lag-two vertical covariance are `0` and `-1`.  At every
strictly positive mass the two exact reversible energies are as stated. -/
theorem rowModel_appendixB_horizontal_data {lambda : ℝ} (hlambda : 0 < lambda) :
    drift 0 (rowSampleEnv 0) = 1 ∧
      directSkewDrift 0 (rowSampleEnv 0) = -1 ∧
      rowModel.expectation (rowModel.phi 0) = 0 ∧
      inner ℂ (rowModel.phi 0)
        (rowModel.translateL (2 • InfiniteVolume.step 1) (rowModel.phi 0)) = -1 ∧
      rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) =
        (1 + lambda)⁻¹ ∧
      rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) =
        (1 + lambda)⁻¹ ^ 3 :=
  ⟨rowModel_horizontal_base_drift, directSkewDrift_rowBandEnvironment,
    rowModel_expectation_phi_zero, rowModel_covariance_phi_zero_two_vertical,
    rowModel_hMinusEnergy_phi_zero_exact hlambda,
    rowModel_dualSkewEnergy_phi_zero_exact hlambda⟩

/-- At `lambda = 1` and comparison mass `mu = 1/2`, the squared skew-source
dual norm is `1/8`, and the exact finite left-increment premise is equivalent
to the sharp threshold `8 * sqrt 2 / 3 ≤ K`. -/
theorem rowModel_appendixB_secant_data :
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
  ⟨rowModel_dualSkewEnergy_one, rowModel_leftIncrement_iff_secantConstant⟩

end SquareIce.Analysis.RowBandGeometricTimeClient
