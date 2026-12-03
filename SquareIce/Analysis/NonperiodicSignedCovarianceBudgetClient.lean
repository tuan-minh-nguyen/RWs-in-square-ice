/-
Copyright 2026 Square Ice formalisation contributors
Licensed under the Apache License, Version 2.0.
-/
import SquareIce.Analysis.NonperiodicSignedCovarianceBudget
import SquareIce.Analysis.RowBandGeometricTimeClient
import SquareIce.Analysis.NonperiodicGreenLowerWindowClient

/-!
# Native clients for signed nonperiodic covariance budgets

The constant unit observable checks recovery of the zero negative budget. The
literal physical current of the period-four row-band square-ice law then checks
why the budget cannot be omitted: its diagonal Green term can strictly exceed
its total resolvent energy. This is a sharpness client for the comparison, not
an estimate for the intended nonperiodic Gibbs law or a response theorem.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology Real
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter Set
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy.SignedCovarianceBudget.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.FullPlaneWalk
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleHeightIdentity
open SquareIce.Analysis.RowBandPhysicalResponse
open SquareIce.Analysis.RowBandGeometricTimeClient
open SquareIce.MassiveHeat InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect

noncomputable section

/-- The old nonnegative-covariance situation gives exactly zero negative Green
mass on the native constant unit observable. -/
theorem negativeCovarianceMass_one_eq_zero (D : StationaryModel) (μ : ℝ) :
    negativeCovarianceMass D μ D.one = 0 := by
  apply negativeCovarianceMass_eq_zero_of_covariance_nonneg D μ D.one
  intro z
  rw [SquareIce.Analysis.NonperiodicWalkEnergy.Client.covariance_stationaryModel_one]
  norm_num

/-- At augmented mass `exp (-1024)`, the diagonal Green term of the literal
physical current strictly exceeds the full energy of its even lift. -/
theorem rowModel_physical_diagonal_term_exceeds_energy_at_exp_neg_1024 :
    walkDualEnergy rowModel (Real.exp (-1024)) (evenLift rowModel 2 (rowModel.phi 0)) <
      massiveWalkKernel (Real.exp (-1024)) 0 *
        ‖evenLift rowModel 2 (rowModel.phi 0)‖ ^ 2 := by
  let μ : ℝ := Real.exp (-1024)
  let lambda : ℝ := μ / 2
  have hμ : 0 < μ := Real.exp_pos _
  have hμ1 : μ ≤ 1 := by
    dsimp [μ]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have hlambda : 0 < lambda := by dsimp [lambda]; positivity
  have hmul : 2 * lambda = μ := by dsimp [lambda]; ring
  have hlog : Real.log μ⁻¹ = 1024 := by
    have hinv : μ⁻¹ = Real.exp 1024 := by
      dsimp [μ]
      rw [← Real.exp_neg]
      norm_num
    rw [hinv, Real.log_exp]
  have hgreen := massiveWalkKernel_zero_ge_log hμ hμ1
  rw [hlog] at hgreen
  have hstrict :=
    SquareIce.Analysis.NonperiodicWalkEnergy.Client.one_eighth_lt_eighty_greenLowerConstant
  have hmulstrict := mul_lt_mul_of_pos_left hstrict (show (0 : ℝ) < 1024 by norm_num)
  have hlarge : (1 : ℝ) < 1024 * (Real.exp (-3) / Real.pi ^ 2) := by
    nlinarith
  have hnorm : ‖evenLift rowModel 2 (rowModel.phi 0)‖ = 1 := by
    rw [norm_evenLift, rowModel_phi_zero_norm]
  have hH := hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift rowModel hlambda
    (rowModel.phi 0)
  have hexact := rowModel_hMinusEnergy_phi_zero_exact hlambda
  rw [hexact, hmul] at hH
  have hinvle : (1 + lambda)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith [hlambda]
  have henergy : walkDualEnergy rowModel μ (evenLift rowModel 2 (rowModel.phi 0)) ≤
      1 / 2 := by
    nlinarith
  rw [hnorm]
  norm_num only [one_pow, mul_one]
  change walkDualEnergy rowModel μ (evenLift rowModel 2 (rowModel.phi 0)) <
    massiveWalkKernel μ 0
  nlinarith

/-- Consequently the exact negative Green mass of the physical current is
strictly positive at the same scale. The general comparison remains valid;
only its budget-free diagonal special case fails. -/
theorem rowModel_negativeCovarianceMass_pos_at_exp_neg_1024 :
    0 < negativeCovarianceMass rowModel (Real.exp (-1024)) (rowModel.phi 0) := by
  let μ : ℝ := Real.exp (-1024)
  have hμ : 0 < μ := Real.exp_pos _
  have hdiag := diagonal_le_walkDualEnergy_add_negativeCovarianceMass
    rowModel hμ (rowModel.phi 0)
  have hstrict := rowModel_physical_diagonal_term_exceeds_energy_at_exp_neg_1024
  change 0 < negativeCovarianceMass rowModel μ (rowModel.phi 0)
  change walkDualEnergy rowModel μ (evenLift rowModel 2 (rowModel.phi 0)) <
    massiveWalkKernel μ 0 * ‖evenLift rowModel 2 (rowModel.phi 0)‖ ^ 2 at hstrict
  change massiveWalkKernel μ 0 * ‖rowModel.phi 0‖ ^ 2 ≤
    walkDualEnergy rowModel μ (evenLift rowModel 2 (rowModel.phi 0)) +
      negativeCovarianceMass rowModel μ (rowModel.phi 0) at hdiag
  rw [norm_evenLift, rowModel_phi_zero_norm] at hstrict
  rw [rowModel_phi_zero_norm] at hdiag
  norm_num at hstrict hdiag ⊢
  linarith

/-- The strict cancellation client accompanies the exact negative covariance
at vertical lag two on the same row-band measure. -/
theorem rowModel_physical_signed_covariance_and_budget_client :
    re ⟪rowModel.phi 0,
      rowModel.translateL (2 • InfiniteVolume.step 1) (rowModel.phi 0)⟫_ℂ = -1 ∧
    0 < negativeCovarianceMass rowModel (Real.exp (-1024)) (rowModel.phi 0) := by
  exact ⟨rowModel_re_covariance_phi_zero_two_vertical,
    rowModel_negativeCovarianceMass_pos_at_exp_neg_1024⟩

end

end SquareIce.Analysis.NonperiodicWalkEnergy.SignedCovarianceBudget.Client
