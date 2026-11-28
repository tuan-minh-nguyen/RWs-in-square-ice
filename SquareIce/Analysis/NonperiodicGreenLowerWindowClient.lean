import SquareIce.Analysis.NonperiodicGreenLowerWindow
import SquareIce.Analysis.NonperiodicWalkEnergyClient

/-!
# Evaluated clients for the nonperiodic lower Green window

The constant base observable tests the reversible lower window on unit data.
The nonconstant checkerboard tests why negative off-diagonal covariances may
not be discarded: its energy stays bounded while the diagonal Green window
has a logarithmic lower bound.  This is not a `D.phi` counterexample.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology Real
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter Set
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy.Client

open SquareIce SquareIce.InfiniteVolume
open SquareIce.MassiveHeat
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

/-- The constant base observable has exact unit norm. -/
@[simp] theorem norm_stationaryModel_one (D : StationaryModel) : ‖D.one‖ = 1 := by
  change ‖Lp.const 2 D.π (1 : ℂ)‖ = 1
  rw [Lp.norm_const 2 D.π (1 : ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  simp [MeasureTheory.measureReal_def]

/-- Every base covariance of the constant unit observable is exactly one. -/
theorem covariance_stationaryModel_one (D : StationaryModel) (z : Lattice) :
    re ⟪D.one, D.translateL z D.one⟫_ℂ = 1 := by
  rw [D.translateL_one, inner_self_eq_norm_sq, norm_stationaryModel_one]
  norm_num

/-- Evaluated reversible lower window for the constant unit observable. -/
theorem hMinusEnergy_one_lower (D : StationaryModel) {lambda : ℝ}
    (hlambda : 0 < lambda) (h2lambda : 2 * lambda ≤ 1) :
    2 * (Real.exp (-3) / Real.pi ^ 2) * Real.log (2 * lambda)⁻¹ ≤
      D.dissipativeSkewPair.hMinusEnergy hlambda D.one := by
  simpa using hMinusEnergy_lower_of_nonnegative_baseCovariance D hlambda h2lambda
    D.one (fun z => by rw [covariance_stationaryModel_one]; norm_num)

/-- Literal scale `lambda = 1/8`: the unit reversible client has a strictly
positive explicit lower bound at physical augmented mass `1/4`. -/
theorem hMinusEnergy_one_eighth (D : StationaryModel) :
    0 < 2 * (Real.exp (-3) / Real.pi ^ 2) * Real.log 4 ∧
      2 * (Real.exp (-3) / Real.pi ^ 2) * Real.log 4 ≤
        D.dissipativeSkewPair.hMinusEnergy (by norm_num : (0 : ℝ) < 1 / 8) D.one := by
  have hlower := hMinusEnergy_one_lower D (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : 2 * (1 / 8 : ℝ) ≤ 1)
  norm_num at hlower ⊢
  constructor
  · positivity
  · exact hlower

/-- The nearest-neighbor checkerboard covariance is exactly minus one. -/
theorem checkerboard_covariance_step_zero (D : StationaryModel) :
    re ⟪checkerboard D,
      PhaseAugmented.translateLp D 2 (step 0) (checkerboard D)⟫_ℂ = -1 := by
  change re ⟪checkerboard D, phaseTranslate D (step 0) (checkerboard D)⟫_ℂ = -1
  rw [phaseTranslate_checkerboard, inner_smul_right]
  norm_num [PhaseAugmented.phaseSign, phaseIncrement, step, inner_self_eq_norm_sq,
    norm_checkerboard]

/-- The checkerboard has a genuine negative covariance and, nevertheless, a
uniform finite bound on its exact Green energy at every positive mass. -/
theorem checkerboard_negative_covariance_and_bounded_energy (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) :
    re ⟪checkerboard D,
        PhaseAugmented.translateLp D 2 (step 0) (checkerboard D)⟫_ℂ = -1 ∧
      walkDualEnergy D μ (checkerboard D) ≤ 1 / 8 := by
  constructor
  · exact checkerboard_covariance_step_zero D
  · rw [walkDualEnergy_checkerboard D hμ]
    have hden : (8 : ℝ) ≤ μ + 8 := by linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8) hden
    simpa using hinv

/-- Evaluated scale `μ = 1/8`.  The nonconstant unit checkerboard has exact
energy `8/65`; simultaneously the diagonal Green coefficient has a positive
log-window lower bound and a nearest-neighbor covariance is negative.  The
theorem refutes discarding that covariance in a diagonal-only lower proof. -/
theorem checkerboard_scale_eighth_obstruction (D : StationaryModel) :
    walkDualEnergy D (1 / 8) (checkerboard D) = 8 / 65 ∧
      0 < (Real.exp (-3) / Real.pi ^ 2) * Real.log 8 ∧
      (Real.exp (-3) / Real.pi ^ 2) * Real.log 8 ≤ massiveWalkKernel (1 / 8) 0 ∧
      re ⟪checkerboard D,
        PhaseAugmented.translateLp D 2 (step 0) (checkerboard D)⟫_ℂ = -1 := by
  have hmass : (0 : ℝ) < 1 / 8 := by norm_num
  have henergy := walkDualEnergy_checkerboard D hmass
  have hgreen := massiveWalkKernel_zero_ge_log hmass (by norm_num : (1 / 8 : ℝ) ≤ 1)
  norm_num at henergy hgreen ⊢
  exact ⟨henergy, by positivity, hgreen, checkerboard_covariance_step_zero D⟩


/-- At the explicit small mass `μ = exp(-80)`, the diagonal minorant is
strictly larger than `1/8`.  The constants are proved from `exp(1) < 3` and
`pi ≤ 4`, not asserted as floating-point evidence. -/
theorem one_eighth_lt_eighty_greenLowerConstant :
    (1 / 8 : ℝ) < 80 * (Real.exp (-3) / Real.pi ^ 2) := by
  have hexp3 : Real.exp 3 < 32 := by
    calc
      Real.exp 3 = Real.exp (3 * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
      _ < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ Real.exp_one_lt_three
        (Real.exp_pos 1).le (by norm_num)
      _ < 32 := by norm_num
  have hE : (1 / 32 : ℝ) ≤ Real.exp (-3) := by
    rw [Real.exp_neg]
    rw [← one_div (Real.exp 3)]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 32) (Real.exp_pos 3)).2
    simpa using hexp3.le
  have hpi : Real.pi ^ 2 ≤ 16 := by
    nlinarith [Real.pi_pos, Real.pi_le_four]
  have hc : (1 / 512 : ℝ) ≤ Real.exp (-3) / Real.pi ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    calc
      (1 / 512 : ℝ) * Real.pi ^ 2 ≤ (1 / 512 : ℝ) * 16 :=
        mul_le_mul_of_nonneg_left hpi (by norm_num)
      _ = 1 / 32 := by norm_num
      _ ≤ Real.exp (-3) := hE
  calc
    (1 / 8 : ℝ) < 5 / 32 := by norm_num
    _ = 80 * (1 / 512) := by norm_num
    _ ≤ 80 * (Real.exp (-3) / Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)

/-- **Strict computed obstruction at `μ = exp(-80)`.**  The complete diagonal
Green term of the nonconstant unit checkerboard strictly exceeds its total
resolvent energy.  Thus a diagonal lower-window argument cannot discard the
negative off-diagonal covariance terms. -/
theorem checkerboard_diagonal_term_exceeds_energy_at_exp_neg_eighty
    (D : StationaryModel) :
    walkDualEnergy D (Real.exp (-80)) (checkerboard D) <
      massiveWalkKernel (Real.exp (-80)) 0 * ‖checkerboard D‖ ^ 2 := by
  let μ : ℝ := Real.exp (-80)
  have hμ : 0 < μ := Real.exp_pos _
  have hμ1 : μ ≤ 1 := by
    dsimp [μ]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have hlog : Real.log μ⁻¹ = 80 := by
    have hinv : μ⁻¹ = Real.exp 80 := by
      dsimp [μ]
      rw [← Real.exp_neg]
      norm_num
    rw [hinv, Real.log_exp]
  have hgreen := massiveWalkKernel_zero_ge_log hμ hμ1
  rw [hlog] at hgreen
  have henergy := (checkerboard_negative_covariance_and_bounded_energy D hμ).2
  have hstrict : (1 / 8 : ℝ) < 80 * (Real.exp (-3) / Real.pi ^ 2) :=
    one_eighth_lt_eighty_greenLowerConstant
  rw [norm_checkerboard]
  norm_num
  have hstrict' : (1 / 8 : ℝ) < (Real.exp (-3) / Real.pi ^ 2) * 80 := by
    simpa only [mul_comm] using hstrict
  exact henergy.trans_lt (hstrict'.trans_le hgreen)


end

end SquareIce.Analysis.NonperiodicWalkEnergy.Client
