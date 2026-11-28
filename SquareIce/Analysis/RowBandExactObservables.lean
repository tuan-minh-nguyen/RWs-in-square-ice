import SquareIce.Analysis.RowBandSmallMassSpectrum
import SquareIce.Analysis.ReversibleResolventConvexity

/-!
# Exact physical observables on the existing period-four row-band law

This module evaluates, rather than redefines, the horizontal drift of the
canonical `rowModel`.  The measure used in every integral is the actual
`rowOrbitMeasure`, the pushforward of the uniform law on the sixteen phases.
The complex inner-product convention is retained literally.  These periodic
finite-orbit computations supply a nonzero client for the reversible response
interfaces; they are not a covariance, transport, or geometric-time theorem
for the intended nonperiodic full-plane law.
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
open SquareIce.Analysis.RowBandSmallMassSpectrum

lemma integral_rowOrbitMeasure_eq_average (f : Environment → ℂ)
    (hf : Measurable f) :
    ∫ ω, f ω ∂rowOrbitMeasure =
      (∑ z : Vertex 4, f (rowSampleEnv z)) / 16 := by
  rw [rowOrbitMeasure, integral_map measurable_rowSampleEnv.aemeasurable
    hf.aestronglyMeasurable]
  rw [rowOrbitUniform, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _hz
  simp only [Fintype.card_prod, ZMod.card]
  norm_num [Complex.real_smul]
  ring

lemma rowUniform_mean : (∑ r : ZMod 4, rowValue r) = 0 := by decide
lemma rowUniform_second : (∑ r : ZMod 4, rowValue r ^ 2) = 4 := by decide
lemma rowUniform_lag_two :
    (∑ r : ZMod 4, rowValue r * rowValue (r + 2)) = -4 := by decide
lemma rowUniform_skew_second :
    (∑ r : ZMod 4, (rowValue (r - 1) - rowValue (r + 1)) ^ 2) = 16 := by decide

lemma rowValue_inner_self (r : ZMod 4) :
    inner ℂ (rowValue r : ℂ) (rowValue r : ℂ) = 1 := by
  have hr : rowValue r = 1 ∨ rowValue r = -1 := by fin_cases r <;> decide
  rcases hr with h | h <;> rw [h] <;> norm_num [RCLike.inner_apply]

lemma directSkewDrift_rowValue_inner_self (r : ZMod 4) :
    inner ℂ (((rowValue (r - 1) - rowValue (r + 1) : ℤ) : ℂ) / 2)
      (((rowValue (r - 1) - rowValue (r + 1) : ℤ) : ℂ) / 2) = 1 := by
  have hr : (rowValue (r - 1) - rowValue (r + 1) : ℤ) = 2 ∨
      (rowValue (r - 1) - rowValue (r + 1) : ℤ) = -2 := by
    fin_cases r <;> decide
  rcases hr with h | h <;> rw [h] <;> norm_num [RCLike.inner_apply]

lemma drift_inner_self_rowSampleEnv (z : Vertex 4) :
    inner ℂ (drift 0 (rowSampleEnv z)) (drift 0 (rowSampleEnv z)) = 1 := by
  rw [drift_rowSampleEnv]
  exact rowValue_inner_self z.2

lemma directSkewDrift_inner_self_rowSampleEnv (z : Vertex 4) :
    inner ℂ (directSkewDrift 0 (rowSampleEnv z))
      (directSkewDrift 0 (rowSampleEnv z)) = 1 := by
  rw [directSkewDrift_rowSampleEnv]
  exact directSkewDrift_rowValue_inner_self z.2

lemma measurable_drift_inner_drift :
    Measurable (fun ω => inner ℂ (drift 0 ω) (drift 0 ω)) := by
  simp only [RCLike.inner_apply]
  exact (measurable_drift 0).mul (Complex.continuous_conj.measurable.comp (measurable_drift 0))

lemma measurable_directSkewDrift_inner_self :
    Measurable (fun ω => inner ℂ (directSkewDrift 0 ω)
      (directSkewDrift 0 ω)) := by
  simp only [RCLike.inner_apply]
  exact measurable_directSkewDrift.mul (Complex.continuous_conj.measurable.comp measurable_directSkewDrift)

lemma rowModel_inner_phi_zero_self :
    inner ℂ (rowModel.phi 0) (rowModel.phi 0) = 1 := by
  rw [L2.inner_def]
  calc
    (∫ ω, inner ℂ (rowModel.phi 0 ω) (rowModel.phi 0 ω) ∂rowOrbitMeasure) =
        ∫ ω, inner ℂ (drift 0 ω) (drift 0 ω) ∂rowOrbitMeasure := by
      apply integral_congr_ae
      filter_upwards [rowModel.coeFn_phi 0] with ω hω
      rw [hω]
    _ = (∑ z : Vertex 4, inner ℂ (drift 0 (rowSampleEnv z))
        (drift 0 (rowSampleEnv z))) / 16 :=
      integral_rowOrbitMeasure_eq_average _ measurable_drift_inner_drift
    _ = 1 := by
      have hsum : (∑ z : Vertex 4, inner ℂ (drift 0 (rowSampleEnv z))
          (drift 0 (rowSampleEnv z))) = 16 := by
        simp only [drift_inner_self_rowSampleEnv]
        simp
      rw [hsum]
      norm_num

lemma rowModel_inner_skewPart_phi_zero_self :
    inner ℂ (rowModel.skewPart (rowModel.phi 0))
      (rowModel.skewPart (rowModel.phi 0)) = 1 := by
  rw [L2.inner_def]
  calc
    (∫ ω, inner ℂ (rowModel.skewPart (rowModel.phi 0) ω)
        (rowModel.skewPart (rowModel.phi 0) ω) ∂rowOrbitMeasure) =
        ∫ ω, inner ℂ (directSkewDrift 0 ω) (directSkewDrift 0 ω)
          ∂rowOrbitMeasure := by
      apply integral_congr_ae
      filter_upwards [coeFn_skewPart_phi rowModel 0] with ω hω
      rw [hω]
    _ = (∑ z : Vertex 4, inner ℂ (directSkewDrift 0 (rowSampleEnv z))
        (directSkewDrift 0 (rowSampleEnv z))) / 16 :=
      integral_rowOrbitMeasure_eq_average _ measurable_directSkewDrift_inner_self
    _ = 1 := by
      have hsum : (∑ z : Vertex 4, inner ℂ (directSkewDrift 0 (rowSampleEnv z))
          (directSkewDrift 0 (rowSampleEnv z))) = 16 := by
        simp only [directSkewDrift_inner_self_rowSampleEnv]
        simp
      rw [hsum]
      norm_num

lemma rowModel_phi_zero_norm : ‖rowModel.phi 0‖ = 1 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (rowModel.phi 0)
  rw [rowModel_inner_phi_zero_self] at h
  norm_num at h
  nlinarith [norm_nonneg (rowModel.phi 0)]

lemma rowModel_skewPart_phi_zero_norm :
    ‖rowModel.skewPart (rowModel.phi 0)‖ = 1 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ)
    (rowModel.skewPart (rowModel.phi 0))
  rw [rowModel_inner_skewPart_phi_zero_self] at h
  norm_num at h
  nlinarith [norm_nonneg (rowModel.skewPart (rowModel.phi 0))]

lemma measurable_drift_translate_inner (z : Lattice) :
    Measurable (fun ω => inner ℂ (drift 0 ω) (drift 0 (translate z ω))) := by
  simp only [RCLike.inner_apply]
  exact ((measurable_drift 0).comp (measurable_translate z)).mul
    (Complex.continuous_conj.measurable.comp (measurable_drift 0))

lemma rowModel_inner_phi_translate_zero (z : Lattice) :
    inner ℂ (rowModel.phi 0) (rowModel.translateL z (rowModel.phi 0)) =
      ∫ ω, inner ℂ (drift 0 ω) (drift 0 (translate z ω)) ∂rowOrbitMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rowModel.coeFn_phi 0,
    rowModel.coeFn_translateL z (rowModel.phi 0),
    rowModel.ae_translate z (rowModel.coeFn_phi 0)] with ω h0 hT hTz
  rw [h0, hT, hTz]

lemma rowOrbit_mean_integer : (∑ z : Vertex 4, rowValue z.2) = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [rowUniform_mean, Finset.sum_const_zero]

lemma rowOrbit_lag_two_integer :
    (∑ z : Vertex 4, rowValue z.2 * rowValue (z.2 + 2)) = -16 := by
  rw [Fintype.sum_prod_type]
  simp [rowUniform_lag_two]

lemma rowModel_expectation_phi_zero : rowModel.expectation (rowModel.phi 0) = 0 := by
  rw [rowModel.expectation_apply, integral_congr_ae (rowModel.coeFn_phi 0)]
  change (∫ ω, drift 0 ω ∂rowOrbitMeasure) = 0
  rw [integral_rowOrbitMeasure_eq_average _ (measurable_drift 0)]
  have hsum : (∑ z : Vertex 4, drift 0 (rowSampleEnv z)) = 0 := by
    simp_rw [drift_rowSampleEnv]
    exact_mod_cast rowOrbit_mean_integer
  rw [hsum]
  norm_num

lemma drift_translate_two_vertical_rowSampleEnv (z : Vertex 4) :
    inner ℂ (drift 0 (rowSampleEnv z))
      (drift 0 (translate (2 • InfiniteVolume.step 1) (rowSampleEnv z))) =
        ((rowValue z.2 * rowValue (z.2 + 2) : ℤ) : ℂ) := by
  have hv : vertexMod 4 (2 • InfiniteVolume.step 1) = (0, 2) := by decide
  rw [translate_rowSampleEnv, hv]
  simp only [Prod.snd_add, drift_rowSampleEnv]
  rw [show (2 : ZMod 4) + z.2 = z.2 + 2 by exact add_comm _ _]
  norm_num [RCLike.inner_apply]
  ring

lemma rowModel_covariance_phi_zero_two_vertical :
    inner ℂ (rowModel.phi 0)
      (rowModel.translateL (2 • InfiniteVolume.step 1) (rowModel.phi 0)) = -1 := by
  rw [rowModel_inner_phi_translate_zero,
    integral_rowOrbitMeasure_eq_average _ (measurable_drift_translate_inner _)]
  have hsum : (∑ z : Vertex 4, inner ℂ (drift 0 (rowSampleEnv z))
      (drift 0 (translate (2 • InfiniteVolume.step 1) (rowSampleEnv z)))) = -16 := by
    simp_rw [drift_translate_two_vertical_rowSampleEnv]
    exact_mod_cast rowOrbit_lag_two_integer
  rw [hsum]
  norm_num

lemma rowModel_horizontal_base_drift :
    drift 0 (rowSampleEnv 0) = 1 := by
  rw [drift_rowSampleEnv]
  have h : rowValue (0 : Vertex 4).2 = 1 := by decide
  rw [h]
  norm_num

lemma rowModel_hMinusEnergy_phi_zero_exact {lambda : ℝ} (hlambda : 0 < lambda) :
    rowModel.dissipativeSkewPair.hMinusEnergy hlambda (rowModel.phi 0) =
      (1 + lambda)⁻¹ := by
  rw [rowModel_hMinusEnergy_phi_zero hlambda, rowModel_phi_zero_norm]
  norm_num [div_eq_mul_inv, add_comm]

lemma rowModel_dualSkewEnergy_phi_zero_exact {lambda : ℝ} (hlambda : 0 < lambda) :
    rowModel.dissipativeSkewPair.dualSkewEnergy hlambda (rowModel.phi 0) =
      (1 + lambda)⁻¹ ^ 3 := by
  rw [rowModel_dualSkewEnergy_phi_zero hlambda, rowModel_skewPart_phi_zero_norm]
  norm_num [div_eq_mul_inv, add_comm]

lemma rowModel_dualEnergyAtMass_one :
    rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1 = 1 / 2 := by
  rw [rowModel.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy
    (by norm_num : (0 : ℝ) < 1), rowModel_hMinusEnergy_phi_zero_exact]
  norm_num

lemma rowModel_dualEnergyAtMass_half :
    rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) (1 / 2) =
      2 / 3 := by
  rw [rowModel.dissipativeSkewPair.dualEnergyAtMass_eq_hMinusEnergy
    (by norm_num : (0 : ℝ) < 1 / 2), rowModel_hMinusEnergy_phi_zero_exact]
  norm_num

lemma rowModel_dualSkewEnergy_one :
    rowModel.dissipativeSkewPair.dualSkewEnergy
      (by norm_num : (0 : ℝ) < 1) (rowModel.phi 0) = 1 / 8 := by
  rw [rowModel_dualSkewEnergy_phi_zero_exact]
  norm_num

lemma sqrt_half_eq_sqrt_two_div_two : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by nlinarith]
  exact Real.sqrt_sq (by positivity)

lemma rowModel_leftIncrement_iff_secantConstant (K : ℝ) :
    4 * (rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) (1 / 2) -
        rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1) ≤
      (1 - 1 / 2) *
        (K * rowModel.dissipativeSkewPair.dualEnergyAtMass (rowModel.phi 0) 1 *
          Real.sqrt (rowModel.dissipativeSkewPair.dualEnergyAtMass
            (rowModel.phi 0) 1)) ↔
    8 * Real.sqrt 2 / 3 ≤ K := by
  rw [rowModel_dualEnergyAtMass_one, rowModel_dualEnergyAtMass_half,
    sqrt_half_eq_sqrt_two_div_two]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor <;> intro h <;> nlinarith

lemma rowModel_dualSkewEnergy_one_le_of_secantConstant {K : ℝ}
    (hK : 8 * Real.sqrt 2 / 3 ≤ K) :
    rowModel.dissipativeSkewPair.dualSkewEnergy
        (by norm_num : (0 : ℝ) < 1) (rowModel.phi 0) ≤
      K * rowModel.dissipativeSkewPair.hMinusEnergy
          (by norm_num : (0 : ℝ) < 1) (rowModel.phi 0) *
        Real.sqrt (rowModel.dissipativeSkewPair.hMinusEnergy
          (by norm_num : (0 : ℝ) < 1) (rowModel.phi 0)) := by
  apply rowModel.dualSkewEnergy_le_of_leftIncrementWindow
    (lambda := 1) (mu := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (rowModel.phi 0)
  exact (rowModel_leftIncrement_iff_secantConstant K).2 hK

/-- The same lag-two covariance in the real-part convention used by the
nonperiodic lattice covariance series. -/
lemma rowModel_re_covariance_phi_zero_two_vertical :
    re (inner ℂ (rowModel.phi 0)
      (rowModel.translateL (2 • InfiniteVolume.step 1) (rowModel.phi 0))) = -1 := by
  rw [rowModel_covariance_phi_zero_two_vertical]
  norm_num

end SquareIce.Analysis.RowBandGeometricTimeClient
