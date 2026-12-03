/-
Copyright 2026 Square Ice formalisation contributors
Licensed under the Apache License, Version 2.0.
-/
import SquareIce.Analysis.NonperiodicSmallMassLowerTrace
import SquareIce.Analysis.ReversibleHeightIdentity

/-!
# Signed nonperiodic covariance budgets

The diagonal Green term need not minorize a resolvent quadratic form when
off-diagonal covariances have arbitrary signs. This module isolates the exact
negative Green part and proves the general lower bound obtained by retaining
it. No positivity, periodicity, spectral measure or finite-range hypothesis is
used. The physical small-mass consequence remains conditional on a bound on
this explicitly defined negative part.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology Real
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter Set
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy.SignedCovarianceBudget

open SquareIce SquareIce.InfiniteVolume SquareIce.FullPlaneWalk
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleHeightIdentity
open SquareIce.MassiveHeat InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect

noncomputable section

/-- The negative part of one absolutely summable base Green--covariance term. -/
def negativeCovarianceTerm (D : StationaryModel) (μ : ℝ) (V : D.H)
    (z : Lattice) : ℝ :=
  max 0 (-realCovarianceTerm D μ V z)

/-- The complete negative Green mass. It is finite at every positive mass. -/
def negativeCovarianceMass (D : StationaryModel) (μ : ℝ) (V : D.H) : ℝ :=
  ∑' z : Lattice, negativeCovarianceTerm D μ V z

lemma negativeCovarianceTerm_nonneg (D : StationaryModel) (μ : ℝ) (V : D.H)
    (z : Lattice) : 0 ≤ negativeCovarianceTerm D μ V z := by
  exact le_max_left _ _

lemma realCovarianceTerm_add_negativeCovarianceTerm_nonneg
    (D : StationaryModel) (μ : ℝ) (V : D.H) (z : Lattice) :
    0 ≤ realCovarianceTerm D μ V z + negativeCovarianceTerm D μ V z := by
  rcases le_total 0 (realCovarianceTerm D μ V z) with hz | hz
  · rw [negativeCovarianceTerm, max_eq_left (neg_nonpos.mpr hz), add_zero]
    exact hz
  · rw [negativeCovarianceTerm, max_eq_right (neg_nonneg.mpr hz), add_neg_cancel]

/-- Absolute summability of the negative Green part, not merely conditional
summability of the signed series. -/
theorem summable_negativeCovarianceTerm (D : StationaryModel) {μ : ℝ}
    (hμ : 0 < μ) (V : D.H) : Summable (negativeCovarianceTerm D μ V) := by
  apply Summable.of_norm_bounded (summable_realCovarianceTerm D hμ V).norm
  intro z
  rcases le_total 0 (realCovarianceTerm D μ V z) with hz | hz
  · simp [negativeCovarianceTerm, max_eq_left (neg_nonpos.mpr hz)]
  · simp [negativeCovarianceTerm, max_eq_right (neg_nonneg.mpr hz), Real.norm_eq_abs]

lemma negativeCovarianceMass_nonneg (D : StationaryModel) (μ : ℝ) (V : D.H) :
    0 ≤ negativeCovarianceMass D μ V := by
  exact tsum_nonneg (negativeCovarianceTerm_nonneg D μ V)

lemma negativeCovarianceTerm_eq_zero_of_covariance_nonneg
    (D : StationaryModel) (μ : ℝ) (V : D.H) (z : Lattice)
    (hcov : 0 ≤ re ⟪V, D.translateL z V⟫_ℂ) :
    negativeCovarianceTerm D μ V z = 0 := by
  rw [negativeCovarianceTerm, realCovarianceTerm]
  exact max_eq_left (neg_nonpos.mpr
    (mul_nonneg (massiveWalkKernel_nonneg μ z) hcov))

/-- The signed budget vanishes exactly in the previously treated situation
where every base covariance is nonnegative. -/
theorem negativeCovarianceMass_eq_zero_of_covariance_nonneg
    (D : StationaryModel) (μ : ℝ) (V : D.H)
    (hcov : ∀ z : Lattice, 0 ≤ re ⟪V, D.translateL z V⟫_ℂ) :
    negativeCovarianceMass D μ V = 0 := by
  unfold negativeCovarianceMass
  calc
    (∑' z : Lattice, negativeCovarianceTerm D μ V z) =
        ∑' _z : Lattice, (0 : ℝ) := by
      apply tsum_congr
      intro z
      exact negativeCovarianceTerm_eq_zero_of_covariance_nonneg D μ V z (hcov z)
    _ = 0 := tsum_zero

lemma negativeCovarianceTerm_zero (D : StationaryModel) (μ : ℝ)
    (V : D.H) : negativeCovarianceTerm D μ V 0 = 0 := by
  rw [negativeCovarianceTerm, realCovarianceTerm]
  have hself : re ⟪V, D.translateL (0 : Lattice) V⟫_ℂ = ‖V‖ ^ 2 := by
    rw [D.translateL_zero]
    exact inner_self_eq_norm_sq V
  rw [hself, max_eq_left (neg_nonpos.mpr
    (mul_nonneg (massiveWalkKernel_nonneg μ 0) (sq_nonneg ‖V‖)))]

lemma walkDualEnergy_evenLift_eq_tsum_realCovarianceTerm
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (V : D.H) :
    walkDualEnergy D μ (evenLift D 2 V) = ∑' z, realCovarianceTerm D μ V z := by
  rw [walkDualEnergy_eq_tsum_real_covariance D hμ]
  apply tsum_congr
  intro z
  rw [realCovarianceTerm, covariance_evenLift]

/-- The diagonal Green term is bounded by the complete energy plus its
negative Green part. The compared series is nonnegative pointwise. -/
theorem diagonal_le_walkDualEnergy_add_negativeCovarianceMass
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (V : D.H) :
    massiveWalkKernel μ 0 * ‖V‖ ^ 2 ≤
      walkDualEnergy D μ (evenLift D 2 V) + negativeCovarianceMass D μ V := by
  let f : Lattice → ℝ := realCovarianceTerm D μ V
  let n : Lattice → ℝ := negativeCovarianceTerm D μ V
  have hf : Summable f := summable_realCovarianceTerm D hμ V
  have hn : Summable n := summable_negativeCovarianceTerm D hμ V
  have hsum := (hf.add hn).le_tsum (0 : Lattice)
    (fun z _ => realCovarianceTerm_add_negativeCovarianceTerm_nonneg D μ V z)
  rw [hf.tsum_add hn] at hsum
  have hzero : f 0 + n 0 = massiveWalkKernel μ 0 * ‖V‖ ^ 2 := by
    dsimp [f, n]
    rw [negativeCovarianceTerm_zero D μ, add_zero, realCovarianceTerm]
    simp [pow_two]
  rw [hzero, ← walkDualEnergy_evenLift_eq_tsum_realCovarianceTerm D hμ V] at hsum
  exact hsum

/-- General signed lower comparison. Global covariance nonnegativity is not
required; its possible failure is charged to `negativeCovarianceMass`. -/
theorem diagonal_sub_negativeCovarianceMass_le_walkDualEnergy
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (V : D.H) :
    massiveWalkKernel μ 0 * ‖V‖ ^ 2 - negativeCovarianceMass D μ V ≤
      walkDualEnergy D μ (evenLift D 2 V) := by
  linarith [diagonal_le_walkDualEnergy_add_negativeCovarianceMass D hμ V]

/-- Physical reversible-energy form, retaining the augmented mass `2*lambda`
and the exact factor two. -/
theorem two_mul_diagonal_sub_two_mul_negativeCovarianceMass_le_hMinusEnergy
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    2 * (massiveWalkKernel (2 * lambda) 0 * ‖V‖ ^ 2 -
        negativeCovarianceMass D (2 * lambda) V) ≤
      D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  rw [hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift D hlambda]
  exact mul_le_mul_of_nonneg_left
    (diagonal_sub_negativeCovarianceMass_le_walkDualEnergy D (by positivity) V)
    (by norm_num)

/-- A quantitative negative-part budget gives the same reversible lower window
without requiring every covariance to be nonnegative. -/
theorem hMinusEnergy_lower_of_negativeCovarianceBudget
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) {B : ℝ}
    (hbudget : negativeCovarianceMass D (2 * lambda) V + B ≤
      massiveWalkKernel (2 * lambda) 0 * ‖V‖ ^ 2) :
    2 * B ≤ D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  have hmain := two_mul_diagonal_sub_two_mul_negativeCovarianceMass_le_hMinusEnergy
    D hlambda V
  linarith

/-- Physical nonreversible response from a signed Green budget. This is the
signed-budget counterpart of the positive-covariance lower window. -/
theorem sqrt_log_two_mass_le_massiveResponse_of_negativeCovarianceBudget
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (h2lambda : 2 * lambda ≤ 1) (V : D.H) {K c : ℝ} (hK : 0 ≤ K)
    (ha1 : 1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda V)
    (hc : 0 ≤ c)
    (hbudget : negativeCovarianceMass D (2 * lambda) V +
        c * Real.log (2 * lambda)⁻¹ * ‖V‖ ^ 2 ≤
      massiveWalkKernel (2 * lambda) 0 * ‖V‖ ^ 2)
    (hskew : D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      K * D.dissipativeSkewPair.hMinusEnergy hlambda V *
        Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda V)) :
    (2 * Real.sqrt (2 * c * ‖V‖ ^ 2) / (1 + K)) *
        Real.sqrt (Real.log (2 * lambda)⁻¹) ≤ D.massiveResponse hlambda V := by
  have hmass : 0 < 2 * lambda := by positivity
  have hL : 0 ≤ Real.log (2 * lambda)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hmass).2 h2lambda)
  have hbase := hMinusEnergy_lower_of_negativeCovarianceBudget D hlambda V hbudget
  apply D.sqrt_mul_le_massiveResponse_of_dualEnergy hlambda V
    (by positivity : 0 ≤ 2 * c * ‖V‖ ^ 2) hL hK ha1
  · convert hbase using 1 ; ring
  · exact hskew

/-- Unit reversible-energy floor for the horizontal physical source under the
explicit signed Green budget. No covariance-sign premise is used. -/
lemma one_le_hMinusEnergy_horizontal_of_mem_smallMass_of_budget
    (D : StationaryModel) [D.π.IsOpenPosMeasure]
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hsmall : lambda ≤ horizontalSmallMassThreshold D)
    (hbudget : negativeCovarianceMass D (2 * lambda) (D.phi 0) +
        (Real.exp (-3) / Real.pi ^ 2) * Real.log (2 * lambda)⁻¹ *
          ‖D.phi 0‖ ^ 2 ≤
      massiveWalkKernel (2 * lambda) 0 * ‖D.phi 0‖ ^ 2) :
    1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) := by
  let q : ℝ := horizontalGreenEnergyCoefficient D
  have hq : 0 < q := horizontalGreenEnergyCoefficient_pos D
  have hquarter : lambda ≤ 1 / 4 := hsmall.trans (min_le_left _ _)
  have hexp : 2 * lambda ≤ Real.exp (-q⁻¹) := by
    have h := hsmall.trans (min_le_right (1 / 4 : ℝ)
      ((1 / 2 : ℝ) * Real.exp (-(horizontalGreenEnergyCoefficient D)⁻¹)))
    dsimp [q] at h ⊢
    linarith
  have hmass : 0 < 2 * lambda := by positivity
  have hinv : Real.exp q⁻¹ ≤ (2 * lambda)⁻¹ := by
    have h := (inv_le_inv₀ (Real.exp_pos (-q⁻¹)) hmass).2 hexp
    simpa [← Real.exp_neg] using h
  have hlog : q⁻¹ ≤ Real.log (2 * lambda)⁻¹ := by
    have h := Real.log_le_log (Real.exp_pos q⁻¹) hinv
    simpa only [Real.log_exp] using h
  have hqlog : 1 ≤ q * Real.log (2 * lambda)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hlog hq.le
    calc
      (1 : ℝ) = q * q⁻¹ := by field_simp [hq.ne']
      _ ≤ q * Real.log (2 * lambda)⁻¹ := hmul
  have hbase := hMinusEnergy_lower_of_negativeCovarianceBudget D hlambda
    (D.phi 0) hbudget
  have hlower : q * Real.log (2 * lambda)⁻¹ ≤
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) := by
    calc
      q * Real.log (2 * lambda)⁻¹ =
          2 * ((Real.exp (-3) / Real.pi ^ 2) * Real.log (2 * lambda)⁻¹ *
            ‖D.phi 0‖ ^ 2) := by
        dsimp [q, horizontalGreenEnergyCoefficient]
        ring
      _ ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) := hbase
  exact hqlog.trans hlower

/-- Lower half of the small-mass response trace using a signed Green budget,
not an all-site covariance nonnegativity assumption. -/
theorem horizontal_sqrt_log_le_massiveResponseTrace_of_smallMass_of_budget
    (D : StationaryModel) [D.π.IsOpenPosMeasure] {K : ℝ} (hK : 0 ≤ K)
    (hbudget : ∀ (lambda : ℝ) (_hlambda : 0 < lambda),
      lambda ≤ horizontalSmallMassThreshold D →
        negativeCovarianceMass D (2 * lambda) (D.phi 0) +
          (Real.exp (-3) / Real.pi ^ 2) * Real.log (2 * lambda)⁻¹ *
            ‖D.phi 0‖ ^ 2 ≤
        massiveWalkKernel (2 * lambda) 0 * ‖D.phi 0‖ ^ 2)
    (hskew : ∀ (lambda : ℝ) (hlambda : 0 < lambda),
      lambda ≤ horizontalSmallMassThreshold D →
        D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi 0) ≤
          K * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) *
            Real.sqrt (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0))) :
    ∀ (lambda : ℝ) (hlambda : 0 < lambda),
      lambda ≤ horizontalSmallMassThreshold D →
        horizontalResponseLowerConstant D K * Real.sqrt (Real.log lambda⁻¹) ≤
          massiveResponseTrace D hlambda := by
  intro lambda hlambda hsmall
  let q : ℝ := horizontalGreenEnergyCoefficient D
  let B : ℝ := 2 * Real.sqrt q / (1 + K)
  have hq : 0 < q := horizontalGreenEnergyCoefficient_pos D
  have hquarter : lambda ≤ 1 / 4 := hsmall.trans (min_le_left _ _)
  have h2lambda : 2 * lambda ≤ 1 := by linarith
  have hKden : 0 < 1 + K := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha1 := one_le_hMinusEnergy_horizontal_of_mem_smallMass_of_budget
    D hlambda hsmall (hbudget lambda hlambda hsmall)
  have hresponse := sqrt_log_two_mass_le_massiveResponse_of_negativeCovarianceBudget
    D hlambda h2lambda (D.phi 0) hK ha1
    (by positivity : 0 ≤ Real.exp (-3) / Real.pi ^ 2)
    (hbudget lambda hlambda hsmall) (hskew lambda hlambda hsmall)
  change B * Real.sqrt (Real.log (2 * lambda)⁻¹) ≤
    D.massiveResponse hlambda (D.phi 0) at hresponse
  have hother : 0 ≤ D.massiveResponse hlambda (D.phi 1) :=
    D.massiveResponse_nonneg hlambda (D.phi 1)
  have htrace : B * Real.sqrt (Real.log (2 * lambda)⁻¹) ≤
      massiveResponseTrace D hlambda := by
    rw [massiveResponseTrace, Fin.sum_univ_two]
    linarith
  have hlog := half_log_inv_le_log_two_mul_inv hlambda hquarter
  have hL : 0 ≤ Real.log lambda⁻¹ := by
    apply Real.log_nonneg
    exact (one_le_inv₀ hlambda).2 (by linarith)
  have hlogs : Real.log lambda⁻¹ ≤ 2 * Real.log (2 * lambda)⁻¹ := by
    linarith
  have hsqrt : Real.sqrt (Real.log lambda⁻¹) ≤
      Real.sqrt 2 * Real.sqrt (Real.log (2 * lambda)⁻¹) := by
    calc
      Real.sqrt (Real.log lambda⁻¹) ≤
          Real.sqrt (2 * Real.log (2 * lambda)⁻¹) := Real.sqrt_le_sqrt hlogs
      _ = Real.sqrt 2 * Real.sqrt (Real.log (2 * lambda)⁻¹) :=
        Real.sqrt_mul (by norm_num) _
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  change (B / Real.sqrt 2) * Real.sqrt (Real.log lambda⁻¹) ≤
    massiveResponseTrace D hlambda
  calc
    (B / Real.sqrt 2) * Real.sqrt (Real.log lambda⁻¹) ≤
        (B / Real.sqrt 2) *
          (Real.sqrt 2 * Real.sqrt (Real.log (2 * lambda)⁻¹)) :=
      mul_le_mul_of_nonneg_left hsqrt (div_nonneg hB hsqrt2.le)
    _ = B * Real.sqrt (Real.log (2 * lambda)⁻¹) := by
      field_simp [hsqrt2.ne']
    _ ≤ massiveResponseTrace D hlambda := htrace

end

end SquareIce.Analysis.NonperiodicWalkEnergy.SignedCovarianceBudget
