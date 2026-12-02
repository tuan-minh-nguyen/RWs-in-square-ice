/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0
-/
import SquareIce.Analysis.NonperiodicGreenLowerWindow
import SquareIce.Analysis.FullPlaneLocalBandSource

/-!
# An all-small-mass nonperiodic lower window for the physical response trace

This module assembles the nonperiodic diagonal Green lower window with the
exact Schur/dual-skew response lower bound.  The Green window itself proves
the unit reversible-energy floor beyond an explicit threshold; that floor is
not added as a separate premise.  Only horizontal base-covariance
nonnegativity and small-mass dual-skew control remain.  The result is the
lower half of the physical small-mass gate, not the upper half.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology Real
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter Set
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce SquareIce.InfiniteVolume SquareIce.FullPlaneWalk
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.FullPlaneLocalBandSource

noncomputable section

/-- The coefficient in the diagonal Green lower window for the literal
horizontal physical source. -/
def horizontalGreenEnergyCoefficient (D : StationaryModel) : ℝ :=
  2 * (Real.exp (-3) / Real.pi ^ 2) * ‖D.phi 0‖ ^ 2

/-- The explicit mass threshold beyond which the Green lower window also
proves the unit reversible-energy floor. -/
def horizontalSmallMassThreshold (D : StationaryModel) : ℝ :=
  min (1 / 4 : ℝ)
    ((1 / 2 : ℝ) * Real.exp (-(horizontalGreenEnergyCoefficient D)⁻¹))

/-- The response-trace constant after comparing `log (2*lambda)⁻¹` with
`log lambda⁻¹`; the factor `sqrt 2` is exactly the cost of that comparison. -/
def horizontalResponseLowerConstant (D : StationaryModel) (K : ℝ) : ℝ :=
  (2 * Real.sqrt (horizontalGreenEnergyCoefficient D) / (1 + K)) / Real.sqrt 2

lemma horizontalGreenEnergyCoefficient_pos (D : StationaryModel)
    [D.π.IsOpenPosMeasure] : 0 < horizontalGreenEnergyCoefficient D := by
  have hphi : D.phi 0 ≠ 0 := phi_zero_ne_zero_of_openPos D
  have hnorm : 0 < ‖D.phi 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hphi)
  dsimp [horizontalGreenEnergyCoefficient]
  positivity

lemma horizontalGreenEnergyCoefficient_nonneg (D : StationaryModel) :
    0 ≤ horizontalGreenEnergyCoefficient D := by
  dsimp [horizontalGreenEnergyCoefficient]
  positivity

lemma horizontalSmallMassThreshold_pos (D : StationaryModel) :
    0 < horizontalSmallMassThreshold D := by
  dsimp [horizontalSmallMassThreshold]
  positivity

lemma half_log_inv_le_log_two_mul_inv {lambda : ℝ}
    (hlambda : 0 < lambda) (hlambdaQuarter : lambda ≤ 1 / 4) :
    (1 / 2 : ℝ) * Real.log lambda⁻¹ ≤ Real.log (2 * lambda)⁻¹ := by
  have hinv : (4 : ℝ) ≤ lambda⁻¹ := by
    have h := (inv_le_inv₀ (show 0 < (1 / 4 : ℝ) by norm_num) hlambda).2
      hlambdaQuarter
    norm_num at h ⊢
    exact h
  have hlog4 : Real.log 4 ≤ Real.log lambda⁻¹ :=
    Real.log_le_log (by norm_num) hinv
  have hlog2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hform : Real.log (2 * lambda)⁻¹ = Real.log lambda⁻¹ - Real.log 2 := by
    rw [show (2 * lambda)⁻¹ = lambda⁻¹ / 2 by
      field_simp [hlambda.ne']]
    exact Real.log_div (inv_ne_zero hlambda.ne') (by norm_num)
  rw [hform]
  nlinarith

/-- At every mass below the explicit threshold, nonnegative horizontal base
covariance gives the unit reversible-energy floor for the actual source. -/
lemma one_le_hMinusEnergy_horizontal_of_mem_smallMass
    (D : StationaryModel) [D.π.IsOpenPosMeasure]
    (hcov : ∀ z : Lattice, 0 ≤ re ⟪D.phi 0, D.translateL z (D.phi 0)⟫_ℂ)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hsmall : lambda ≤ horizontalSmallMassThreshold D) :
    1 ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) := by
  let q : ℝ := horizontalGreenEnergyCoefficient D
  have hq : 0 < q := horizontalGreenEnergyCoefficient_pos D
  have hquarter : lambda ≤ 1 / 4 :=
    hsmall.trans (min_le_left _ _)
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
  have hlower := hMinusEnergy_lower_of_nonnegative_baseCovariance
    D hlambda (by linarith : 2 * lambda ≤ 1) (D.phi 0) hcov
  have hlower' : q * Real.log (2 * lambda)⁻¹ ≤
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) := by
    calc
      q * Real.log (2 * lambda)⁻¹ =
          2 * (Real.exp (-3) / Real.pi ^ 2) * Real.log (2 * lambda)⁻¹ *
            ‖D.phi 0‖ ^ 2 := by
        dsimp [q, horizontalGreenEnergyCoefficient]
        ring
      _ ≤ D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) := hlower
  exact hqlog.trans hlower'

/-- The lower half of the literal small-mass response gate, on an explicit
all-small-mass interval.  No finite periodic window, spectral surrogate,
reversible-response substitution, or separate unit-energy premise is used. -/
theorem horizontal_sqrt_log_le_massiveResponseTrace_of_smallMass
    (D : StationaryModel) [D.π.IsOpenPosMeasure] {K : ℝ} (hK : 0 ≤ K)
    (hcov : ∀ z : Lattice, 0 ≤ re ⟪D.phi 0, D.translateL z (D.phi 0)⟫_ℂ)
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
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have ha1 := one_le_hMinusEnergy_horizontal_of_mem_smallMass
    D hcov hlambda hsmall
  have hresponse := sqrt_log_two_mass_le_massiveResponse_phi_of_nonnegative_baseCovariance
    D hlambda h2lambda 0 hK ha1 hcov (hskew lambda hlambda hsmall)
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

lemma horizontalResponseLowerConstant_pos (D : StationaryModel)
    [D.π.IsOpenPosMeasure] {K : ℝ} (hK : 0 ≤ K) :
    0 < horizontalResponseLowerConstant D K := by
  have hq := horizontalGreenEnergyCoefficient_pos D
  have hKden : 0 < 1 + K := by linarith
  dsimp [horizontalResponseLowerConstant, horizontalGreenEnergyCoefficient] at *
  positivity

end

end SquareIce.Analysis.NonperiodicWalkEnergy
