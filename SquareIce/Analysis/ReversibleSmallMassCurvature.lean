/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Quantitative curvature and small-mass increments of the reversible resolvent.
-/
import SquareIce.Analysis.ReversibleSourceMassPerturbation
import SquareIce.Analysis.ReversibleDyadicIntegralLadder

/-!
# Small-mass reversible-resolvent curvature

For `a(λ) = re ⟪V, (λI-S)⁻¹ V⟫`, self-adjointness and Cauchy--Schwarz
give quantitative lower bounds for `-a'`, `a''`, and finite increments to the
left.  These are bounds for the reversible minimizer only.  They do not
identify it with the full nonreversible minimizer and do not assert the
small-mass logarithmic response law.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

open SquareIce.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Cauchy--Schwarz lower bound for the squared reversible minimizer norm.
All terms are computed for the literal symmetric resolvent. -/
theorem dualEnergyAtMass_sq_le_norm_sq_mul_norm_dualResolvent_sq
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.dualEnergyAtMass V lambda ^ 2 ≤
      ‖V‖ ^ 2 * ‖P.dualResolvent lambda V‖ ^ 2 := by
  have ha : 0 ≤ P.dualEnergyAtMass V lambda := by
    rw [P.dualEnergyAtMass_eq_hMinusEnergy hlambda]
    exact P.hMinusEnergy_nonneg hlambda V
  have hcs : P.dualEnergyAtMass V lambda ≤
      ‖V‖ * ‖P.dualResolvent lambda V‖ := by
    exact re_inner_le_norm V (P.dualResolvent lambda V)
  have hsq := (sq_le_sq₀ ha
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hcs
  simpa only [mul_pow] using hsq

/-- A second application of the symmetric resolvent dominates the square of
its first minimizer norm, after normalization by `‖V‖`. -/
theorem norm_dualResolvent_sq_le_norm_mul_norm_secondDualResolvent
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    ‖P.dualResolvent lambda V‖ ^ 2 ≤
      ‖V‖ * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖ := by
  have hsymm :
      re ⟪V, P.dualResolvent lambda (P.dualResolvent lambda V)⟫_ℂ =
        re ⟪P.dualResolvent lambda V, P.dualResolvent lambda V⟫_ℂ := by
    rw [P.dualResolvent_eq_hInverse hlambda]
    exact P.re_inner_hInverse_symm hlambda V ((P.hEquiv hlambda).symm V)
  calc
    ‖P.dualResolvent lambda V‖ ^ 2 =
        re ⟪V, P.dualResolvent lambda (P.dualResolvent lambda V)⟫_ℂ := by
      rw [hsymm, inner_self_eq_norm_sq]
    _ ≤ ‖V‖ * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖ :=
      re_inner_le_norm _ _

/-- The fourth power of the reversible dual energy is controlled by the
second resolvent image.  The exponent six on `‖V‖` is exact. -/
theorem dualEnergyAtMass_fourth_le_norm_six_mul_secondDualResolvent_sq
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.dualEnergyAtMass V lambda ^ 4 ≤
      ‖V‖ ^ 6 * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖ ^ 2 := by
  have hfirst := P.dualEnergyAtMass_sq_le_norm_sq_mul_norm_dualResolvent_sq
    hlambda V
  have hsecond := P.norm_dualResolvent_sq_le_norm_mul_norm_secondDualResolvent
    hlambda V
  have hcube : P.dualEnergyAtMass V lambda ^ 2 ≤
      ‖V‖ ^ 3 * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖ := by
    calc
      P.dualEnergyAtMass V lambda ^ 2 ≤
          ‖V‖ ^ 2 * ‖P.dualResolvent lambda V‖ ^ 2 := hfirst
      _ ≤ ‖V‖ ^ 2 *
          (‖V‖ * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖) :=
        mul_le_mul_of_nonneg_left hsecond (sq_nonneg _)
      _ = ‖V‖ ^ 3 * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖ := by
        ring
  have hsq := (sq_le_sq₀ (sq_nonneg _)
    (mul_nonneg (pow_nonneg (norm_nonneg _) 3) (norm_nonneg _))).2 hcube
  calc
    P.dualEnergyAtMass V lambda ^ 4 = (P.dualEnergyAtMass V lambda ^ 2) ^ 2 := by
      ring
    _ ≤ (‖V‖ ^ 3 * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖) ^ 2 := hsq
    _ = ‖V‖ ^ 6 * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖ ^ 2 := by
      ring

/-- Quantitative lower curvature of the reversible resolvent energy.  This is
the exact second derivative already constructed from the resolvent, bounded
below at every positive mass without a spectral-gap hypothesis. -/
theorem two_mass_mul_dualEnergyAtMass_fourth_div_le_deriv_deriv
    {lambda : ℝ} (hlambda : 0 < lambda) {V : E} (hV : V ≠ 0) :
    2 * lambda * P.dualEnergyAtMass V lambda ^ 4 / ‖V‖ ^ 6 ≤
      deriv (fun mu : ℝ => deriv (fun nu : ℝ => P.dualEnergyAtMass V nu) mu) lambda := by
  have hnorm : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hfourth := P.dualEnergyAtMass_fourth_le_norm_six_mul_secondDualResolvent_sq
    hlambda V
  have hdiv : P.dualEnergyAtMass V lambda ^ 4 / ‖V‖ ^ 6 ≤
      ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖ ^ 2 := by
    apply (div_le_iff₀ (pow_pos hnorm 6)).2
    simpa only [mul_comm] using hfourth
  have hcoercive := P.hEnergy_lower lambda
    (P.dualResolvent lambda (P.dualResolvent lambda V))
  rw [P.deriv_deriv_dualEnergyAtMass hlambda V]
  calc
    2 * lambda * P.dualEnergyAtMass V lambda ^ 4 / ‖V‖ ^ 6 =
        2 * (lambda * (P.dualEnergyAtMass V lambda ^ 4 / ‖V‖ ^ 6)) := by ring
    _ ≤ 2 * (lambda * ‖P.dualResolvent lambda (P.dualResolvent lambda V)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdiv hlambda.le) (by norm_num)
    _ ≤ 2 * P.hEnergy lambda
        (P.dualResolvent lambda (P.dualResolvent lambda V)) :=
      mul_le_mul_of_nonneg_left hcoercive (by norm_num)

/-- A quadratic lower increment toward every smaller positive mass.  The
transition defect is retained in the proof and discarded only after its
nonnegativity is known; no logarithmic growth premise is used. -/
theorem dualEnergyAtMass_add_quadratic_left_increment_le
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) {V : E} (hV : V ≠ 0) :
    P.dualEnergyAtMass V lambda +
        (lambda - mu) * (P.dualEnergyAtMass V lambda ^ 2 / ‖V‖ ^ 2) ≤
      P.dualEnergyAtMass V mu := by
  have hnorm : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hfirst := P.dualEnergyAtMass_sq_le_norm_sq_mul_norm_dualResolvent_sq
    hlambda V
  have hdiv : P.dualEnergyAtMass V lambda ^ 2 / ‖V‖ ^ 2 ≤
      ‖P.dualResolvent lambda V‖ ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hnorm)).2
    simpa only [mul_comm] using hfirst
  have hscaled := mul_le_mul_of_nonneg_left hdiv (sub_pos.mpr hmulambda).le
  have hid := P.dualEnergy_sub_eq_mass_mul_norm_sq_add_defect
    hlambda hmu V
  have hdefect : 0 ≤ P.hEnergy mu
      (P.dualResolvent mu V - P.dualResolvent lambda V) :=
    P.hEnergy_nonneg hmu.le _
  linarith

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk
open SquareIce.Analysis.FullPlaneLocalBandSource

variable (D : StationaryModel)

/-- Exact dyadic small-mass recurrence for the reversible dual energy of any
nonzero observable in the actual stationary model. -/
theorem dyadic_dualEnergyAtMass_quadratic_step
    {V : D.H} (hV : V ≠ 0) (n : ℕ) :
    D.dissipativeSkewPair.dualEnergyAtMass V (dyadicResponseMass n) +
        (dyadicResponseMass n / 2) *
          (D.dissipativeSkewPair.dualEnergyAtMass V (dyadicResponseMass n) ^ 2 /
            ‖V‖ ^ 2) ≤
      D.dissipativeSkewPair.dualEnergyAtMass V (dyadicResponseMass (n + 1)) := by
  have hmstep : dyadicResponseMass (n + 1) < dyadicResponseMass n := by
    rw [← dyadicResponseMass_ratio n]
    have hm := dyadicResponseMass_pos n
    linarith
  have hstep := D.dissipativeSkewPair.dualEnergyAtMass_add_quadratic_left_increment_le
    (dyadicResponseMass_pos n) (dyadicResponseMass_pos (n + 1)) hmstep hV
  have hdelta : dyadicResponseMass n - dyadicResponseMass (n + 1) =
      dyadicResponseMass n / 2 := by
    rw [← dyadicResponseMass_ratio n]
    ring
  simpa only [hdelta] using hstep

/-- The original `phi 0` recurrence on the literal dyadic small-mass ladder.
Open support supplies only primitive nondegeneracy; the existing bound
`‖D.phi 0‖ ≤ 1` removes the denominator.  This remains a reversible-resolvent
statement, not a full-response or logarithmic bound. -/
theorem original_dyadic_dualEnergy_quadratic_step_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure] (n : ℕ) :
    D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass n) +
        (dyadicResponseMass n / 2) *
          D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass n) ^ 2 ≤
      D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass (n + 1)) := by
  let a : ℝ := D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass n)
  let v : ℝ := ‖D.phi 0‖
  have hv : 0 < v := norm_pos_iff.mpr (phi_zero_ne_zero_of_openPos D)
  have hv1 : v ≤ 1 := norm_phi_le_one D 0
  have hbase := D.dyadic_dualEnergyAtMass_quadratic_step
    (phi_zero_ne_zero_of_openPos D) n
  have hsq : a ^ 2 ≤ a ^ 2 / v ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hv)).2
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hv2 (sq_nonneg a)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq
    (by exact div_nonneg (dyadicResponseMass_pos n).le (by norm_num) : 0 ≤ dyadicResponseMass n / 2)
  change a + (dyadicResponseMass n / 2) * a ^ 2 ≤
    D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass (n + 1))
  change a + (dyadicResponseMass n / 2) * (a ^ 2 / v ^ 2) ≤
    D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass (n + 1)) at hbase
  exact (add_le_add_right hmul a).trans hbase

/-- The original-`phi 0` quadratic increments telescope through every finite
initial segment of the dyadic ladder.  The lower bound is cumulative and
quantitative, but no assertion is made about divergence of the weighted
square sum or about the physical small-mass logarithm. -/
theorem original_dyadic_dualEnergy_quadratic_sum_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure] (N : ℕ) :
    D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass 0) +
        ∑ n ∈ Finset.range N, (dyadicResponseMass n / 2) *
          D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass n) ^ 2 ≤
      D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) (dyadicResponseMass N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hstep := D.original_dyadic_dualEnergy_quadratic_step_of_openPos N
      rw [Finset.sum_range_succ]
      linarith

end SquareIce.InfiniteVolume.StationaryModel
