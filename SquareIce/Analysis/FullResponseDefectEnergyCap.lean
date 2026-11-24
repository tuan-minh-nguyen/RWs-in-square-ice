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

Comparable minimizer defects yield explicit dyadic energy-square budgets.
-/
import SquareIce.Analysis.FullResponseDefectUpperBound

/-!
# Defect response caps and comparable-defect energy budgets

Write `a_λ` for reversible dual energy, `R_λ` for the physical massive
response and `g_λ` for the exact energy difference of the full and reversible
minimizers.  The exact gap and the Wave 72 defect upper bound give
`λ*g_λ ≤ R_λ`.  On the dyadic ladder, coercivity also gives an explicit
linear-in-`N` upper envelope for the native weighted sum of `a_n*g_n`.

If a retained hypothesis says `θ*a_n ≤ g_n` throughout a finite window, the
same weighted sum controls the corresponding sum of `a_n^2`.  We prove both
the energy-increment budget from Wave 58/72 and the new linear-window budget.
The comparable-defect premise is not proved here, and no logarithmic energy,
vanishing-defect, positive-response-window or asymptotic claim is made.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- The exact response gap converts the Wave 72 defect upper bound into a
cap by the physical response itself.  Both resolvent minimizers remain in the
literal defect on the left. -/
theorem mass_mul_responseMinimizerDefect_le_massiveResponse
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    lambda * D.dissipativeSkewPair.responseMinimizerDefect hlambda V ≤
      D.massiveResponse hlambda V := by
  let P := D.dissipativeSkewPair
  let a : ℝ := P.hMinusEnergy hlambda V
  let R : ℝ := D.massiveResponse hlambda V
  let g : ℝ := P.responseMinimizerDefect hlambda V
  have hden : 0 < lambda + 2 := by linarith
  have hg := D.responseMinimizerDefect_le_two_div_add_mul_hMinusEnergy hlambda V
  have hid := D.two_hMinusEnergy_sub_massiveResponse_eq_two_responseMinimizerDefect
    hlambda V
  change g ≤ (2 / (lambda + 2)) * a at hg
  change 2 * a - R = 2 * g at hid
  change lambda * g ≤ R
  have hmul := mul_le_mul_of_nonneg_left hg hden.le
  have hmul' : (lambda + 2) * g ≤ 2 * a := by
    calc
      (lambda + 2) * g ≤ (lambda + 2) * ((2 / (lambda + 2)) * a) := hmul
      _ = 2 * a := by field_simp [hden.ne']
  linarith

/-- One dyadic weighted defect-energy summand has an entirely coercive cap.
The denominator is exactly the one in the native Wave 58 ladder. -/
private theorem dyadic_weighted_defectEnergy_term_le_half_norm_sq
    {V : D.H} (hV : V ≠ 0) (n : ℕ) :
    let P := D.dissipativeSkewPair
    (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V *
        P.responseMinimizerDefect (dyadicResponseMass_pos n) V / (2 * ‖V‖ ^ 2) ≤
      ‖V‖ ^ 2 / 2 := by
  let P := D.dissipativeSkewPair
  let m : ℝ := dyadicResponseMass n
  let a : ℝ := P.hMinusEnergy (dyadicResponseMass_pos n) V
  let g : ℝ := P.responseMinimizerDefect (dyadicResponseMass_pos n) V
  have hm : 0 < m := dyadicResponseMass_pos n
  have hden : 0 < m + 2 := by positivity
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have ha : a ≤ m⁻¹ * ‖V‖ ^ 2 := P.hMinusEnergy_le_inv_mass_norm_sq
    (dyadicResponseMass_pos n) V
  have hg : g ≤ (2 * ‖V‖ ^ 2) / (m * (m + 2)) :=
    D.responseMinimizerDefect_le_norm_sq_div_mass_mul_add
      (dyadicResponseMass_pos n) V
  have ha0 : 0 ≤ a := P.hMinusEnergy_nonneg (dyadicResponseMass_pos n) V
  have hg0 : 0 ≤ g := P.responseMinimizerDefect_nonneg (dyadicResponseMass_pos n) V
  have hprod : a * g ≤ (m⁻¹ * ‖V‖ ^ 2) * ((2 * ‖V‖ ^ 2) / (m * (m + 2))) :=
    mul_le_mul ha hg hg0 (mul_nonneg (inv_nonneg.mpr hm.le) (sq_nonneg _))
  have hcoef : 0 ≤ m ^ 2 / (2 * ‖V‖ ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
  change m ^ 2 * a * g / (2 * ‖V‖ ^ 2) ≤ ‖V‖ ^ 2 / 2
  calc
    m ^ 2 * a * g / (2 * ‖V‖ ^ 2) = (m ^ 2 / (2 * ‖V‖ ^ 2)) * (a * g) := by ring
    _ ≤ (m ^ 2 / (2 * ‖V‖ ^ 2)) *
        ((m⁻¹ * ‖V‖ ^ 2) * ((2 * ‖V‖ ^ 2) / (m * (m + 2)))) :=
      mul_le_mul_of_nonneg_left hprod hcoef
    _ = ‖V‖ ^ 2 / (m + 2) := by field_simp [hm.ne', hden.ne', hnorm.ne']
    _ ≤ ‖V‖ ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)

/-- A second, purely coercive cap for the native dyadic weighted defect-energy
sum.  Unlike the energy-increment estimate, this envelope retains no terminal
reversible energy.  Its linear growth in the finite window length is explicit
and is not a uniform small-mass bound. -/
theorem dyadic_sum_sq_mass_mul_dualEnergy_mul_defect_le_half_card_mul_norm_sq
    {V : D.H} (hV : V ≠ 0) (N : ℕ) :
    let P := D.dissipativeSkewPair
    (∑ n ∈ Finset.range N,
        (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V *
          P.responseMinimizerDefect (dyadicResponseMass_pos n) V / (2 * ‖V‖ ^ 2)) ≤
      (N : ℝ) * ‖V‖ ^ 2 / 2 := by
  let P := D.dissipativeSkewPair
  dsimp only
  calc
    (∑ n ∈ Finset.range N,
        (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V *
          P.responseMinimizerDefect (dyadicResponseMass_pos n) V / (2 * ‖V‖ ^ 2)) ≤
        ∑ _n ∈ Finset.range N, ‖V‖ ^ 2 / 2 := by
      apply Finset.sum_le_sum
      intro n _hn
      exact D.dyadic_weighted_defectEnergy_term_le_half_norm_sq hV n
    _ = (N : ℝ) * ‖V‖ ^ 2 / 2 := by simp [nsmul_eq_mul]; ring

/-- A retained comparable-defect window controls weighted reversible-energy
squares in two independent ways.  The first bound is the exact native
energy-increment ladder; the second is the new coercive linear-window cap.
The premise is only on the listed finite range, and `θ > 0` is never proved or
specialized away. -/
theorem dyadic_sum_sq_mass_mul_dualEnergy_sq_le_of_comparable_defect
    {V : D.H} (hV : V ≠ 0) {theta : ℝ} (htheta : 0 < theta) (N : ℕ)
    (hdefect : ∀ n ∈ Finset.range N,
      theta * D.dissipativeSkewPair.hMinusEnergy (dyadicResponseMass_pos n) V ≤
        D.dissipativeSkewPair.responseMinimizerDefect (dyadicResponseMass_pos n) V) :
    let P := D.dissipativeSkewPair
    (∑ n ∈ Finset.range N,
        (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V ^ 2 /
          (2 * ‖V‖ ^ 2)) ≤
        4 * (P.dualEnergyAtMass V (dyadicResponseMass N) - P.dualEnergyAtMass V 1) / theta ∧
      (∑ n ∈ Finset.range N,
        (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V ^ 2 /
          (2 * ‖V‖ ^ 2)) ≤
        (N : ℝ) * ‖V‖ ^ 2 / (2 * theta) := by
  let P := D.dissipativeSkewPair
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hscaled : theta * (∑ n ∈ Finset.range N,
      (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V ^ 2 /
        (2 * ‖V‖ ^ 2)) ≤
      ∑ n ∈ Finset.range N,
        (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V *
          P.responseMinimizerDefect (dyadicResponseMass_pos n) V / (2 * ‖V‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    let m : ℝ := dyadicResponseMass n
    let a : ℝ := P.hMinusEnergy (dyadicResponseMass_pos n) V
    let g : ℝ := P.responseMinimizerDefect (dyadicResponseMass_pos n) V
    have ha0 : 0 ≤ a := P.hMinusEnergy_nonneg (dyadicResponseMass_pos n) V
    have hcoef : 0 ≤ m ^ 2 / (2 * ‖V‖ ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
    have hd := hdefect n hn
    change theta * a ≤ g at hd
    have hmul := mul_le_mul_of_nonneg_left hd ha0
    change theta * (m ^ 2 * a ^ 2 / (2 * ‖V‖ ^ 2)) ≤ m ^ 2 * a * g / (2 * ‖V‖ ^ 2)
    calc
      theta * (m ^ 2 * a ^ 2 / (2 * ‖V‖ ^ 2)) =
          (m ^ 2 / (2 * ‖V‖ ^ 2)) * (a * (theta * a)) := by ring
      _ ≤ (m ^ 2 / (2 * ‖V‖ ^ 2)) * (a * g) := mul_le_mul_of_nonneg_left hmul hcoef
      _ = m ^ 2 * a * g / (2 * ‖V‖ ^ 2) := by ring
  have henergy := D.dyadic_sum_sq_mass_mul_dualEnergy_mul_defect_le hV N
  have hlinear := D.dyadic_sum_sq_mass_mul_dualEnergy_mul_defect_le_half_card_mul_norm_sq hV N
  dsimp only at henergy hlinear ⊢
  constructor
  · apply (le_div_iff₀ htheta).2
    change (∑ n ∈ Finset.range N,
      (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V ^ 2 /
        (2 * ‖V‖ ^ 2)) * theta ≤ _
    calc
      _ = theta * (∑ n ∈ Finset.range N,
          (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V ^ 2 /
            (2 * ‖V‖ ^ 2)) := by ring
      _ ≤ _ := hscaled
      _ ≤ _ := henergy
  · apply (le_div_iff₀ (mul_pos (by norm_num) htheta)).2
    calc
      (∑ n ∈ Finset.range N,
          (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V ^ 2 /
            (2 * ‖V‖ ^ 2)) * (2 * theta) =
          2 * (theta * (∑ n ∈ Finset.range N,
            (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V ^ 2 /
              (2 * ‖V‖ ^ 2))) := by ring
      _ ≤ 2 * (∑ n ∈ Finset.range N,
          (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V *
            P.responseMinimizerDefect (dyadicResponseMass_pos n) V / (2 * ‖V‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hscaled (by norm_num)
      _ ≤ 2 * ((N : ℝ) * ‖V‖ ^ 2 / 2) := mul_le_mul_of_nonneg_left hlinear (by norm_num)
      _ = (N : ℝ) * ‖V‖ ^ 2 := by ring

/-- Literal original-observable form of the comparable-defect linear-window
budget.  Open support is used only to obtain `phi 0 ≠ 0`; the proved norm
bound `‖phi 0‖ ≤ 1` affects the right side alone, while the actual squared
norm denominator and every finite-window premise remain unchanged. -/
theorem original_dyadic_sum_sq_mass_mul_dualEnergy_sq_le_linear_window_of_comparable_defect
    (D : StationaryModel) [D.π.IsOpenPosMeasure] {theta : ℝ} (htheta : 0 < theta) (N : ℕ)
    (hdefect : ∀ n ∈ Finset.range N,
      theta * D.dissipativeSkewPair.hMinusEnergy (dyadicResponseMass_pos n) (D.phi 0) ≤
        D.dissipativeSkewPair.responseMinimizerDefect (dyadicResponseMass_pos n) (D.phi 0)) :
    let P := D.dissipativeSkewPair
    (∑ n ∈ Finset.range N,
        (dyadicResponseMass n) ^ 2 *
          P.hMinusEnergy (dyadicResponseMass_pos n) (D.phi 0) ^ 2 /
            (2 * ‖D.phi 0‖ ^ 2)) ≤ (N : ℝ) / (2 * theta) := by
  let P := D.dissipativeSkewPair
  have hzero : D.phi 0 ≠ 0 :=
    SquareIce.Analysis.FullPlaneLocalBandSource.phi_zero_ne_zero_of_openPos D
  have hmain := D.dyadic_sum_sq_mass_mul_dualEnergy_sq_le_of_comparable_defect
    hzero htheta N hdefect
  have hnorm : ‖D.phi 0‖ ^ 2 ≤ 1 := by
    have h := norm_phi_le_one D 0
    nlinarith [norm_nonneg (D.phi 0)]
  have hden : 0 < 2 * theta := mul_pos (by norm_num) htheta
  dsimp only at hmain ⊢
  calc
    _ ≤ (N : ℝ) * ‖D.phi 0‖ ^ 2 / (2 * theta) := hmain.2
    _ ≤ (N : ℝ) * 1 / (2 * theta) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg N)) hden.le
    _ = (N : ℝ) / (2 * theta) := by ring

end SquareIce.InfiniteVolume.StationaryModel
