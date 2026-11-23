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

Exact nonreversible response defect and its dyadic energy consequence.
-/
import SquareIce.Analysis.ReversibleDyadicIntegralLadder

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators
open Set MeasureTheory

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Energy of the difference between the full and reversible minimizers.
This is the physical nonreversibility defect, not a one-sided error bound. -/
noncomputable def responseMinimizerDefect {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) : ℝ :=
  P.hEnergy lambda ((P.minusEquiv hlambda).symm V - (P.hEquiv hlambda).symm V)

/-- The difference of the two minimizers solves the symmetric resolvent
equation forced by the skew field at the full minimizer. -/
lemma H_full_sub_reversibleMinimizer {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) :
    P.H lambda ((P.minusEquiv hlambda).symm V - (P.hEquiv hlambda).symm V) =
      P.A ((P.minusEquiv hlambda).symm V) := by
  let x : E := (P.minusEquiv hlambda).symm V
  let y : E := (P.hEquiv hlambda).symm V
  have hx : P.H lambda x - P.A x = V := P.minus_apply_inverse hlambda V
  have hy : P.H lambda y = V := P.H_apply_inverse hlambda V
  have hx' : P.H lambda x = V + P.A x := sub_eq_iff_eq_add.mp hx
  change P.H lambda (x - y) = P.A x
  rw [map_sub, hx', hy]
  abel

/-- The minimizer-gap energy is exactly the reversible dual energy of the
skew field applied to the full resolvent solution. -/
theorem responseMinimizerDefect_eq_hMinusEnergy_skew {lambda : ℝ}
    (hlambda : 0 < lambda) (V : E) :
    P.responseMinimizerDefect hlambda V =
      P.hMinusEnergy hlambda (P.A ((P.minusEquiv hlambda).symm V)) := by
  let x : E := (P.minusEquiv hlambda).symm V
  let y : E := (P.hEquiv hlambda).symm V
  have hd : x - y = (P.hEquiv hlambda).symm (P.A x) := by
    apply (P.H_bijective hlambda).1
    rw [P.H_apply_inverse]
    exact P.H_full_sub_reversibleMinimizer hlambda V
  change P.hEnergy lambda (x - y) = P.hMinusEnergy hlambda (P.A x)
  rw [hd, P.hMinusEnergy_eq_hEnergy_inverse]

/-- **Exact response-gap identity.**  The amount by which the reversible
dual energy exceeds the full resolvent quadratic form is precisely the
nonnegative minimizer defect. -/
theorem hMinusEnergy_sub_resolventQuadratic_eq_responseMinimizerDefect
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.hMinusEnergy hlambda V - P.resolventQuadratic hlambda V =
      P.responseMinimizerDefect hlambda V := by
  let x : E := (P.minusEquiv hlambda).symm V
  let y : E := (P.hEquiv hlambda).symm V
  let d : E := x - y
  have hx : P.H lambda x - P.A x = V := P.minus_apply_inverse hlambda V
  have hd : P.H lambda d = P.A x := P.H_full_sub_reversibleMinimizer hlambda V
  have hHzero : re ⟪P.H lambda x, y - x⟫_ℂ = 0 := by
    rw [P.re_inner_H_symm]
    have hyx : P.H lambda (y - x) = -P.A x := by
      rw [show y - x = -d by dsimp [d]; abel, map_neg, hd]
    rw [hyx, inner_neg_right, map_neg, inner_re_symm, P.re_inner_A_self]
    simp
  change re ⟪V, y⟫_ℂ - re ⟪V, x⟫_ℂ = P.hEnergy lambda d
  rw [hEnergy, hd]
  calc
    re ⟪V, y⟫_ℂ - re ⟪V, x⟫_ℂ = re ⟪V, y - x⟫_ℂ := by
      rw [inner_sub_right, map_sub]
    _ = re ⟪P.H lambda x - P.A x, y - x⟫_ℂ := by rw [hx]
    _ = re ⟪P.H lambda x, y - x⟫_ℂ - re ⟪P.A x, y - x⟫_ℂ := by
      rw [inner_sub_left, map_sub]
    _ = -re ⟪P.A x, y - x⟫_ℂ := by rw [hHzero, zero_sub]
    _ = re ⟪P.A x, d⟫_ℂ := by
      change -re ⟪P.A x, y - x⟫_ℂ = re ⟪P.A x, x - y⟫_ℂ
      rw [show y - x = -(x - y) by abel]
      simp only [inner_neg_right, map_neg, neg_neg]

/-- The exact defect is nonnegative by coercivity of the symmetric form. -/
theorem responseMinimizerDefect_nonneg {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) : 0 ≤ P.responseMinimizerDefect hlambda V := by
  exact P.hEnergy_nonneg hlambda.le _

/-- Vanishing of the defect characterizes coincidence of the full and
reversible resolvent minimizers. -/
theorem responseMinimizerDefect_eq_zero_iff {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) :
    P.responseMinimizerDefect hlambda V = 0 ↔
      (P.minusEquiv hlambda).symm V = (P.hEquiv hlambda).symm V := by
  let x : E := (P.minusEquiv hlambda).symm V
  let y : E := (P.hEquiv hlambda).symm V
  change P.hEnergy lambda (x - y) = 0 ↔ x = y
  constructor
  · intro hzero
    have hle := P.hEnergy_lower lambda (x - y)
    change lambda * ‖x - y‖ ^ 2 ≤ P.hEnergy lambda (x - y) at hle
    rw [hzero] at hle
    have hnonneg : 0 ≤ lambda * ‖x - y‖ ^ 2 :=
      mul_nonneg hlambda.le (sq_nonneg _)
    have hprod : lambda * ‖x - y‖ ^ 2 = 0 := le_antisymm hle hnonneg
    have hsq : ‖x - y‖ ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hlambda.ne'
    have hnorm : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro hxy
    rw [hxy]
    simp [hEnergy]

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk

noncomputable section

variable (D : StationaryModel)

/-- The physical massive response differs from twice the reversible dual
energy by exactly twice the minimizer defect. -/
theorem two_hMinusEnergy_sub_massiveResponse_eq_two_responseMinimizerDefect
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    2 * D.dissipativeSkewPair.hMinusEnergy hlambda V - D.massiveResponse hlambda V =
      2 * D.dissipativeSkewPair.responseMinimizerDefect hlambda V := by
  let P := D.dissipativeSkewPair
  rw [D.massiveResponse_eq_two_schurResponse,
    ← P.resolventQuadratic_eq_schurResponse]
  have h := P.hMinusEnergy_sub_resolventQuadratic_eq_responseMinimizerDefect hlambda V
  linarith

/-- For nonzero forcing, the normalized response amplitude used by the dyadic
ladder is exactly the defect measured relative to the full response. -/
theorem dualEnergy_responseAmplitude_eq_two_defect_div_massiveResponse
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0) :
    2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 =
      2 * D.dissipativeSkewPair.responseMinimizerDefect hlambda V /
        D.massiveResponse hlambda V := by
  have hR : D.massiveResponse hlambda V ≠ 0 := (D.massiveResponse_pos hlambda hV).ne'
  have h := D.two_hMinusEnergy_sub_massiveResponse_eq_two_responseMinimizerDefect hlambda V
  field_simp [hR]
  linarith

/-- Every summand in the normalized response ladder is nonnegative. -/
theorem dualEnergy_responseAmplitude_nonneg {lambda : ℝ} (hlambda : 0 < lambda)
    {V : D.H} (hV : V ≠ 0) :
    0 ≤ 2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
      D.massiveResponse hlambda V - 1 := by
  rw [D.dualEnergy_responseAmplitude_eq_two_defect_div_massiveResponse hlambda hV]
  exact div_nonneg
    (mul_nonneg (by norm_num) (D.dissipativeSkewPair.responseMinimizerDefect_nonneg hlambda V))
    (D.massiveResponse_pos hlambda hV).le

/-- Coercivity converts the response-relative defect into a mass-weighted
lower bound.  This needs no spectral window or amplitude lower-bound premise. -/
theorem mass_mul_defect_div_norm_sq_le_dualEnergy_responseAmplitude
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0) :
    lambda * D.dissipativeSkewPair.responseMinimizerDefect hlambda V / ‖V‖ ^ 2 ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  let R : ℝ := D.massiveResponse hlambda V
  let g : ℝ := P.responseMinimizerDefect hlambda V
  have hR : 0 < R := D.massiveResponse_pos hlambda hV
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hg : 0 ≤ g := P.responseMinimizerDefect_nonneg hlambda V
  have hupper : R ≤ 2 * lambda⁻¹ * ‖V‖ ^ 2 := D.massiveResponse_le_inv_mass hlambda V
  rw [D.dualEnergy_responseAmplitude_eq_two_defect_div_massiveResponse hlambda hV]
  change lambda * g / ‖V‖ ^ 2 ≤ 2 * g / R
  calc
    lambda * g / ‖V‖ ^ 2 = (2 * g) / (2 * lambda⁻¹ * ‖V‖ ^ 2) := by
      field_simp [hlambda.ne', hnorm.ne']
    _ ≤ (2 * g) / R := div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) hg) hR hupper

/-- **Mass-weighted minimizer-defect lower form of the response ladder.**
The left side is a sum of genuine nonnegative full-versus-reversible
resolvent defects.  No uniform amplitude or arbitrary spectral window is
assumed. -/
theorem sum_massStep_mul_mass_mul_defect_le_four_dualEnergy_sub
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hmstep : ∀ n, m (n + 1) < m n)
    {V : D.H} (hV : V ≠ 0) (N : ℕ) :
    let P := D.dissipativeSkewPair
    (∑ n ∈ Finset.range N, (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
        (m n * P.responseMinimizerDefect (hm n) V / ‖V‖ ^ 2)) ≤
      4 * (P.dualEnergyAtMass V (m N) - P.dualEnergyAtMass V (m 0)) := by
  let P := D.dissipativeSkewPair
  have hterm (n : ℕ) :
      (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
          (m n * P.responseMinimizerDefect (hm n) V / ‖V‖ ^ 2) ≤
        (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
          (2 * P.hMinusEnergy (hm n) V / D.massiveResponse (hm n) V - 1) := by
    apply mul_le_mul_of_nonneg_left
    · exact D.mass_mul_defect_div_norm_sq_le_dualEnergy_responseAmplitude (hm n) hV
    · exact mul_nonneg (sub_pos.mpr (hmstep n)).le (P.hMinusEnergy_nonneg (hm n) V)
  change (∑ n ∈ Finset.range N, _) ≤ _
  calc
    (∑ n ∈ Finset.range N, (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
        (m n * P.responseMinimizerDefect (hm n) V / ‖V‖ ^ 2)) ≤
      ∑ n ∈ Finset.range N, (m n - m (n + 1)) * P.hMinusEnergy (hm n) V *
        (2 * P.hMinusEnergy (hm n) V / D.massiveResponse (hm n) V - 1) :=
      Finset.sum_le_sum (fun n _ => hterm n)
    _ ≤ 4 * (P.dualEnergyAtMass V (m N) - P.dualEnergyAtMass V (m 0)) :=
      D.sum_massStep_mul_dualEnergy_responseAmplitude_le_four_dualEnergy_sub
        m hm hmstep hV N

/-- Concrete dyadic form: squared masses weight the product of reversible
energy and the exact nonreversible minimizer defect. -/
theorem dyadic_sum_sq_mass_mul_dualEnergy_mul_defect_le
    {V : D.H} (hV : V ≠ 0) (N : ℕ) :
    let P := D.dissipativeSkewPair
    (∑ n ∈ Finset.range N,
        (dyadicResponseMass n) ^ 2 * P.hMinusEnergy (dyadicResponseMass_pos n) V *
          P.responseMinimizerDefect (dyadicResponseMass_pos n) V / (2 * ‖V‖ ^ 2)) ≤
      4 * (P.dualEnergyAtMass V (dyadicResponseMass N) - P.dualEnergyAtMass V 1) := by
  let P := D.dissipativeSkewPair
  have hmstep : ∀ n, dyadicResponseMass (n + 1) < dyadicResponseMass n := by
    intro n
    rw [← dyadicResponseMass_ratio n]
    have h := dyadicResponseMass_pos n
    linarith
  have h := D.sum_massStep_mul_mass_mul_defect_le_four_dualEnergy_sub
    dyadicResponseMass dyadicResponseMass_pos hmstep hV N
  dsimp only at h ⊢
  convert h using 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [← dyadicResponseMass_ratio n]
  field_simp
  ring
  norm_num [dyadicResponseMass]

end

end SquareIce.InfiniteVolume.StationaryModel
