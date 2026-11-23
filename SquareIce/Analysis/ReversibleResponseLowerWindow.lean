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

Quantitative full-minimizer skew floor for the nonreversible response defect.
-/
import SquareIce.Analysis.ReversibleResponseDefect

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The symmetric resolvent has the explicit bounded-operator norm control
`‖H_λ x‖ ≤ (λ + ‖S‖) ‖x‖` for positive `λ`. -/
theorem norm_H_apply_le_add_opNorm {lambda : ℝ} (hlambda : 0 < lambda) (x : E) :
    ‖P.H lambda x‖ ≤ (lambda + ‖P.S‖) * ‖x‖ := by
  calc
    ‖P.H lambda x‖ = ‖(lambda : ℂ) • x - P.S x‖ := rfl
    _ ≤ ‖(lambda : ℂ) • x‖ + ‖P.S x‖ := norm_sub_le _ _
    _ ≤ lambda * ‖x‖ + ‖P.S‖ * ‖x‖ := by
      apply add_le_add
      · simp [norm_smul, abs_of_pos hlambda]
      · exact P.S.le_opNorm x
    _ = (lambda + ‖P.S‖) * ‖x‖ := by ring

/-- **Quantitative full-minimizer skew floor.**  Coercivity and the exact
resolvent equation for the minimizer gap give a positive defect scale whenever
the skew field at the full minimizer is nonzero.  The denominator is the norm
of the literal symmetric part; no spectral window or amplitude hypothesis is
used. -/
theorem mass_mul_norm_skew_fullMinimizer_sq_div_add_opNorm_sq_le_defect
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    lambda * ‖P.A ((P.minusEquiv hlambda).symm V)‖ ^ 2 /
        (lambda + ‖P.S‖) ^ 2 ≤ P.responseMinimizerDefect hlambda V := by
  let x : E := (P.minusEquiv hlambda).symm V
  let y : E := (P.hEquiv hlambda).symm V
  let d : E := x - y
  let B : ℝ := lambda + ‖P.S‖
  have hB : 0 < B := add_pos_of_pos_of_nonneg hlambda (norm_nonneg _)
  have hd : P.H lambda d = P.A x := P.H_full_sub_reversibleMinimizer hlambda V
  have hnorm : ‖P.A x‖ ≤ B * ‖d‖ := by
    rw [← hd]
    exact P.norm_H_apply_le_add_opNorm hlambda d
  have hsq : ‖P.A x‖ ^ 2 ≤ (B * ‖d‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).2 hnorm
  have hcoercive : lambda * ‖d‖ ^ 2 ≤ P.responseMinimizerDefect hlambda V := by
    exact P.hEnergy_lower lambda d
  apply (div_le_iff₀ (sq_pos_of_pos hB)).2
  change lambda * ‖P.A x‖ ^ 2 ≤ P.responseMinimizerDefect hlambda V * B ^ 2
  calc
    lambda * ‖P.A x‖ ^ 2 ≤ lambda * (B * ‖d‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hlambda.le
    _ = B ^ 2 * (lambda * ‖d‖ ^ 2) := by ring
    _ ≤ B ^ 2 * P.responseMinimizerDefect hlambda V :=
      mul_le_mul_of_nonneg_left hcoercive (sq_nonneg B)
    _ = P.responseMinimizerDefect hlambda V * B ^ 2 := by ring

/-- Strict positivity of the exact defect from nonvanishing of the skew field
at the full (not reversible) resolvent minimizer. -/
theorem responseMinimizerDefect_pos_of_skew_fullMinimizer_ne_zero
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E)
    (hskew : P.A ((P.minusEquiv hlambda).symm V) ≠ 0) :
    0 < P.responseMinimizerDefect hlambda V := by
  have hB : 0 < lambda + ‖P.S‖ := add_pos_of_pos_of_nonneg hlambda (norm_nonneg _)
  have hnorm : 0 < ‖P.A ((P.minusEquiv hlambda).symm V)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hskew)
  exact (div_pos (mul_pos hlambda hnorm) (sq_pos_of_pos hB)).trans_le
    (P.mass_mul_norm_skew_fullMinimizer_sq_div_add_opNorm_sq_le_defect hlambda V)

/-- The full-minimizer skew field gives an exact strict/nonstrict dichotomy
for the response defect. -/
theorem responseMinimizerDefect_pos_iff_skew_fullMinimizer_ne_zero
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    0 < P.responseMinimizerDefect hlambda V ↔
      P.A ((P.minusEquiv hlambda).symm V) ≠ 0 := by
  constructor
  · intro hpos hzero
    have hdefzero : P.responseMinimizerDefect hlambda V = 0 := by
      rw [P.responseMinimizerDefect_eq_hMinusEnergy_skew hlambda]
      simp [hMinusEnergy, hzero]
    linarith
  · exact P.responseMinimizerDefect_pos_of_skew_fullMinimizer_ne_zero hlambda V

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk

noncomputable section

variable (D : StationaryModel)

/-- Physical response consequence of the full-minimizer skew floor.  The
literal massive response, with its existing factor-two normalization, is
separated from twice the reversible dual energy by at least twice the explicit
floor. -/
theorem massiveResponse_add_two_skew_floor_le_two_dualEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.massiveResponse hlambda V +
        2 * (lambda * ‖D.dissipativeSkewPair.A
          ((D.dissipativeSkewPair.minusEquiv hlambda).symm V)‖ ^ 2 /
            (lambda + ‖D.dissipativeSkewPair.S‖) ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  let P := D.dissipativeSkewPair
  have hfloor := P.mass_mul_norm_skew_fullMinimizer_sq_div_add_opNorm_sq_le_defect
    hlambda V
  have hid := D.two_hMinusEnergy_sub_massiveResponse_eq_two_responseMinimizerDefect
    hlambda V
  change lambda * ‖P.A ((P.minusEquiv hlambda).symm V)‖ ^ 2 /
    (lambda + ‖P.S‖) ^ 2 ≤ P.responseMinimizerDefect hlambda V at hfloor
  change 2 * P.hMinusEnergy hlambda V - D.massiveResponse hlambda V =
    2 * P.responseMinimizerDefect hlambda V at hid
  change D.massiveResponse hlambda V +
      2 * (lambda * ‖P.A ((P.minusEquiv hlambda).symm V)‖ ^ 2 /
        (lambda + ‖P.S‖) ^ 2) ≤ 2 * P.hMinusEnergy hlambda V
  linarith

/-- **Positive lower response-amplitude window.**  The lower bound is computed
from the skew field at the actual full minimizer and the symmetric operator
norm.  It is not an arbitrary spectral-window premise and vanishes exactly
with that full-minimizer skew field. -/
theorem sq_mass_mul_skew_fullMinimizer_norm_sq_div_le_responseAmplitude
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0) :
    lambda ^ 2 * ‖D.dissipativeSkewPair.A
          ((D.dissipativeSkewPair.minusEquiv hlambda).symm V)‖ ^ 2 /
        ((lambda + ‖D.dissipativeSkewPair.S‖) ^ 2 * ‖V‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  let B : ℝ := lambda + ‖P.S‖
  have hB : 0 < B := add_pos_of_pos_of_nonneg hlambda (norm_nonneg _)
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hfloor := P.mass_mul_norm_skew_fullMinimizer_sq_div_add_opNorm_sq_le_defect
    hlambda V
  have hamplitude := D.mass_mul_defect_div_norm_sq_le_dualEnergy_responseAmplitude
    hlambda hV
  change lambda * ‖P.A ((P.minusEquiv hlambda).symm V)‖ ^ 2 / B ^ 2 ≤
    P.responseMinimizerDefect hlambda V at hfloor
  change lambda * P.responseMinimizerDefect hlambda V / ‖V‖ ^ 2 ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1 at hamplitude
  change lambda ^ 2 * ‖P.A ((P.minusEquiv hlambda).symm V)‖ ^ 2 /
      (B ^ 2 * ‖V‖ ^ 2) ≤
    2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1
  calc
    lambda ^ 2 * ‖P.A ((P.minusEquiv hlambda).symm V)‖ ^ 2 /
        (B ^ 2 * ‖V‖ ^ 2) =
      lambda * (lambda * ‖P.A ((P.minusEquiv hlambda).symm V)‖ ^ 2 / B ^ 2) /
        ‖V‖ ^ 2 := by
          field_simp [hB.ne', hnorm.ne']
    _ ≤ lambda * P.responseMinimizerDefect hlambda V / ‖V‖ ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfloor hlambda.le) (sq_nonneg _)
    _ ≤ 2 * P.hMinusEnergy hlambda V / D.massiveResponse hlambda V - 1 := hamplitude

/-- In particular, nonzero skew at the full minimizer makes the normalized
response-ladder summand strictly positive at that mass. -/
theorem dualEnergy_responseAmplitude_pos_of_skew_fullMinimizer_ne_zero
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0)
    (hskew : D.dissipativeSkewPair.A
      ((D.dissipativeSkewPair.minusEquiv hlambda).symm V) ≠ 0) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
      D.massiveResponse hlambda V - 1 := by
  let P := D.dissipativeSkewPair
  have hg := P.responseMinimizerDefect_pos_of_skew_fullMinimizer_ne_zero hlambda V hskew
  have hR := D.massiveResponse_pos hlambda hV
  rw [D.dualEnergy_responseAmplitude_eq_two_defect_div_massiveResponse hlambda hV]
  exact div_pos (mul_pos zero_lt_two hg) hR

end

end SquareIce.InfiniteVolume.StationaryModel
