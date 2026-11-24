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

Full nonreversible response increments with their exact minimizer defects.
-/
import SquareIce.Analysis.ReversibleSmallMassCurvature
import SquareIce.Analysis.ReversibleResponseDefect

/-!
# Full-response small-mass defect comparisons

For `0 < μ < λ`, write `r_λ` for the full nonreversible resolvent
quadratic form, `a_λ` for the reversible dual energy, and `g_λ` for the
exact energy of the difference of their minimizers. Thus `a_λ = r_λ + g_λ`.
The reversible finite-mass identity and the Wave 70 curvature estimate give
lower increments for `r_μ` after subtracting `g_μ - g_λ`. We telescope this
comparison on the actual dyadic ladder for the original observable `phi 0`.
No monotonicity of the full response or of its defect is assumed.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

open SquareIce.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Exact two-mass increment of the full resolvent quadratic form, obtained
by subtracting the reversible energy and retaining both minimizer defects. -/
theorem resolventQuadratic_sub_eq_dualEnergy_sub_add_defect_sub
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    P.resolventQuadratic hmu V - P.resolventQuadratic hlambda V =
      (P.dualEnergyAtMass V mu - P.dualEnergyAtMass V lambda) +
        P.responseMinimizerDefect hlambda V - P.responseMinimizerDefect hmu V := by
  rw [P.dualEnergyAtMass_eq_hMinusEnergy hlambda,
    P.dualEnergyAtMass_eq_hMinusEnergy hmu]
  have hleft := P.hMinusEnergy_sub_resolventQuadratic_eq_responseMinimizerDefect hlambda V
  have hright := P.hMinusEnergy_sub_resolventQuadratic_eq_responseMinimizerDefect hmu V
  linarith

/-- Exact finite left secant of the full resolvent. The first two terms on
the right are the reversible right rectangle and its nonnegative transition
energy; the final two terms are the full-versus-reversible minimizer defects. -/
theorem resolventQuadratic_sub_eq_rightRectangle_add_transition_add_defect_sub
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (V : E) :
    P.resolventQuadratic hmu V - P.resolventQuadratic hlambda V =
      (lambda - mu) * ‖P.dualResolvent lambda V‖ ^ 2 +
        P.hEnergy mu (P.dualResolvent mu V - P.dualResolvent lambda V) +
        P.responseMinimizerDefect hlambda V - P.responseMinimizerDefect hmu V := by
  rw [P.resolventQuadratic_sub_eq_dualEnergy_sub_add_defect_sub hlambda hmu,
    P.dualEnergy_sub_eq_mass_mul_norm_sq_add_defect hlambda hmu]

/-- Quadratic lower increment for the full nonreversible resolvent, with the
new smaller-mass defect kept explicit. This is not reversible dual energy and
needs no defect-monotonicity premise. -/
theorem resolventQuadratic_add_quadratic_left_increment_add_defect_sub_le
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) {V : E} (hV : V ≠ 0) :
    P.resolventQuadratic hlambda V +
        (lambda - mu) * (P.dualEnergyAtMass V lambda ^ 2 / ‖V‖ ^ 2) +
        P.responseMinimizerDefect hlambda V - P.responseMinimizerDefect hmu V ≤
      P.resolventQuadratic hmu V := by
  have hstep := P.dualEnergyAtMass_add_quadratic_left_increment_le
    hlambda hmu hmulambda hV
  have hid := P.resolventQuadratic_sub_eq_dualEnergy_sub_add_defect_sub hlambda hmu V
  linarith

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk
open SquareIce.Analysis.FullPlaneLocalBandSource

variable (D : StationaryModel)

/-- Physical-response form of the full-resolvent quadratic lower increment.
The factor two is the exact `massiveResponse` normalization. -/
theorem massiveResponse_add_two_quadratic_left_increment_add_two_defect_sub_le
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) {V : D.H} (hV : V ≠ 0) :
    let P := D.dissipativeSkewPair
    D.massiveResponse hlambda V +
        2 * (lambda - mu) * (P.dualEnergyAtMass V lambda ^ 2 / ‖V‖ ^ 2) +
        2 * P.responseMinimizerDefect hlambda V -
        2 * P.responseMinimizerDefect hmu V ≤
      D.massiveResponse hmu V := by
  let P := D.dissipativeSkewPair
  have hstep := P.resolventQuadratic_add_quadratic_left_increment_add_defect_sub_le
    hlambda hmu hmulambda hV
  have hleft : D.massiveResponse hlambda V = 2 * P.resolventQuadratic hlambda V := by
    rw [D.massiveResponse_eq_two_schurResponse, P.resolventQuadratic_eq_schurResponse]
  have hright : D.massiveResponse hmu V = 2 * P.resolventQuadratic hmu V := by
    rw [D.massiveResponse_eq_two_schurResponse, P.resolventQuadratic_eq_schurResponse]
  dsimp only
  rw [hleft, hright]
  linarith

/-- A lower increment depending only on the square of the full response and
on the two endpoint defects. The coefficient `(lambda - mu)/2` includes the
exact factor-two response convention. -/
theorem massiveResponse_add_responseSq_left_increment_add_two_defect_sub_le
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) {V : D.H} (hV : V ≠ 0) :
    let P := D.dissipativeSkewPair
    D.massiveResponse hlambda V +
        ((lambda - mu) / 2) * (D.massiveResponse hlambda V ^ 2 / ‖V‖ ^ 2) +
        2 * P.responseMinimizerDefect hlambda V -
        2 * P.responseMinimizerDefect hmu V ≤
      D.massiveResponse hmu V := by
  let P := D.dissipativeSkewPair
  let R : ℝ := D.massiveResponse hlambda V
  let r : ℝ := P.resolventQuadratic hlambda V
  let a : ℝ := P.dualEnergyAtMass V lambda
  have hR : D.massiveResponse hlambda V = 2 * r := by
    change D.massiveResponse hlambda V = 2 * P.resolventQuadratic hlambda V
    rw [D.massiveResponse_eq_two_schurResponse, P.resolventQuadratic_eq_schurResponse]
  have hr : 0 ≤ r := P.resolventQuadratic_nonneg hlambda V
  have ha : 0 ≤ a := by
    change 0 ≤ P.dualEnergyAtMass V lambda
    rw [P.dualEnergyAtMass_eq_hMinusEnergy hlambda]
    exact P.hMinusEnergy_nonneg hlambda V
  have hra : r ≤ a := by
    have hgap := P.hMinusEnergy_sub_resolventQuadratic_eq_responseMinimizerDefect hlambda V
    rw [← P.dualEnergyAtMass_eq_hMinusEnergy hlambda] at hgap
    have hg := P.responseMinimizerDefect_nonneg hlambda V
    change r ≤ a
    linarith
  have hsquare : R ^ 2 ≤ (2 * a) ^ 2 := by
    apply (sq_le_sq₀ (D.massiveResponse_nonneg hlambda V) (mul_nonneg (by norm_num) ha)).2
    change R ≤ 2 * a
    change D.massiveResponse hlambda V ≤ 2 * a
    rw [hR]
    linarith
  have hnorm : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV)
  have hdiv : R ^ 2 / ‖V‖ ^ 2 ≤ (2 * a) ^ 2 / ‖V‖ ^ 2 :=
    div_le_div_of_nonneg_right hsquare hnorm.le
  have hdelta : 0 ≤ (lambda - mu) / 2 := div_nonneg (sub_pos.mpr hmulambda).le (by norm_num)
  have hscaled := mul_le_mul_of_nonneg_left hdiv hdelta
  have hbase := D.massiveResponse_add_two_quadratic_left_increment_add_two_defect_sub_le
    hlambda hmu hmulambda hV
  dsimp only at hbase ⊢
  change R + ((lambda - mu) / 2) * (R ^ 2 / ‖V‖ ^ 2) +
      2 * P.responseMinimizerDefect hlambda V -
      2 * P.responseMinimizerDefect hmu V ≤ D.massiveResponse hmu V
  change R +
      2 * (lambda - mu) * (a ^ 2 / ‖V‖ ^ 2) +
      2 * P.responseMinimizerDefect hlambda V -
      2 * P.responseMinimizerDefect hmu V ≤ D.massiveResponse hmu V at hbase
  have hrhs : (lambda - mu) / 2 * ((2 * a) ^ 2 / ‖V‖ ^ 2) =
      2 * (lambda - mu) * (a ^ 2 / ‖V‖ ^ 2) := by ring
  rw [hrhs] at hscaled
  linarith

/-- If the smaller-mass minimizer defect is no larger, the full response has
a quadratic lower step. The theorem does not assert that this additional
defect hypothesis holds for square ice. -/
theorem massiveResponse_add_responseSq_left_increment_le_of_defect_le
    {lambda mu : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu)
    (hmulambda : mu < lambda) {V : D.H} (hV : V ≠ 0)
    (hdefect : D.dissipativeSkewPair.responseMinimizerDefect hmu V ≤
      D.dissipativeSkewPair.responseMinimizerDefect hlambda V) :
    D.massiveResponse hlambda V +
        ((lambda - mu) / 2) * (D.massiveResponse hlambda V ^ 2 / ‖V‖ ^ 2) ≤
      D.massiveResponse hmu V := by
  have h := D.massiveResponse_add_responseSq_left_increment_add_two_defect_sub_le
    hlambda hmu hmulambda hV
  dsimp only at h
  linarith

/-- Original-`phi 0` dyadic step for the literal full response. Open support
is used only to obtain `phi 0 ≠ 0`; the norm bound `‖phi 0‖ ≤ 1` removes the
reversible-curvature denominator. -/
theorem original_dyadic_massiveResponse_step_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure] (n : ℕ) :
    let P := D.dissipativeSkewPair
    D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) +
        (dyadicResponseMass n / 4) *
          D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) ^ 2 +
        2 * P.responseMinimizerDefect (dyadicResponseMass_pos n) (D.phi 0) -
        2 * P.responseMinimizerDefect (dyadicResponseMass_pos (n + 1)) (D.phi 0) ≤
      D.massiveResponse (dyadicResponseMass_pos (n + 1)) (D.phi 0) := by
  let P := D.dissipativeSkewPair
  have hmstep : dyadicResponseMass (n + 1) < dyadicResponseMass n := by
    rw [← dyadicResponseMass_ratio n]
    have hm := dyadicResponseMass_pos n
    linarith
  have hbase := D.massiveResponse_add_responseSq_left_increment_add_two_defect_sub_le
    (dyadicResponseMass_pos n) (dyadicResponseMass_pos (n + 1)) hmstep
    (phi_zero_ne_zero_of_openPos D)
  have hv : 0 < ‖D.phi 0‖ := norm_pos_iff.mpr (phi_zero_ne_zero_of_openPos D)
  have hv1 : ‖D.phi 0‖ ≤ 1 := norm_phi_le_one D 0
  have hnormsq : ‖D.phi 0‖ ^ 2 ≤ 1 := by nlinarith
  have hRnonneg : 0 ≤ D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) ^ 2 :=
    sq_nonneg _
  have hdiv : D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) ^ 2 ≤
      D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) ^ 2 / ‖D.phi 0‖ ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hv)).2
    nlinarith
  have hm : 0 ≤ dyadicResponseMass n := (dyadicResponseMass_pos n).le
  have hscaled := mul_le_mul_of_nonneg_left hdiv (div_nonneg hm (by norm_num : (0 : ℝ) ≤ 4))
  have hdelta : (dyadicResponseMass n - dyadicResponseMass (n + 1)) / 2 =
      dyadicResponseMass n / 4 := by
    rw [← dyadicResponseMass_ratio n]
    ring
  dsimp only at hbase ⊢
  rw [hdelta] at hbase
  nlinarith

/-- The full original-response quadratic increments telescope through every
finite initial dyadic segment. Only the two endpoint minimizer defects remain;
no positive lower amplitude, divergence, or logarithmic response is assumed. -/
theorem original_dyadic_massiveResponse_sum_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure] (N : ℕ) :
    let P := D.dissipativeSkewPair
    D.massiveResponse (dyadicResponseMass_pos 0) (D.phi 0) +
        (∑ n ∈ Finset.range N, (dyadicResponseMass n / 4) *
          D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) ^ 2) +
        2 * P.responseMinimizerDefect (dyadicResponseMass_pos 0) (D.phi 0) -
        2 * P.responseMinimizerDefect (dyadicResponseMass_pos N) (D.phi 0) ≤
      D.massiveResponse (dyadicResponseMass_pos N) (D.phi 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hstep := D.original_dyadic_massiveResponse_step_of_openPos N
      rw [Finset.sum_range_succ]
      dsimp only at ih hstep ⊢
      linarith

end SquareIce.InfiniteVolume.StationaryModel
