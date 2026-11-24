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

Quantitative upper control of the full-response minimizer defect.
-/
import SquareIce.Analysis.FullResponseSmallMassDefect
import SquareIce.Analysis.ActualDualSkewDuality
import SquareIce.Analysis.SkewRangeSourcePositiveMass

/-!
# Upper defect bounds and an explicit dyadic response budget

The sharp ice-rule lower floor for the physical response and the exact
response-gap identity give an upper bound for the full-versus-reversible
minimizer defect. Unlike the familiar lower defect windows, this bounds the
error that has to be subtracted in the Wave 71 full-response telescope. An
explicit coercive norm estimate makes the bound independent of unproved
spectral-window or defect-monotonicity assumptions.

The resulting finite dyadic estimate retains the initial defect and every
weighted response-square term. Its terminal penalty is explicit and coarse;
it supplies neither divergence nor a logarithmic small-mass asymptotic.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

variable (D : StationaryModel)

/-- The exact response-gap identity turns the sharp ice-rule response floor
into an upper bound on the minimizer defect. Here `a` is the reversible dual
energy and the response normalization is the literal factor two. -/
theorem responseMinimizerDefect_le_two_div_add_mul_hMinusEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.responseMinimizerDefect hlambda V ≤
      (2 / (lambda + 2)) *
        D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  let P := D.dissipativeSkewPair
  let a : ℝ := P.hMinusEnergy hlambda V
  let R : ℝ := D.massiveResponse hlambda V
  let g : ℝ := P.responseMinimizerDefect hlambda V
  have hR : (2 * lambda / (lambda + 2)) * a ≤ R := by
    exact ActualDualSkew.iceRule_massiveResponse_lower_floor_improved D hlambda V
  have hid : 2 * a - R = 2 * g := by
    exact D.two_hMinusEnergy_sub_massiveResponse_eq_two_responseMinimizerDefect
      hlambda V
  have hR' : 2 * (lambda / (lambda + 2)) * a ≤ R := by
    convert hR using 1
    ring_nf
  change g ≤ (2 / (lambda + 2)) * a
  calc
    g ≤ a - (lambda / (lambda + 2)) * a := by linarith
    _ = (2 / (lambda + 2)) * a := by
      have hden : lambda + 2 ≠ 0 := by linarith
      field_simp [hden]
      ring

/-- Coercivity makes the preceding defect bound wholly explicit in the mass
and the forcing norm. This is an upper defect estimate, not a claim that the
defect tends to zero along the small-mass ladder. -/
theorem responseMinimizerDefect_le_norm_sq_div_mass_mul_add
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.responseMinimizerDefect hlambda V ≤
      (2 * ‖V‖ ^ 2) / (lambda * (lambda + 2)) := by
  let P := D.dissipativeSkewPair
  have hmain := D.responseMinimizerDefect_le_two_div_add_mul_hMinusEnergy hlambda V
  have ha := P.hMinusEnergy_le_inv_mass_norm_sq hlambda V
  have hcoef : 0 ≤ 2 / (lambda + 2) := by positivity
  change P.responseMinimizerDefect hlambda V ≤ _ at hmain ⊢
  calc
    P.responseMinimizerDefect hlambda V ≤
        (2 / (lambda + 2)) * P.hMinusEnergy hlambda V := hmain
    _ ≤ (2 / (lambda + 2)) * (lambda⁻¹ * ‖V‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ha hcoef
    _ = (2 * ‖V‖ ^ 2) / (lambda * (lambda + 2)) := by
      have hden : lambda + 2 ≠ 0 := by linarith
      field_simp [hlambda.ne', hden]

/-- For nonzero forcing the full minimizer defect is strictly smaller than
the reversible dual energy. This is the strict form of the exact gap
identity; no positive lower bound for the defect is asserted. -/
theorem responseMinimizerDefect_lt_hMinusEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) {V : D.H} (hV : V ≠ 0) :
    D.dissipativeSkewPair.responseMinimizerDefect hlambda V <
      D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  let P := D.dissipativeSkewPair
  have hR : 0 < D.massiveResponse hlambda V := D.massiveResponse_pos hlambda hV
  have hid := D.two_hMinusEnergy_sub_massiveResponse_eq_two_responseMinimizerDefect
    hlambda V
  change P.responseMinimizerDefect hlambda V < P.hMinusEnergy hlambda V
  change 2 * P.hMinusEnergy hlambda V - D.massiveResponse hlambda V =
    2 * P.responseMinimizerDefect hlambda V at hid
  linarith

/-- An explicit positive response floor at every fixed positive mass. The
first factor comes from the ice-rule response estimate and the second from
coercivity and boundedness of the symmetric resolvent. -/
theorem two_mass_sq_norm_sq_div_le_massiveResponse
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    (2 * lambda ^ 2 * ‖V‖ ^ 2) /
        ((lambda + 2) * (lambda + ‖D.dissipativeSkewPair.S‖) ^ 2) ≤
      D.massiveResponse hlambda V := by
  let P := D.dissipativeSkewPair
  let B : ℝ := lambda + ‖P.S‖
  have hB : 0 < B := add_pos_of_pos_of_nonneg hlambda (norm_nonneg _)
  have hden : 0 < lambda + 2 := by linarith
  have hR := ActualDualSkew.iceRule_massiveResponse_lower_floor_improved D hlambda V
  have ha := P.mass_mul_norm_sq_div_add_opNorm_sq_le_hMinusEnergy hlambda V
  have hcoef : 0 ≤ 2 * lambda / (lambda + 2) := by positivity
  change (2 * lambda / (lambda + 2)) * P.hMinusEnergy hlambda V ≤
    D.massiveResponse hlambda V at hR
  change lambda * ‖V‖ ^ 2 / B ^ 2 ≤ P.hMinusEnergy hlambda V at ha
  calc
    (2 * lambda ^ 2 * ‖V‖ ^ 2) / ((lambda + 2) * B ^ 2) =
        (2 * lambda / (lambda + 2)) * (lambda * ‖V‖ ^ 2 / B ^ 2) := by
      field_simp [hden.ne', hB.ne']
    _ ≤ (2 * lambda / (lambda + 2)) * P.hMinusEnergy hlambda V :=
      mul_le_mul_of_nonneg_left ha hcoef
    _ ≤ D.massiveResponse hlambda V := hR

/-- The Wave 71 dyadic response-square telescope with its unknown terminal
minimizer defect replaced by an explicit mass-only penalty. The initial
defect remains present with its exact factor two. -/
theorem original_dyadic_massiveResponse_sum_add_initial_defect_le_explicit_terminal_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure] (N : ℕ) :
    let P := D.dissipativeSkewPair
    D.massiveResponse (dyadicResponseMass_pos 0) (D.phi 0) +
        (∑ n ∈ Finset.range N, (dyadicResponseMass n / 4) *
          D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) ^ 2) +
        2 * P.responseMinimizerDefect (dyadicResponseMass_pos 0) (D.phi 0) ≤
      D.massiveResponse (dyadicResponseMass_pos N) (D.phi 0) +
        4 / (dyadicResponseMass N * (dyadicResponseMass N + 2)) := by
  let P := D.dissipativeSkewPair
  let m : ℝ := dyadicResponseMass N
  have hm : 0 < m := dyadicResponseMass_pos N
  have hbase := D.original_dyadic_massiveResponse_sum_of_openPos N
  have hg := D.responseMinimizerDefect_le_norm_sq_div_mass_mul_add
    (dyadicResponseMass_pos N) (D.phi 0)
  have hnorm : ‖D.phi 0‖ ^ 2 ≤ 1 := by
    have h := norm_phi_le_one D 0
    nlinarith [norm_nonneg (D.phi 0)]
  have hden : 0 < m * (m + 2) := by positivity
  have hg' : P.responseMinimizerDefect (dyadicResponseMass_pos N) (D.phi 0) ≤
      2 / (m * (m + 2)) := by
    calc
      P.responseMinimizerDefect (dyadicResponseMass_pos N) (D.phi 0) ≤
          (2 * ‖D.phi 0‖ ^ 2) / (m * (m + 2)) := by
        exact hg
      _ ≤ (2 * 1) / (m * (m + 2)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnorm (by norm_num)) hden.le
      _ = 2 / (m * (m + 2)) := by ring
  dsimp only at hbase ⊢
  change P.responseMinimizerDefect (dyadicResponseMass_pos N) (D.phi 0) ≤ _ at hg'
  dsimp [m, P] at hg'
  calc
    _ = (D.massiveResponse (dyadicResponseMass_pos 0) (D.phi 0) +
        (∑ n ∈ Finset.range N, (dyadicResponseMass n / 4) *
          D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) ^ 2) +
        2 * D.dissipativeSkewPair.responseMinimizerDefect
          (dyadicResponseMass_pos 0) (D.phi 0) -
        2 * D.dissipativeSkewPair.responseMinimizerDefect
          (dyadicResponseMass_pos N) (D.phi 0)) +
        2 * D.dissipativeSkewPair.responseMinimizerDefect
          (dyadicResponseMass_pos N) (D.phi 0) := by ring
    _ ≤ D.massiveResponse (dyadicResponseMass_pos N) (D.phi 0) +
        2 * (2 / (dyadicResponseMass N * (dyadicResponseMass N + 2))) :=
      add_le_add hbase (mul_le_mul_of_nonneg_left hg' (by norm_num))
    _ = _ := by ring

/-- A completely explicit finite budget for the original weighted
response-square sum and initial defect, obtained by adding the standard
coercive upper bound for the terminal response. -/
theorem original_dyadic_massiveResponse_sum_add_initial_defect_le_coarse_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure] (N : ℕ) :
    let P := D.dissipativeSkewPair
    D.massiveResponse (dyadicResponseMass_pos 0) (D.phi 0) +
        (∑ n ∈ Finset.range N, (dyadicResponseMass n / 4) *
          D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0) ^ 2) +
        2 * P.responseMinimizerDefect (dyadicResponseMass_pos 0) (D.phi 0) ≤
      2 * (dyadicResponseMass N)⁻¹ +
        4 / (dyadicResponseMass N * (dyadicResponseMass N + 2)) := by
  let P := D.dissipativeSkewPair
  let m : ℝ := dyadicResponseMass N
  have hm : 0 < m := dyadicResponseMass_pos N
  have hmain :=
    D.original_dyadic_massiveResponse_sum_add_initial_defect_le_explicit_terminal_of_openPos N
  have hR := D.massiveResponse_le_inv_mass (dyadicResponseMass_pos N) (D.phi 0)
  have hnorm : ‖D.phi 0‖ ^ 2 ≤ 1 := by
    have h := norm_phi_le_one D 0
    nlinarith [norm_nonneg (D.phi 0)]
  have hR' : D.massiveResponse (dyadicResponseMass_pos N) (D.phi 0) ≤
      2 * m⁻¹ := by
    calc
      D.massiveResponse (dyadicResponseMass_pos N) (D.phi 0) ≤
          2 * m⁻¹ * ‖D.phi 0‖ ^ 2 := hR
      _ ≤ 2 * m⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 2 * m⁻¹ := by ring
  dsimp only at hmain ⊢
  dsimp [m] at hR'
  linarith

end SquareIce.InfiniteVolume.StationaryModel
