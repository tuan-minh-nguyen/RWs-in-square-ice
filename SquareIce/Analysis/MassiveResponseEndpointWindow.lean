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

Endpoint-sensitive remainders for the actual massive response.
-/
import SquareIce.Analysis.DyadicMassiveResponseScaledWindow

/-!
# Endpoint-sensitive massive-response windows

The Schur mass comparison is two-sided even though the nonreversible response
need not be monotone. Besides the previously used one-endpoint remainder, it
gives the sharper symmetric estimate
`|R_mu - R_lambda| ≤ (1-rho) * max R_lambda R_mu`. Keeping both endpoint
responses is useful before coercivity is invoked.

We prove this estimate at the actual full-plane response, its scaled arbitrary-
mass source and two-axis trace consequences, and the literal dyadic window
forms. No monotonicity, response limit, or small-mass logarithmic gate is
asserted.
-/

open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- The two-sided Schur comparison controls a response increment by the larger
of its two endpoint responses. This is sharper than the previously used
`(rho⁻¹ - 1) * R_lambda` remainder and does not assume monotonicity. -/
theorem abs_massiveResponse_mass_sub_le_max {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) (V : D.H) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
      (1 - rho) * max (D.massiveResponse hlambda V) (D.massiveResponse hmu V) := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  have hcmp := D.massiveResponse_mass_comparison hlambda hrho hrho1
    hmass_lower hmass_upper V
  have hRlambda : 0 ≤ D.massiveResponse hlambda V := D.massiveResponse_nonneg hlambda V
  have hRmu : 0 ≤ D.massiveResponse hmu V := D.massiveResponse_nonneg hmu V
  have hfactor : 0 ≤ 1 - rho := sub_nonneg.mpr hrho1
  have hlower_mu : rho * D.massiveResponse hlambda V ≤ D.massiveResponse hmu V := by
    calc
      rho * D.massiveResponse hlambda V ≤
          rho * (rho⁻¹ * D.massiveResponse hmu V) :=
        mul_le_mul_of_nonneg_left hcmp.2 hrho.le
      _ = D.massiveResponse hmu V := by field_simp [hrho.ne']
  have hlower_lambda : rho * D.massiveResponse hmu V ≤ D.massiveResponse hlambda V := by
    calc
      rho * D.massiveResponse hmu V ≤
          rho * (rho⁻¹ * D.massiveResponse hlambda V) :=
        mul_le_mul_of_nonneg_left hcmp.1 hrho.le
      _ = D.massiveResponse hlambda V := by field_simp [hrho.ne']
  have hupper : D.massiveResponse hmu V - D.massiveResponse hlambda V ≤
      (1 - rho) * D.massiveResponse hmu V := by
    nlinarith
  have hlower : D.massiveResponse hlambda V - D.massiveResponse hmu V ≤
      (1 - rho) * D.massiveResponse hlambda V := by
    nlinarith
  have hupper_max := mul_le_mul_of_nonneg_left
    (le_max_right (D.massiveResponse hlambda V) (D.massiveResponse hmu V)) hfactor
  have hlower_max := mul_le_mul_of_nonneg_left
    (le_max_left (D.massiveResponse hlambda V) (D.massiveResponse hmu V)) hfactor
  dsimp only at hcmp ⊢
  rw [abs_le]
  constructor <;> nlinarith

/-- The new endpoint-maximum remainder is dominated by the older one-endpoint
Schur remainder. Thus no strength is lost when both responses are retained. -/
theorem one_sub_mul_max_massiveResponse_le_mass_sub_bound {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) (V : D.H) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    (1 - rho) * max (D.massiveResponse hlambda V) (D.massiveResponse hmu V) ≤
      (rho⁻¹ - 1) * D.massiveResponse hlambda V := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  have hcmp := D.massiveResponse_mass_comparison hlambda hrho hrho1
    hmass_lower hmass_upper V
  have hRlambda : 0 ≤ D.massiveResponse hlambda V := D.massiveResponse_nonneg hlambda V
  have hi : 1 ≤ rho⁻¹ := (one_le_inv₀ hrho).2 hrho1
  have hcoarse : D.massiveResponse hlambda V ≤
      rho⁻¹ * D.massiveResponse hlambda V := by
    nlinarith [mul_le_mul_of_nonneg_right hi hRlambda]
  have hmax : max (D.massiveResponse hlambda V) (D.massiveResponse hmu V) ≤
      rho⁻¹ * D.massiveResponse hlambda V := max_le hcoarse hcmp.1
  have hfactor : 0 ≤ 1 - rho := sub_nonneg.mpr hrho1
  dsimp only at hcmp ⊢
  calc
    (1 - rho) * max (D.massiveResponse hlambda V) (D.massiveResponse hmu V) ≤
        (1 - rho) * (rho⁻¹ * D.massiveResponse hlambda V) :=
      mul_le_mul_of_nonneg_left hmax hfactor
    _ = (rho⁻¹ - 1) * D.massiveResponse hlambda V := by
      field_simp [hrho.ne']

/-- Mass-squared scaled form of the endpoint-sensitive remainder at arbitrary
bounded-ratio masses. -/
theorem massSq_abs_massiveResponse_mass_sub_le_max {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) (V : D.H) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    mu ^ 2 * |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
      mu ^ 2 * ((1 - rho) *
        max (D.massiveResponse hlambda V) (D.massiveResponse hmu V)) := by
  have h := D.abs_massiveResponse_mass_sub_le_max hlambda hrho hrho1
    hmass_lower hmass_upper V
  dsimp only at h ⊢
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- Arbitrary-mass coercive consequence of the endpoint-max estimate. This is
not restricted to the dyadic ladder: only `rho * lambda ≤ mu ≤ lambda` is
needed. -/
theorem massSq_abs_massiveResponse_mass_sub_le_of_bounded_ratio {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) (V : D.H) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    mu ^ 2 * |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
      2 * mu * (1 - rho) * ‖V‖ ^ 2 := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  have habs := D.massSq_abs_massiveResponse_mass_sub_le_max hlambda hrho hrho1
    hmass_lower hmass_upper V
  have hfactor : 0 ≤ 1 - rho := sub_nonneg.mpr hrho1
  have hcMu := D.massiveResponse_le_inv_mass hmu V
  have hcLambda := D.massiveResponse_le_inv_mass hlambda V
  have hinv : lambda⁻¹ ≤ mu⁻¹ := inv_anti₀ hmu hmass_upper
  have hcLambda' : D.massiveResponse hlambda V ≤ 2 * mu⁻¹ * ‖V‖ ^ 2 := by
    calc
      D.massiveResponse hlambda V ≤ 2 * lambda⁻¹ * ‖V‖ ^ 2 := hcLambda
      _ ≤ 2 * mu⁻¹ * ‖V‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv (by norm_num)) (sq_nonneg _)
  have hmax : max (D.massiveResponse hlambda V) (D.massiveResponse hmu V) ≤
      2 * mu⁻¹ * ‖V‖ ^ 2 := max_le hcLambda' hcMu
  dsimp only at habs ⊢
  calc
    mu ^ 2 * |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
        mu ^ 2 * ((1 - rho) *
          max (D.massiveResponse hlambda V) (D.massiveResponse hmu V)) := habs
    _ ≤ mu ^ 2 * ((1 - rho) * (2 * mu⁻¹ * ‖V‖ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmax hfactor) (sq_nonneg _)
    _ = 2 * mu * (1 - rho) * ‖V‖ ^ 2 := by
      field_simp [hmu.ne']

/-- Literal dyadic window with both endpoint responses retained. -/
theorem dyadic_massSq_abs_massiveResponse_window_sub_le_max
    (V : D.H) (N k : ℕ) :
    (dyadicResponseMass (N + k)) ^ 2 *
        |D.massiveResponse (dyadicResponseMass_pos (N + k)) V -
          D.massiveResponse (dyadicResponseMass_pos N) V| ≤
      (dyadicResponseMass (N + k)) ^ 2 * ((1 - (1 / 2 : ℝ) ^ k) *
        max (D.massiveResponse (dyadicResponseMass_pos N) V)
          (D.massiveResponse (dyadicResponseMass_pos (N + k)) V)) := by
  let r : ℝ := (1 / 2 : ℝ) ^ k
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 :=
    pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hmass : dyadicResponseMass (N + k) = r * dyadicResponseMass N := by
    simp only [r, dyadicResponseMass, pow_add]
    ring
  have hupper : dyadicResponseMass (N + k) ≤ dyadicResponseMass N := by
    rw [hmass]
    nlinarith [dyadicResponseMass_pos N]
  have h := D.massSq_abs_massiveResponse_mass_sub_le_max
    (dyadicResponseMass_pos N) hr hr1 hmass.ge hupper V
  dsimp only at h ⊢
  exact h

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The two-axis arbitrary-mass endpoint estimate. The free term cancels, but
both anisotropic source responses and both maxima remain separate. -/
theorem massSq_abs_massiveResponseTrace_mass_sub_le_max
    (D : StationaryModel) {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    mu ^ 2 * |massiveResponseTrace D hmu - massiveResponseTrace D hlambda| ≤
      mu ^ 2 * ((1 - rho) *
        (max (D.massiveResponse hlambda (D.phi 0)) (D.massiveResponse hmu (D.phi 0)) +
         max (D.massiveResponse hlambda (D.phi 1)) (D.massiveResponse hmu (D.phi 1)))) := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  let R0 := D.massiveResponse hlambda (D.phi 0)
  let R1 := D.massiveResponse hlambda (D.phi 1)
  let S0 := D.massiveResponse hmu (D.phi 0)
  let S1 := D.massiveResponse hmu (D.phi 1)
  have h0 := D.massSq_abs_massiveResponse_mass_sub_le_max hlambda hrho hrho1
    hmass_lower hmass_upper (D.phi 0)
  have h1 := D.massSq_abs_massiveResponse_mass_sub_le_max hlambda hrho hrho1
    hmass_lower hmass_upper (D.phi 1)
  dsimp only at h0 h1 ⊢
  simp only [massiveResponseTrace, Fin.sum_univ_two]
  change mu ^ 2 * |(2 + (S0 + S1)) - (2 + (R0 + R1))| ≤
    mu ^ 2 * ((1 - rho) * (max R0 S0 + max R1 S1))
  rw [show (2 + (S0 + S1)) - (2 + (R0 + R1)) = (S0 - R0) + (S1 - R1) by ring]
  calc
    mu ^ 2 * |(S0 - R0) + (S1 - R1)| ≤
        mu ^ 2 * (|S0 - R0| + |S1 - R1|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ = mu ^ 2 * |S0 - R0| + mu ^ 2 * |S1 - R1| := by ring
    _ ≤ mu ^ 2 * ((1 - rho) * max R0 S0) +
        mu ^ 2 * ((1 - rho) * max R1 S1) := add_le_add h0 h1
    _ = mu ^ 2 * ((1 - rho) * (max R0 S0 + max R1 S1)) := by ring

/-- Anisotropic coercive trace bound at arbitrary bounded-ratio masses. The
separate physical source norms are retained instead of immediately replacing
both axes by one. -/
theorem massSq_abs_massiveResponseTrace_mass_sub_le_of_bounded_ratio
    (D : StationaryModel) {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    mu ^ 2 * |massiveResponseTrace D hmu - massiveResponseTrace D hlambda| ≤
      2 * mu * (1 - rho) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  let R0 := D.massiveResponse hlambda (D.phi 0)
  let R1 := D.massiveResponse hlambda (D.phi 1)
  let S0 := D.massiveResponse hmu (D.phi 0)
  let S1 := D.massiveResponse hmu (D.phi 1)
  have h0 := D.massSq_abs_massiveResponse_mass_sub_le_of_bounded_ratio
    hlambda hrho hrho1 hmass_lower hmass_upper (D.phi 0)
  have h1 := D.massSq_abs_massiveResponse_mass_sub_le_of_bounded_ratio
    hlambda hrho hrho1 hmass_lower hmass_upper (D.phi 1)
  dsimp only at h0 h1 ⊢
  simp only [massiveResponseTrace, Fin.sum_univ_two]
  change mu ^ 2 * |(2 + (S0 + S1)) - (2 + (R0 + R1))| ≤ _
  rw [show (2 + (S0 + S1)) - (2 + (R0 + R1)) = (S0 - R0) + (S1 - R1) by ring]
  calc
    mu ^ 2 * |(S0 - R0) + (S1 - R1)| ≤
        mu ^ 2 * (|S0 - R0| + |S1 - R1|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ = mu ^ 2 * |S0 - R0| + mu ^ 2 * |S1 - R1| := by ring
    _ ≤ 2 * mu * (1 - rho) * ‖D.phi 0‖ ^ 2 +
        2 * mu * (1 - rho) * ‖D.phi 1‖ ^ 2 := add_le_add h0 h1
    _ = 2 * mu * (1 - rho) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by ring

/-- Literal two-axis dyadic window with both endpoint responses and both
physical sources retained. -/
theorem dyadic_massSq_abs_massiveResponseTrace_window_sub_le_max
    (D : StationaryModel) (N k : ℕ) :
    (dyadicResponseMass (N + k)) ^ 2 *
        |massiveResponseTrace D (dyadicResponseMass_pos (N + k)) -
          massiveResponseTrace D (dyadicResponseMass_pos N)| ≤
      (dyadicResponseMass (N + k)) ^ 2 * ((1 - (1 / 2 : ℝ) ^ k) *
        (max (D.massiveResponse (dyadicResponseMass_pos N) (D.phi 0))
          (D.massiveResponse (dyadicResponseMass_pos (N + k)) (D.phi 0)) +
         max (D.massiveResponse (dyadicResponseMass_pos N) (D.phi 1))
          (D.massiveResponse (dyadicResponseMass_pos (N + k)) (D.phi 1)))) := by
  let r : ℝ := (1 / 2 : ℝ) ^ k
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 :=
    pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hmass : dyadicResponseMass (N + k) = r * dyadicResponseMass N := by
    simp only [r, dyadicResponseMass, pow_add]
    ring
  have hupper : dyadicResponseMass (N + k) ≤ dyadicResponseMass N := by
    rw [hmass]
    nlinarith [dyadicResponseMass_pos N]
  have h := massSq_abs_massiveResponseTrace_mass_sub_le_max D
    (dyadicResponseMass_pos N) hr hr1 hmass.ge hupper
  dsimp only at h ⊢
  exact h

end SquareIce.FullPlaneWalk
