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

Quantitative adjacent-mass remainders and a summable dyadic response budget.
-/
import SquareIce.Analysis.ActualSmallMassAssembly

/-!
# Mass-squared total variation of the actual massive response

The full nonreversible response is not asserted to be monotone.  The proved
Schur mass comparison nevertheless controls the absolute increment between
any two masses of bounded ratio.  On the literal dyadic ladder this gives
`|R_(n+1)-R_n| ≤ R_n`.  Coercivity then makes the mass-squared-weighted
increments summable with an explicit `4 * ‖V‖²` budget.  The same statements
are proved for the exact two-axis Green--Kubo response trace.

This is a quantitative adjacent-mass remainder, not a small-mass logarithmic
bound, a cell asymptotic, or a proof of monotonicity.
-/

open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- Absolute response remainder between two positive masses with a bounded
ratio.  Both signs follow from the actual Schur mass comparison; monotonicity
is neither assumed nor concluded. -/
theorem abs_massiveResponse_mass_sub_le
    {rho lambda mu : ℝ} (hlambda : 0 < lambda) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hmass_lower : rho * lambda ≤ mu)
    (hmass_upper : mu ≤ lambda) (V : D.H) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
      (rho⁻¹ - 1) * D.massiveResponse hlambda V := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  have hcmp := D.massiveResponse_mass_comparison hlambda hrho hrho1
    hmass_lower hmass_upper V
  dsimp only at hcmp ⊢
  have hR : 0 ≤ D.massiveResponse hlambda V := D.massiveResponse_nonneg hlambda V
  have hfactor : 0 ≤ rho⁻¹ - 1 := by
    have hi : 1 ≤ rho⁻¹ := (one_le_inv₀ hrho).2 hrho1
    linarith
  rw [abs_le]
  constructor <;> nlinarith [hcmp.1, hcmp.2]

/-- The dyadic full-response increment is bounded by the response at the
larger mass.  This retains the exact source `V` and positive-mass proofs. -/
theorem abs_massiveResponse_dyadic_sub_le (V : D.H) (n : ℕ) :
    |D.massiveResponse (dyadicResponseMass_pos (n + 1)) V -
      D.massiveResponse (dyadicResponseMass_pos n) V| ≤
        D.massiveResponse (dyadicResponseMass_pos n) V := by
  have hm_lower : (1 / 2 : ℝ) * dyadicResponseMass n ≤
      dyadicResponseMass (n + 1) := (dyadicResponseMass_ratio n).le
  have hm_upper : dyadicResponseMass (n + 1) ≤ dyadicResponseMass n := by
    rw [← dyadicResponseMass_ratio n]
    have hm := dyadicResponseMass_pos n
    linarith
  have h := D.abs_massiveResponse_mass_sub_le (dyadicResponseMass_pos n)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hm_lower hm_upper V
  dsimp only at h
  norm_num at h
  exact h

/-- Pointwise geometric majorant for the mass-squared absolute response
remainder.  The mass factor is not hidden in a constant. -/
theorem dyadic_massSq_abs_massiveResponse_sub_le (V : D.H) (n : ℕ) :
    (dyadicResponseMass n) ^ 2 *
        |D.massiveResponse (dyadicResponseMass_pos (n + 1)) V -
          D.massiveResponse (dyadicResponseMass_pos n) V| ≤
      2 * dyadicResponseMass n * ‖V‖ ^ 2 := by
  have hm := dyadicResponseMass_pos n
  have habs := D.abs_massiveResponse_dyadic_sub_le V n
  have hcoarse := D.massiveResponse_le_inv_mass (dyadicResponseMass_pos n) V
  calc
    (dyadicResponseMass n) ^ 2 *
        |D.massiveResponse (dyadicResponseMass_pos (n + 1)) V -
          D.massiveResponse (dyadicResponseMass_pos n) V| ≤
      (dyadicResponseMass n) ^ 2 *
        D.massiveResponse (dyadicResponseMass_pos n) V :=
      mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    _ ≤ (dyadicResponseMass n) ^ 2 *
        (2 * (dyadicResponseMass n)⁻¹ * ‖V‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcoarse (sq_nonneg _)
    _ = 2 * dyadicResponseMass n * ‖V‖ ^ 2 := by
      field_simp [hm.ne']

/-- The mass-squared absolute dyadic increments of the actual nonreversible
response are summable for every stationary model and every source vector. -/
theorem summable_dyadic_massSq_abs_massiveResponse_sub (V : D.H) :
    Summable (fun n : ℕ => (dyadicResponseMass n) ^ 2 *
      |D.massiveResponse (dyadicResponseMass_pos (n + 1)) V -
        D.massiveResponse (dyadicResponseMass_pos n) V|) := by
  have hmajor : Summable (fun n : ℕ =>
      (2 * ‖V‖ ^ 2) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  apply hmajor.of_nonneg_of_le (fun n => by positivity)
  intro n
  simpa only [dyadicResponseMass, mul_assoc, mul_comm, mul_left_comm] using
    D.dyadic_massSq_abs_massiveResponse_sub_le V n

/-- Explicit totalVariation budget.  The right side is finite even when the
response itself grows as the mass tends to zero. -/
theorem tsum_dyadic_massSq_abs_massiveResponse_sub_le (V : D.H) :
    (∑' n : ℕ, (dyadicResponseMass n) ^ 2 *
      |D.massiveResponse (dyadicResponseMass_pos (n + 1)) V -
        D.massiveResponse (dyadicResponseMass_pos n) V|) ≤ 4 * ‖V‖ ^ 2 := by
  have hsum := D.summable_dyadic_massSq_abs_massiveResponse_sub V
  have hmajor : Summable (fun n : ℕ =>
      (2 * ‖V‖ ^ 2) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hpoint (n : ℕ) :
      (dyadicResponseMass n) ^ 2 *
        |D.massiveResponse (dyadicResponseMass_pos (n + 1)) V -
          D.massiveResponse (dyadicResponseMass_pos n) V| ≤
        (2 * ‖V‖ ^ 2) * (1 / 2 : ℝ) ^ n := by
    simpa only [dyadicResponseMass, mul_assoc, mul_comm, mul_left_comm] using
      D.dyadic_massSq_abs_massiveResponse_sub_le V n
  calc
    (∑' n : ℕ, (dyadicResponseMass n) ^ 2 *
      |D.massiveResponse (dyadicResponseMass_pos (n + 1)) V -
        D.massiveResponse (dyadicResponseMass_pos n) V|) ≤
        ∑' n : ℕ, (2 * ‖V‖ ^ 2) * (1 / 2 : ℝ) ^ n :=
      hsum.tsum_le_tsum hpoint hmajor
    _ = 4 * ‖V‖ ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      norm_num
      ring

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Two-axis pointwise majorant.  The additive `2` in the Green--Kubo trace
cancels exactly; no response monotonicity or axis isotropy is used. -/
theorem dyadic_massSq_abs_massiveResponseTrace_sub_le
    (D : StationaryModel) (n : ℕ) :
    (dyadicResponseMass n) ^ 2 *
        |massiveResponseTrace D (dyadicResponseMass_pos (n + 1)) -
          massiveResponseTrace D (dyadicResponseMass_pos n)| ≤
      4 * dyadicResponseMass n := by
  let R0 := D.massiveResponse (dyadicResponseMass_pos n) (D.phi 0)
  let R1 := D.massiveResponse (dyadicResponseMass_pos n) (D.phi 1)
  let S0 := D.massiveResponse (dyadicResponseMass_pos (n + 1)) (D.phi 0)
  let S1 := D.massiveResponse (dyadicResponseMass_pos (n + 1)) (D.phi 1)
  have h0 := D.dyadic_massSq_abs_massiveResponse_sub_le (D.phi 0) n
  have h1 := D.dyadic_massSq_abs_massiveResponse_sub_le (D.phi 1) n
  have hm := dyadicResponseMass_pos n
  have hn0 : 2 * dyadicResponseMass n * ‖D.phi 0‖ ^ 2 ≤
      2 * dyadicResponseMass n := by
    have hs : ‖D.phi 0‖ ^ 2 ≤ 1 := by
      have h := norm_phi_le_one D 0
      nlinarith [norm_nonneg (D.phi 0)]
    nlinarith [sq_nonneg ‖D.phi 0‖]
  have hn1 : 2 * dyadicResponseMass n * ‖D.phi 1‖ ^ 2 ≤
      2 * dyadicResponseMass n := by
    have hs : ‖D.phi 1‖ ^ 2 ≤ 1 := by
      have h := norm_phi_le_one D 1
      nlinarith [norm_nonneg (D.phi 1)]
    nlinarith [sq_nonneg ‖D.phi 1‖]
  simp only [massiveResponseTrace, Fin.sum_univ_two]
  change (dyadicResponseMass n) ^ 2 * |(2 + (S0 + S1)) - (2 + (R0 + R1))| ≤ _
  rw [show (2 + (S0 + S1)) - (2 + (R0 + R1)) = (S0 - R0) + (S1 - R1) by ring]
  calc
    (dyadicResponseMass n) ^ 2 * |(S0 - R0) + (S1 - R1)| ≤
        (dyadicResponseMass n) ^ 2 * (|S0 - R0| + |S1 - R1|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ = (dyadicResponseMass n) ^ 2 * |S0 - R0| +
        (dyadicResponseMass n) ^ 2 * |S1 - R1| := by ring
    _ ≤ 2 * dyadicResponseMass n * ‖D.phi 0‖ ^ 2 +
        2 * dyadicResponseMass n * ‖D.phi 1‖ ^ 2 := add_le_add h0 h1
    _ ≤ 2 * dyadicResponseMass n + 2 * dyadicResponseMass n := add_le_add hn0 hn1
    _ = 4 * dyadicResponseMass n := by ring

/-- Summability of the exact response-trace increments with their explicit
mass-squared scale. -/
theorem summable_dyadic_massSq_abs_massiveResponseTrace_sub
    (D : StationaryModel) :
    Summable (fun n : ℕ => (dyadicResponseMass n) ^ 2 *
      |massiveResponseTrace D (dyadicResponseMass_pos (n + 1)) -
        massiveResponseTrace D (dyadicResponseMass_pos n)|) := by
  have hmajor : Summable (fun n : ℕ => 4 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  apply hmajor.of_nonneg_of_le (fun n => by positivity)
  intro n
  simpa only [dyadicResponseMass] using dyadic_massSq_abs_massiveResponseTrace_sub_le D n

/-- The complete two-axis weighted total variation is at most eight. -/
theorem tsum_dyadic_massSq_abs_massiveResponseTrace_sub_le
    (D : StationaryModel) :
    (∑' n : ℕ, (dyadicResponseMass n) ^ 2 *
      |massiveResponseTrace D (dyadicResponseMass_pos (n + 1)) -
        massiveResponseTrace D (dyadicResponseMass_pos n)|) ≤ 8 := by
  have hsum := summable_dyadic_massSq_abs_massiveResponseTrace_sub D
  have hmajor : Summable (fun n : ℕ => 4 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hpoint (n : ℕ) :
      (dyadicResponseMass n) ^ 2 *
        |massiveResponseTrace D (dyadicResponseMass_pos (n + 1)) -
          massiveResponseTrace D (dyadicResponseMass_pos n)| ≤
        4 * (1 / 2 : ℝ) ^ n := by
    simpa only [dyadicResponseMass] using dyadic_massSq_abs_massiveResponseTrace_sub_le D n
  calc
    (∑' n : ℕ, (dyadicResponseMass n) ^ 2 *
      |massiveResponseTrace D (dyadicResponseMass_pos (n + 1)) -
        massiveResponseTrace D (dyadicResponseMass_pos n)|) ≤
        ∑' n : ℕ, 4 * (1 / 2 : ℝ) ^ n :=
      hsum.tsum_le_tsum hpoint hmajor
    _ = 8 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      norm_num

end SquareIce.FullPlaneWalk
