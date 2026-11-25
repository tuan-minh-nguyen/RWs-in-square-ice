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

Cutoff tails and arbitrary dyadic windows for the actual massive response.
-/
import SquareIce.Analysis.DyadicMassiveResponseTotalVariation

/-!
# Scaled tails and windows of the massive-response ladder

The mass-squared total variation has a tail bounded by the mass at its
cutoff.  The bounded-ratio Schur comparison also controls the response
difference across an entire dyadic window, with the exact factor
`1 - (1/2)^k`.  Both statements retain the full nonreversible response and
its source vector.  Their trace forms retain the two physical source vectors
and the additive free term in `massiveResponseTrace`.

These are scaled remainder estimates.  They do not assert response
monotonicity, an unweighted summability result, or a small-mass logarithm.
-/

open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- The response total variation after cutoff `N` is summable and has budget
`4 * m_N * ‖V‖²`.  Thus the tail budget tends to zero with the dyadic mass,
rather than merely being bounded by the global budget at cutoff zero. -/
theorem summable_and_tsum_dyadic_massSq_abs_massiveResponse_sub_tail_le
    (V : D.H) (N : ℕ) :
    Summable (fun n : ℕ => (dyadicResponseMass (n + N)) ^ 2 *
      |D.massiveResponse (dyadicResponseMass_pos (n + N + 1)) V -
        D.massiveResponse (dyadicResponseMass_pos (n + N)) V|) ∧
    (∑' n : ℕ, (dyadicResponseMass (n + N)) ^ 2 *
      |D.massiveResponse (dyadicResponseMass_pos (n + N + 1)) V -
        D.massiveResponse (dyadicResponseMass_pos (n + N)) V|) ≤
      4 * dyadicResponseMass N * ‖V‖ ^ 2 := by
  let f : ℕ → ℝ := fun n => (dyadicResponseMass (n + N)) ^ 2 *
    |D.massiveResponse (dyadicResponseMass_pos (n + N + 1)) V -
      D.massiveResponse (dyadicResponseMass_pos (n + N)) V|
  let g : ℕ → ℝ := fun n =>
    (2 * dyadicResponseMass N * ‖V‖ ^ 2) * (1 / 2 : ℝ) ^ n
  have hg : Summable g :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hpoint (n : ℕ) : f n ≤ g n := by
    calc
      f n ≤ 2 * dyadicResponseMass (n + N) * ‖V‖ ^ 2 :=
        D.dyadic_massSq_abs_massiveResponse_sub_le V (n + N)
      _ = g n := by
        simp only [g, dyadicResponseMass, pow_add]
        ring
  have hf : Summable f := hg.of_nonneg_of_le (fun n => by positivity) hpoint
  refine ⟨hf, ?_⟩
  calc
    (∑' n : ℕ, (dyadicResponseMass (n + N)) ^ 2 *
      |D.massiveResponse (dyadicResponseMass_pos (n + N + 1)) V -
        D.massiveResponse (dyadicResponseMass_pos (n + N)) V|) = ∑' n, f n := rfl
    _ ≤ ∑' n, g n := hf.tsum_le_tsum hpoint hg
    _ = 4 * dyadicResponseMass N * ‖V‖ ^ 2 := by
      simp only [g, tsum_mul_left, tsum_geometric_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      ring

/-- Exact scaled defect between the responses at the endpoints of an arbitrary
length-`k` dyadic window.  The factor `1 - (1/2)^k` vanishes at length zero;
no triangle-inequality telescope or monotonicity is used. -/
theorem dyadic_massSq_abs_massiveResponse_window_sub_le
    (V : D.H) (N k : ℕ) :
    (dyadicResponseMass (N + k)) ^ 2 *
        |D.massiveResponse (dyadicResponseMass_pos (N + k)) V -
          D.massiveResponse (dyadicResponseMass_pos N) V| ≤
      2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) * ‖V‖ ^ 2 := by
  let r : ℝ := (1 / 2 : ℝ) ^ k
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hmass : dyadicResponseMass (N + k) = r * dyadicResponseMass N := by
    simp only [r, dyadicResponseMass, pow_add]
    ring
  have hupper : dyadicResponseMass (N + k) ≤ dyadicResponseMass N := by
    rw [hmass]
    nlinarith [dyadicResponseMass_pos N]
  have habs := D.abs_massiveResponse_mass_sub_le (dyadicResponseMass_pos N)
    hr hr1 hmass.ge hupper V
  have hcoarse := D.massiveResponse_le_inv_mass (dyadicResponseMass_pos N) V
  dsimp only at habs
  calc
    (dyadicResponseMass (N + k)) ^ 2 *
        |D.massiveResponse (dyadicResponseMass_pos (N + k)) V -
          D.massiveResponse (dyadicResponseMass_pos N) V| ≤
      (dyadicResponseMass (N + k)) ^ 2 * ((r⁻¹ - 1) *
        D.massiveResponse (dyadicResponseMass_pos N) V) :=
      mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    _ ≤ (dyadicResponseMass (N + k)) ^ 2 * ((r⁻¹ - 1) *
        (2 * (dyadicResponseMass N)⁻¹ * ‖V‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
      exact mul_le_mul_of_nonneg_left hcoarse (sub_nonneg.mpr hi)
    _ = 2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) * ‖V‖ ^ 2 := by
      change _ = 2 * dyadicResponseMass (N + k) * (1 - r) * ‖V‖ ^ 2
      rw [hmass]
      field_simp [hr.ne', (dyadicResponseMass_pos N).ne']

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Cutoff tail for the literal two-axis Green--Kubo response trace.  The free
additive term `2` cancels in every increment, while both physical sources are
bounded separately. -/
theorem summable_and_tsum_dyadic_massSq_abs_massiveResponseTrace_sub_tail_le
    (D : StationaryModel) (N : ℕ) :
    Summable (fun n : ℕ => (dyadicResponseMass (n + N)) ^ 2 *
      |massiveResponseTrace D (dyadicResponseMass_pos (n + N + 1)) -
        massiveResponseTrace D (dyadicResponseMass_pos (n + N))|) ∧
    (∑' n : ℕ, (dyadicResponseMass (n + N)) ^ 2 *
      |massiveResponseTrace D (dyadicResponseMass_pos (n + N + 1)) -
        massiveResponseTrace D (dyadicResponseMass_pos (n + N))|) ≤
      8 * dyadicResponseMass N := by
  let f : ℕ → ℝ := fun n => (dyadicResponseMass (n + N)) ^ 2 *
    |massiveResponseTrace D (dyadicResponseMass_pos (n + N + 1)) -
      massiveResponseTrace D (dyadicResponseMass_pos (n + N))|
  let g : ℕ → ℝ := fun n => (4 * dyadicResponseMass N) * (1 / 2 : ℝ) ^ n
  have hg : Summable g :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have hpoint (n : ℕ) : f n ≤ g n := by
    calc
      f n ≤ 4 * dyadicResponseMass (n + N) :=
        dyadic_massSq_abs_massiveResponseTrace_sub_le D (n + N)
      _ = g n := by
        simp only [g, dyadicResponseMass, pow_add]
        ring
  have hf : Summable f := hg.of_nonneg_of_le (fun n => by positivity) hpoint
  refine ⟨hf, ?_⟩
  calc
    (∑' n : ℕ, (dyadicResponseMass (n + N)) ^ 2 *
      |massiveResponseTrace D (dyadicResponseMass_pos (n + N + 1)) -
        massiveResponseTrace D (dyadicResponseMass_pos (n + N))|) = ∑' n, f n := rfl
    _ ≤ ∑' n, g n := hf.tsum_le_tsum hpoint hg
    _ = 8 * dyadicResponseMass N := by
      simp only [g, tsum_mul_left, tsum_geometric_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      ring

/-- Exact scaled trace defect over an arbitrary dyadic window.  This keeps
both anisotropic axis responses and does not replace the trace by a single
axis or an isotropic model. -/
theorem dyadic_massSq_abs_massiveResponseTrace_window_sub_le
    (D : StationaryModel) (N k : ℕ) :
    (dyadicResponseMass (N + k)) ^ 2 *
        |massiveResponseTrace D (dyadicResponseMass_pos (N + k)) -
          massiveResponseTrace D (dyadicResponseMass_pos N)| ≤
      4 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) := by
  let R0 := D.massiveResponse (dyadicResponseMass_pos N) (D.phi 0)
  let R1 := D.massiveResponse (dyadicResponseMass_pos N) (D.phi 1)
  let S0 := D.massiveResponse (dyadicResponseMass_pos (N + k)) (D.phi 0)
  let S1 := D.massiveResponse (dyadicResponseMass_pos (N + k)) (D.phi 1)
  have h0 := D.dyadic_massSq_abs_massiveResponse_window_sub_le (D.phi 0) N k
  have h1 := D.dyadic_massSq_abs_massiveResponse_window_sub_le (D.phi 1) N k
  have hr1 : (1 / 2 : ℝ) ^ k ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hfactor : 0 ≤ 2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) :=
    mul_nonneg (mul_nonneg (by norm_num) (dyadicResponseMass_pos (N + k)).le)
      (sub_nonneg.mpr hr1)
  have hn0 : 2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) *
      ‖D.phi 0‖ ^ 2 ≤ 2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) := by
    have hs : ‖D.phi 0‖ ^ 2 ≤ 1 := by
      have h := norm_phi_le_one D 0
      nlinarith [norm_nonneg (D.phi 0)]
    nlinarith
  have hn1 : 2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) *
      ‖D.phi 1‖ ^ 2 ≤ 2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) := by
    have hs : ‖D.phi 1‖ ^ 2 ≤ 1 := by
      have h := norm_phi_le_one D 1
      nlinarith [norm_nonneg (D.phi 1)]
    nlinarith
  simp only [massiveResponseTrace, Fin.sum_univ_two]
  change (dyadicResponseMass (N + k)) ^ 2 * |(2 + (S0 + S1)) - (2 + (R0 + R1))| ≤ _
  rw [show (2 + (S0 + S1)) - (2 + (R0 + R1)) = (S0 - R0) + (S1 - R1) by ring]
  calc
    (dyadicResponseMass (N + k)) ^ 2 * |(S0 - R0) + (S1 - R1)| ≤
        (dyadicResponseMass (N + k)) ^ 2 * (|S0 - R0| + |S1 - R1|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ = (dyadicResponseMass (N + k)) ^ 2 * |S0 - R0| +
        (dyadicResponseMass (N + k)) ^ 2 * |S1 - R1| := by ring
    _ ≤ 2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) * ‖D.phi 0‖ ^ 2 +
        2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) * ‖D.phi 1‖ ^ 2 :=
      add_le_add h0 h1
    _ ≤ 2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) +
        2 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) := add_le_add hn0 hn1
    _ = 4 * dyadicResponseMass (N + k) * (1 - (1 / 2 : ℝ) ^ k) := by ring

end SquareIce.FullPlaneWalk
