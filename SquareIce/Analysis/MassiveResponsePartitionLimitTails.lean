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

Limit-aware partial-sum errors for mixed-endpoint response partitions.
-/
import SquareIce.Analysis.MassiveResponsePartitionCauchyTails

/-!
# Limit-aware mixed-endpoint response tails

Wave 89 bounded a shifted mixed-weight absolute tail by `2 * m N * ‖V‖²`.
If the positive nonincreasing mass partition converges to `ell`, antitonicity
in fact gives the sharper budget `2 * (m N - ell) * ‖V‖²`.  The proof keeps
the mass-gap term in every finite shifted prefix and passes only its endpoint
to the limit.  We also identify the signed `tsum` minus its explicit `N`-term
partial sum with the actual shifted signed `tsum`, and bound that error by the
same limit-aware budget.  Both the source response and literal anisotropic
trace are included.

The added convergence hypothesis is substantive: a positive mass floor is
subtracted, rather than being discarded.  No unweighted response error,
response monotonicity, mass-zero continuity, or logarithmic rate is asserted.
-/

open Filter Topology
open scoped BigOperators Topology

noncomputable section

namespace SquareIce

open InfiniteVolume

private theorem limit_le_of_antitone_nat {m : ℕ → ℝ} {ell : ℝ}
    (hanti : ∀ n, m (n + 1) ≤ m n) (hlim : Tendsto m atTop (𝓝 ell)) (N : ℕ) :
    ell ≤ m N := by
  have hanti' : Antitone m := antitone_nat_of_succ_le hanti
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hanti' hn

end SquareIce

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- The signed mixed-weight `tsum` minus its first `N` terms is exactly the
actual shifted signed `tsum`.  The tail index is `N+n`, with the lower
response endpoint at `N+n+1`. -/
theorem tsum_sub_sum_massMul_massiveResponse_sub_eq_tail
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    (∑' n : ℕ, m (n + 1) * m n *
      (D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V)) -
      (∑ n ∈ Finset.range N, m (n + 1) * m n *
        (D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V)) =
      ∑' n : ℕ, m (N + n + 1) * m (N + n) *
        (D.massiveResponse (hm (N + n + 1)) V -
          D.massiveResponse (hm (N + n)) V) := by
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    (D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V)
  have hs : Summable f :=
    (D.summable_cauchySeq_tendsto_and_abs_tsum_massMul_massiveResponse_sub_le
      V m hm hanti).1
  change (∑' n, f n) - (∑ n ∈ Finset.range N, f n) = ∑' n, f (N + n)
  have hsplit := hs.sum_add_tsum_nat_add N
  simp only [Nat.add_comm] at hsplit
  rw [← hsplit]
  ring

/-- The Wave-89 shifted absolute tail budget can retain the limiting mass.
Every finite shifted prefix is at most `2 * (m N - m (N+K)) * ‖V‖²`, and
`ell ≤ m (N+K)` by antitonicity and convergence. -/
theorem summable_and_tsum_massMul_abs_massiveResponse_sub_tail_le_mass_sub_limit
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (N : ℕ) :
    Summable (fun n : ℕ => m (N + n + 1) * m (N + n) *
      |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|) ∧
    (∑' n : ℕ, m (N + n + 1) * m (N + n) *
      |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|) ≤
      2 * (m N - ell) * ‖V‖ ^ 2 := by
  let f : ℕ → ℝ := fun n => m (N + n + 1) * m (N + n) *
    |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|
  change Summable f ∧ (∑' n, f n) ≤ 2 * (m N - ell) * ‖V‖ ^ 2
  have hf : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (mul_nonneg (hm (N + n + 1)).le (hm (N + n)).le) (abs_nonneg _)
  have hshift : ∀ n, m (N + (n + 1)) ≤ m (N + n) := by
    intro n
    simpa only [Nat.add_assoc] using hanti (N + n)
  have hfin : ∀ K, ∑ n ∈ Finset.range K, f n ≤ 2 * (m N - ell) * ‖V‖ ^ 2 := by
    intro K
    have hprefix := D.sum_massMul_abs_massiveResponse_sub_le_mass_range
      V (fun n => m (N + n)) (fun n => hm (N + n)) hshift K
    have hprefix' : (∑ n ∈ Finset.range K, f n) ≤
        2 * (m N - m (N + K)) * ‖V‖ ^ 2 := by
      simpa only [f, Nat.add_zero, Nat.add_assoc] using hprefix
    calc
      (∑ n ∈ Finset.range K, f n) ≤ 2 * (m N - m (N + K)) * ‖V‖ ^ 2 := hprefix'
      _ ≤ 2 * (m N - ell) * ‖V‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hmass := SquareIce.limit_le_of_antitone_nat hanti hlim (N + K)
        linarith
  have hs : Summable f := summable_of_sum_range_le hf hfin
  exact ⟨hs, Real.tsum_le_of_sum_range_le hf hfin⟩

/-- Exact finite-index error for the signed mixed-weight source series.  The
right side subtracts the actual limiting mass `ell`, so this is strictly
stronger than the Wave-89 first-tail-mass budget whenever `0 < ell`. -/
theorem abs_tsum_sub_sum_massMul_massiveResponse_sub_le_mass_sub_limit
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (N : ℕ) :
    |(∑' n : ℕ, m (n + 1) * m n *
      (D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V)) -
      (∑ n ∈ Finset.range N, m (n + 1) * m n *
        (D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V))| ≤
      2 * (m N - ell) * ‖V‖ ^ 2 := by
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    (D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V)
  let a : ℕ → ℝ := fun n => m (N + n + 1) * m (N + n) *
    |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|
  change |(∑' n, f n) - (∑ n ∈ Finset.range N, f n)| ≤ _
  rw [D.tsum_sub_sum_massMul_massiveResponse_sub_eq_tail V m hm hanti N]
  change |∑' n, f (N + n)| ≤ _
  have htail : Summable a ∧ (∑' n, a n) ≤ 2 * (m N - ell) * ‖V‖ ^ 2 :=
    D.summable_and_tsum_massMul_abs_massiveResponse_sub_tail_le_mass_sub_limit
      V m hm hanti hlim N
  have hnorm : Summable (fun n => ‖f (N + n)‖) := by
    apply htail.1.congr
    intro n
    dsimp only [f, a]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hm (N + n + 1)) (hm (N + n)))]
  calc
    |∑' n, f (N + n)| = ‖∑' n, f (N + n)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n, ‖f (N + n)‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' n, a n := by
      apply tsum_congr
      intro n
      dsimp only [f, a]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hm (N + n + 1)) (hm (N + n)))]
    _ ≤ 2 * (m N - ell) * ‖V‖ ^ 2 := htail.2

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The literal anisotropic signed trace series has the same exact
partial-sum/shifted-tail decomposition. -/
theorem tsum_sub_sum_massMul_massiveResponseTrace_sub_eq_tail
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    (∑' n : ℕ, m (n + 1) * m n *
      (massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n))) -
      (∑ n ∈ Finset.range N, m (n + 1) * m n *
        (massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n))) =
      ∑' n : ℕ, m (N + n + 1) * m (N + n) *
        (massiveResponseTrace D (hm (N + n + 1)) -
          massiveResponseTrace D (hm (N + n))) := by
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    (massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n))
  have hs : Summable f :=
    (summable_cauchySeq_tendsto_and_abs_tsum_massMul_massiveResponseTrace_sub_le
      D m hm hanti).1
  change (∑' n, f n) - (∑ n ∈ Finset.range N, f n) = ∑' n, f (N + n)
  have hsplit := hs.sum_add_tsum_nat_add N
  simp only [Nat.add_comm] at hsplit
  rw [← hsplit]
  ring

/-- Limit-aware absolute trace-tail budget, retaining both source-axis norms
and the exact lower--upper endpoint ordering. -/
theorem summable_and_tsum_massMul_abs_massiveResponseTrace_sub_tail_le_mass_sub_limit
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (N : ℕ) :
    Summable (fun n : ℕ => m (N + n + 1) * m (N + n) *
      |massiveResponseTrace D (hm (N + n + 1)) - massiveResponseTrace D (hm (N + n))|) ∧
    (∑' n : ℕ, m (N + n + 1) * m (N + n) *
      |massiveResponseTrace D (hm (N + n + 1)) - massiveResponseTrace D (hm (N + n))|) ≤
      2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  let f : ℕ → ℝ := fun n => m (N + n + 1) * m (N + n) *
    |massiveResponseTrace D (hm (N + n + 1)) - massiveResponseTrace D (hm (N + n))|
  change Summable f ∧ (∑' n, f n) ≤ _
  have hf : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (mul_nonneg (hm (N + n + 1)).le (hm (N + n)).le) (abs_nonneg _)
  have hshift : ∀ n, m (N + (n + 1)) ≤ m (N + n) := by
    intro n
    simpa only [Nat.add_assoc] using hanti (N + n)
  have hfin : ∀ K, ∑ n ∈ Finset.range K, f n ≤
      2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
    intro K
    have hprefix := sum_massMul_abs_massiveResponseTrace_sub_le_mass_range
      D (fun n => m (N + n)) (fun n => hm (N + n)) hshift K
    have hprefix' : (∑ n ∈ Finset.range K, f n) ≤
        2 * (m N - m (N + K)) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
      simpa only [f, Nat.add_zero, Nat.add_assoc] using hprefix
    calc
      (∑ n ∈ Finset.range K, f n) ≤
          2 * (m N - m (N + K)) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := hprefix'
      _ ≤ 2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hmass := SquareIce.limit_le_of_antitone_nat hanti hlim (N + K)
        linarith
  have hs : Summable f := summable_of_sum_range_le hf hfin
  exact ⟨hs, Real.tsum_le_of_sum_range_le hf hfin⟩

/-- Exact finite-index error for the literal anisotropic signed trace series,
with its actual `tsum` and the limiting mass retained in the budget. -/
theorem abs_tsum_sub_sum_massMul_massiveResponseTrace_sub_le_mass_sub_limit
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (N : ℕ) :
    |(∑' n : ℕ, m (n + 1) * m n *
      (massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n))) -
      (∑ n ∈ Finset.range N, m (n + 1) * m n *
        (massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)))| ≤
      2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    (massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n))
  let a : ℕ → ℝ := fun n => m (N + n + 1) * m (N + n) *
    |massiveResponseTrace D (hm (N + n + 1)) - massiveResponseTrace D (hm (N + n))|
  change |(∑' n, f n) - (∑ n ∈ Finset.range N, f n)| ≤ _
  rw [tsum_sub_sum_massMul_massiveResponseTrace_sub_eq_tail D m hm hanti N]
  change |∑' n, f (N + n)| ≤ _
  have htail : Summable a ∧ (∑' n, a n) ≤
      2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) :=
    summable_and_tsum_massMul_abs_massiveResponseTrace_sub_tail_le_mass_sub_limit
      D m hm hanti hlim N
  have hnorm : Summable (fun n => ‖f (N + n)‖) := by
    apply htail.1.congr
    intro n
    dsimp only [f, a]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hm (N + n + 1)) (hm (N + n)))]
  calc
    |∑' n, f (N + n)| = ‖∑' n, f (N + n)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n, ‖f (N + n)‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' n, a n := by
      apply tsum_congr
      intro n
      dsimp only [f, a]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hm (N + n + 1)) (hm (N + n)))]
    _ ≤ 2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := htail.2

end SquareIce.FullPlaneWalk
