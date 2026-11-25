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

Mixed-endpoint massive-response weights, signed-series limits and Cauchy tails.
-/
import SquareIce.Analysis.MassiveResponsePartitionVariation

/-!
# Mixed-endpoint massive-response partition tails

For `0 < μ ≤ λ`, multiplying the coercive endpoint estimate by `μ * λ`
gives the identity

`μ * λ * |R_μ - R_λ| ≤ 2 * (λ - μ) * ‖V‖²`.

The mixed lower--upper weight is at least the older lower-mass-square weight,
but does not introduce the unbounded upper/lower ratio required by an
upper-mass-square weight. The same mass-gap budget therefore telescopes over
an arbitrary positive nonincreasing partition. Beyond the finite estimate,
this file proves summability and convergence of the signed weighted increment
series, explicit shifted-tail budgets, and convergence of those tails to zero.
The literal anisotropic two-axis trace has the same six results.

There is no assertion of response monotonicity, unweighted summability,
continuity at mass zero, or a small-mass logarithmic rate.
-/

open Filter Topology
open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- The coercive endpoint estimate with the exact **mixed lower--upper**
weight. Unlike the lower-square estimate, no endpoint comparison inequality
is needed after multiplying by the weight: the scalar identity is exact. -/
theorem massMul_abs_massiveResponse_mass_sub_le_mass_gap {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hmass : mu ≤ lambda) (V : D.H) :
    mu * lambda * |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
      2 * (lambda - mu) * ‖V‖ ^ 2 := by
  have habs := D.abs_massiveResponse_mass_sub_le_of_le hlambda hmu hmass V
  have hscaled := mul_le_mul_of_nonneg_left habs (mul_nonneg hmu.le hlambda.le)
  calc
    mu * lambda * |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
        mu * lambda * (2 * mu⁻¹ * (1 - mu / lambda) * ‖V‖ ^ 2) := hscaled
    _ = 2 * (lambda - mu) * ‖V‖ ^ 2 := by
      field_simp [hmu.ne', hlambda.ne']

/-- Arbitrary-partition variation with the mixed product of each pair of
adjacent masses. Since `m (n+1) ≤ m n`, this dominates the corresponding
lower-mass-square summand term by term. -/
theorem sum_massMul_abs_massiveResponse_sub_le_mass_range
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    (∑ n ∈ Finset.range N, m (n + 1) * m n *
      |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|) ≤
      2 * (m 0 - m N) * ‖V‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := D.massMul_abs_massiveResponse_mass_sub_le_mass_gap
        (hm N) (hm (N + 1)) (hanti N) V
      linarith

/-- The full mixed-weight absolute variation is summable with the same exact
initial-mass budget, although its summands dominate the Wave-88 lower-square
summands. -/
theorem summable_and_tsum_massMul_abs_massiveResponse_sub_le
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) :
    Summable (fun n : ℕ => m (n + 1) * m n *
      |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|) ∧
    (∑' n : ℕ, m (n + 1) * m n *
      |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|) ≤
      2 * m 0 * ‖V‖ ^ 2 := by
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|
  have hf : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (mul_nonneg (hm (n + 1)).le (hm n).le) (abs_nonneg _)
  have hfin : ∀ N, ∑ n ∈ Finset.range N, f n ≤ 2 * m 0 * ‖V‖ ^ 2 := by
    intro N
    calc
      (∑ n ∈ Finset.range N, f n) ≤ 2 * (m 0 - m N) * ‖V‖ ^ 2 :=
        D.sum_massMul_abs_massiveResponse_sub_le_mass_range V m hm hanti N
      _ ≤ 2 * m 0 * ‖V‖ ^ 2 := by
        have hterm : 0 ≤ 2 * m N * ‖V‖ ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (hm N).le) (sq_nonneg _)
        linarith
  have hs : Summable f := summable_of_sum_range_le hf hfin
  exact ⟨hs, Real.tsum_le_of_sum_range_le hf hfin⟩

/-- Signed mixed-weight response increments form a convergent series. Its
natural partial sums are Cauchy and tend to the actual `tsum`; the absolute
value of that limit retains the exact initial-mass budget. -/
theorem summable_cauchySeq_tendsto_and_abs_tsum_massMul_massiveResponse_sub_le
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) :
    let f : ℕ → ℝ := fun n => m (n + 1) * m n *
      (D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V)
    Summable f ∧ CauchySeq (fun N => ∑ n ∈ Finset.range N, f n) ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) ∧
      |∑' n, f n| ≤ 2 * m 0 * ‖V‖ ^ 2 := by
  dsimp only
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    (D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V)
  have habs := D.summable_and_tsum_massMul_abs_massiveResponse_sub_le V m hm hanti
  have hnorm : Summable (fun n => ‖f n‖) := by
    have h := habs.1
    apply h.congr
    intro n
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hm (n + 1)) (hm n))]
  have hs : Summable f := hnorm.of_norm
  have ht : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) :=
    hs.hasSum.tendsto_sum_nat
  refine ⟨hs, ht.cauchySeq, ht, ?_⟩
  calc
    |∑' n, f n| = ‖∑' n, f n‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℕ, m (n + 1) * m n *
        |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V| := by
      apply tsum_congr
      intro n
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hm (n + 1)) (hm n))]
    _ ≤ 2 * m 0 * ‖V‖ ^ 2 := habs.2

/-- Every shifted absolute tail has budget determined by its first mass
`m N`. The index `N+n+1` is the lower endpoint and `N+n` the upper endpoint. -/
theorem summable_and_tsum_massMul_abs_massiveResponse_sub_tail_le
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    Summable (fun n : ℕ => m (N + n + 1) * m (N + n) *
      |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|) ∧
    (∑' n : ℕ, m (N + n + 1) * m (N + n) *
      |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|) ≤
      2 * m N * ‖V‖ ^ 2 := by
  have hshift : ∀ n, m (N + (n + 1)) ≤ m (N + n) := by
    intro n
    simpa only [Nat.add_assoc] using hanti (N + n)
  have h := D.summable_and_tsum_massMul_abs_massiveResponse_sub_le
    V (fun n => m (N + n)) (fun n => hm (N + n)) hshift
  simpa only [Nat.add_zero, Nat.add_assoc] using h

/-- The mixed-weight absolute tails themselves tend to zero. This uses no
assumption that `m N` tends to zero; it is the tail behaviour of a summable
real series. -/
theorem tendsto_tsum_massMul_abs_massiveResponse_sub_tail
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, m (N + n + 1) * m (N + n) *
      |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|)
      atTop (𝓝 0) := by
  have _hanti := hanti
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|
  change Tendsto (fun N : ℕ => ∑' n : ℕ, f (N + n)) atTop (𝓝 0)
  simpa only [Nat.add_comm] using (tendsto_sum_nat_add f)

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Mixed lower--upper endpoint weight for the literal anisotropic trace. -/
theorem massMul_abs_massiveResponseTrace_mass_sub_le_mass_gap
    (D : StationaryModel) {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hmass : mu ≤ lambda) :
    mu * lambda * |massiveResponseTrace D hmu - massiveResponseTrace D hlambda| ≤
      2 * (lambda - mu) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  let R0 := D.massiveResponse hlambda (D.phi 0)
  let R1 := D.massiveResponse hlambda (D.phi 1)
  let S0 := D.massiveResponse hmu (D.phi 0)
  let S1 := D.massiveResponse hmu (D.phi 1)
  have h0 := D.massMul_abs_massiveResponse_mass_sub_le_mass_gap
    hlambda hmu hmass (D.phi 0)
  have h1 := D.massMul_abs_massiveResponse_mass_sub_le_mass_gap
    hlambda hmu hmass (D.phi 1)
  simp only [massiveResponseTrace, Fin.sum_univ_two]
  change mu * lambda * |(2 + (S0 + S1)) - (2 + (R0 + R1))| ≤ _
  rw [show (2 + (S0 + S1)) - (2 + (R0 + R1)) = (S0 - R0) + (S1 - R1) by ring]
  calc
    mu * lambda * |(S0 - R0) + (S1 - R1)| ≤
        mu * lambda * (|S0 - R0| + |S1 - R1|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg hmu.le hlambda.le)
    _ = mu * lambda * |S0 - R0| + mu * lambda * |S1 - R1| := by ring
    _ ≤ 2 * (lambda - mu) * ‖D.phi 0‖ ^ 2 +
        2 * (lambda - mu) * ‖D.phi 1‖ ^ 2 := add_le_add h0 h1
    _ = 2 * (lambda - mu) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by ring

/-- Finite mixed-weight trace variation with both anisotropic source norms. -/
theorem sum_massMul_abs_massiveResponseTrace_sub_le_mass_range
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    (∑ n ∈ Finset.range N, m (n + 1) * m n *
      |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|) ≤
      2 * (m 0 - m N) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := massMul_abs_massiveResponseTrace_mass_sub_le_mass_gap D
        (hm N) (hm (N + 1)) (hanti N)
      linarith

/-- Full mixed-weight trace variation and its exact anisotropic budget. -/
theorem summable_and_tsum_massMul_abs_massiveResponseTrace_sub_le
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) :
    Summable (fun n : ℕ => m (n + 1) * m n *
      |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|) ∧
    (∑' n : ℕ, m (n + 1) * m n *
      |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|) ≤
      2 * m 0 * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|
  have hf : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (mul_nonneg (hm (n + 1)).le (hm n).le) (abs_nonneg _)
  have hfin : ∀ N, ∑ n ∈ Finset.range N, f n ≤
      2 * m 0 * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
    intro N
    calc
      (∑ n ∈ Finset.range N, f n) ≤
          2 * (m 0 - m N) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) :=
        sum_massMul_abs_massiveResponseTrace_sub_le_mass_range D m hm hanti N
      _ ≤ 2 * m 0 * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
        have hterm : 0 ≤ 2 * m N * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) :=
          mul_nonneg (mul_nonneg (by norm_num) (hm N).le)
            (add_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
  have hs : Summable f := summable_of_sum_range_le hf hfin
  exact ⟨hs, Real.tsum_le_of_sum_range_le hf hfin⟩

/-- Signed mixed-weight trace increments converge, with Cauchy partial sums
and the exact anisotropic bound on the absolute value of their limit. -/
theorem summable_cauchySeq_tendsto_and_abs_tsum_massMul_massiveResponseTrace_sub_le
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) :
    let f : ℕ → ℝ := fun n => m (n + 1) * m n *
      (massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n))
    Summable f ∧ CauchySeq (fun N => ∑ n ∈ Finset.range N, f n) ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) ∧
      |∑' n, f n| ≤ 2 * m 0 * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  dsimp only
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    (massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n))
  have habs := summable_and_tsum_massMul_abs_massiveResponseTrace_sub_le D m hm hanti
  have hnorm : Summable (fun n => ‖f n‖) := by
    have h := habs.1
    apply h.congr
    intro n
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hm (n + 1)) (hm n))]
  have hs : Summable f := hnorm.of_norm
  have ht : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop (𝓝 (∑' n, f n)) :=
    hs.hasSum.tendsto_sum_nat
  refine ⟨hs, ht.cauchySeq, ht, ?_⟩
  calc
    |∑' n, f n| = ‖∑' n, f n‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℕ, m (n + 1) * m n *
        |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)| := by
      apply tsum_congr
      intro n
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hm (n + 1)) (hm n))]
    _ ≤ 2 * m 0 * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := habs.2

/-- Shifted mixed-weight trace tails retain both axis norms and the exact
first-tail-mass budget. -/
theorem summable_and_tsum_massMul_abs_massiveResponseTrace_sub_tail_le
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    Summable (fun n : ℕ => m (N + n + 1) * m (N + n) *
      |massiveResponseTrace D (hm (N + n + 1)) - massiveResponseTrace D (hm (N + n))|) ∧
    (∑' n : ℕ, m (N + n + 1) * m (N + n) *
      |massiveResponseTrace D (hm (N + n + 1)) - massiveResponseTrace D (hm (N + n))|) ≤
      2 * m N * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  have hshift : ∀ n, m (N + (n + 1)) ≤ m (N + n) := by
    intro n
    simpa only [Nat.add_assoc] using hanti (N + n)
  have h := summable_and_tsum_massMul_abs_massiveResponseTrace_sub_le
    D (fun n => m (N + n)) (fun n => hm (N + n)) hshift
  simpa only [Nat.add_zero, Nat.add_assoc] using h

/-- Mixed-weight anisotropic trace tails tend to zero without any assumption
on the limit of the positive mass sequence. -/
theorem tendsto_tsum_massMul_abs_massiveResponseTrace_sub_tail
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, m (N + n + 1) * m (N + n) *
      |massiveResponseTrace D (hm (N + n + 1)) - massiveResponseTrace D (hm (N + n))|)
      atTop (𝓝 0) := by
  have _hanti := hanti
  let f : ℕ → ℝ := fun n => m (n + 1) * m n *
    |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|
  change Tendsto (fun N : ℕ => ∑' n : ℕ, f (N + n)) atTop (𝓝 0)
  simpa only [Nat.add_comm] using (tendsto_sum_nat_add f)

end SquareIce.FullPlaneWalk
