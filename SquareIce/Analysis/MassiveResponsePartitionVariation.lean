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

Mesh-independent weighted variation over arbitrary positive mass partitions.
-/
import SquareIce.Analysis.MassiveResponseLowerContinuity

/-!
# Massive-response variation over an arbitrary mass partition

For `0 < μ ≤ λ`, the coercive endpoint estimate has the useful consequence

`μ² |R_μ - R_λ| ≤ 2 (λ - μ) ‖V‖²`.

The elementary inequality behind the telescoping form is
`μ * (1 - μ / λ) ≤ λ - μ`, equivalent to `(λ - μ)² ≥ 0` after
multiplication by the positive `λ`. Consequently, along **any** positive
nonincreasing mass sequence, every finite initial sum of lower-mass-squared
weighted absolute response increments is at most the total mass drop times
`2 ‖V‖²`. There is no restriction to a dyadic or bounded-ratio-at-once ladder,
and no response monotonicity is assumed.

The same budget is proved for the literal anisotropic two-axis trace. These
are finite-mass variation estimates, not continuity at zero, an unweighted
variation bound, or a small-mass logarithmic result.
-/

open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- One step of the mass-range form of the coercive endpoint estimate.  The
right side contains the **larger-minus-smaller mass**, so these steps can be
telescoped over an arbitrary finite partition.  The response itself is not
assumed monotone. -/
theorem massSq_abs_massiveResponse_mass_sub_le_mass_gap {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hmass : mu ≤ lambda) (V : D.H) :
    mu ^ 2 * |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
      2 * (lambda - mu) * ‖V‖ ^ 2 := by
  have habs := D.abs_massiveResponse_mass_sub_le_of_le hlambda hmu hmass V
  have hscaled := mul_le_mul_of_nonneg_left habs (sq_nonneg mu)
  have hgap : 2 * mu * (1 - mu / lambda) ≤ 2 * (lambda - mu) := by
    apply (mul_le_mul_iff_of_pos_left hlambda).mp
    field_simp [hlambda.ne']
    nlinarith [sq_nonneg (lambda - mu)]
  calc
    mu ^ 2 * |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
        mu ^ 2 * (2 * mu⁻¹ * (1 - mu / lambda) * ‖V‖ ^ 2) := hscaled
    _ = 2 * mu * (1 - mu / lambda) * ‖V‖ ^ 2 := by
      field_simp [hmu.ne']
    _ ≤ 2 * (lambda - mu) * ‖V‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_right hgap (sq_nonneg _)

/-- **Arbitrary-partition mass-squared variation budget.**  Let `m` be any
positive nonincreasing real sequence.  For every `N`, the first `N` response
increments, weighted by the square of their lower mass, have total absolute
variation at most `2 * (m 0 - m N) * ‖V‖²`.  The bound is uniform in the
partition and its number of interior points. -/
theorem sum_massSq_abs_massiveResponse_sub_le_mass_range
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    (∑ n ∈ Finset.range N, (m (n + 1)) ^ 2 *
      |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|) ≤
      2 * (m 0 - m N) * ‖V‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := D.massSq_abs_massiveResponse_mass_sub_le_mass_gap
        (hm N) (hm (N + 1)) (hanti N) V
      linarith

/-- The whole infinite lower-mass-squared variation of an arbitrary positive
nonincreasing mass sequence is summable.  Its budget depends only on the
initial mass and the physical source norm; no dyadic scale or limiting value
of the mass sequence is required. -/
theorem summable_and_tsum_massSq_abs_massiveResponse_sub_le
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) :
    Summable (fun n : ℕ => (m (n + 1)) ^ 2 *
      |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|) ∧
    (∑' n : ℕ, (m (n + 1)) ^ 2 *
      |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|) ≤
      2 * m 0 * ‖V‖ ^ 2 := by
  let f : ℕ → ℝ := fun n => (m (n + 1)) ^ 2 *
    |D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V|
  have hf : ∀ n, 0 ≤ f n := fun n => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hfin : ∀ N, ∑ n ∈ Finset.range N, f n ≤ 2 * m 0 * ‖V‖ ^ 2 := by
    intro N
    calc
      (∑ n ∈ Finset.range N, f n) ≤ 2 * (m 0 - m N) * ‖V‖ ^ 2 :=
        D.sum_massSq_abs_massiveResponse_sub_le_mass_range V m hm hanti N
      _ ≤ 2 * m 0 * ‖V‖ ^ 2 := by
        have hterm : 0 ≤ 2 * m N * ‖V‖ ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (hm N).le) (sq_nonneg _)
        linarith
  have hs : Summable f := summable_of_sum_range_le hf hfin
  exact ⟨hs, Real.tsum_le_of_sum_range_le hf hfin⟩

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume
open InfiniteVolume.StationaryModel

/-- One-step mass-range bound for the literal two-axis response trace.  The
free additive term cancels; both physical source norms remain separate. -/
theorem massSq_abs_massiveResponseTrace_mass_sub_le_mass_gap
    (D : StationaryModel) {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hmass : mu ≤ lambda) :
    mu ^ 2 * |massiveResponseTrace D hmu - massiveResponseTrace D hlambda| ≤
      2 * (lambda - mu) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  let R0 := D.massiveResponse hlambda (D.phi 0)
  let R1 := D.massiveResponse hlambda (D.phi 1)
  let S0 := D.massiveResponse hmu (D.phi 0)
  let S1 := D.massiveResponse hmu (D.phi 1)
  have h0 := D.massSq_abs_massiveResponse_mass_sub_le_mass_gap
    hlambda hmu hmass (D.phi 0)
  have h1 := D.massSq_abs_massiveResponse_mass_sub_le_mass_gap
    hlambda hmu hmass (D.phi 1)
  simp only [massiveResponseTrace, Fin.sum_univ_two]
  change mu ^ 2 * |(2 + (S0 + S1)) - (2 + (R0 + R1))| ≤ _
  rw [show (2 + (S0 + S1)) - (2 + (R0 + R1)) = (S0 - R0) + (S1 - R1) by ring]
  calc
    mu ^ 2 * |(S0 - R0) + (S1 - R1)| ≤
        mu ^ 2 * (|S0 - R0| + |S1 - R1|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ = mu ^ 2 * |S0 - R0| + mu ^ 2 * |S1 - R1| := by ring
    _ ≤ 2 * (lambda - mu) * ‖D.phi 0‖ ^ 2 +
        2 * (lambda - mu) * ‖D.phi 1‖ ^ 2 := add_le_add h0 h1
    _ = 2 * (lambda - mu) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by ring

/-- Arbitrary-partition variation of the literal two-axis Green--Kubo
response trace, with the anisotropic physical source norms retained. -/
theorem sum_massSq_abs_massiveResponseTrace_sub_le_mass_range
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    (∑ n ∈ Finset.range N, (m (n + 1)) ^ 2 *
      |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|) ≤
      2 * (m 0 - m N) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := massSq_abs_massiveResponseTrace_mass_sub_le_mass_gap D
        (hm N) (hm (N + 1)) (hanti N)
      linarith

/-- Infinite arbitrary-partition variation of the literal anisotropic trace.
The free term is absent from every increment and both physical source norms
remain in the exact budget. -/
theorem summable_and_tsum_massSq_abs_massiveResponseTrace_sub_le
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) :
    Summable (fun n : ℕ => (m (n + 1)) ^ 2 *
      |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|) ∧
    (∑' n : ℕ, (m (n + 1)) ^ 2 *
      |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|) ≤
      2 * m 0 * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  let f : ℕ → ℝ := fun n => (m (n + 1)) ^ 2 *
    |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|
  have hf : ∀ n, 0 ≤ f n := fun n => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hfin : ∀ N, ∑ n ∈ Finset.range N, f n ≤
      2 * m 0 * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
    intro N
    calc
      (∑ n ∈ Finset.range N, f n) ≤
          2 * (m 0 - m N) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) :=
        sum_massSq_abs_massiveResponseTrace_sub_le_mass_range D m hm hanti N
      _ ≤ 2 * m 0 * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
        have hterm : 0 ≤ 2 * m N * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) :=
          mul_nonneg (mul_nonneg (by norm_num) (hm N).le)
            (add_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
  have hs : Summable f := summable_of_sum_range_le hf hfin
  exact ⟨hs, Real.tsum_le_of_sum_range_le hf hfin⟩

/-- Dimension-free physical-source form of the arbitrary-partition trace
budget.  The established `‖D.phi i‖ ≤ 1` bounds give the exact constant four;
no isotropy or equality of the two axis responses is used. -/
theorem sum_massSq_abs_massiveResponseTrace_sub_le_four_mul_mass_range
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) (N : ℕ) :
    (∑ n ∈ Finset.range N, (m (n + 1)) ^ 2 *
      |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|) ≤
      4 * (m 0 - m N) := by
  have h0 : ‖D.phi 0‖ ^ 2 ≤ 1 := by
    have hn := norm_phi_le_one D 0
    nlinarith [norm_nonneg (D.phi 0)]
  have h1 : ‖D.phi 1‖ ^ 2 ≤ 1 := by
    have hn := norm_phi_le_one D 1
    nlinarith [norm_nonneg (D.phi 1)]
  have hrange : 0 ≤ m 0 - m N := by
    induction N with
    | zero => simp
    | succ N ih => exact ih.trans (sub_le_sub_left (hanti N) (m 0))
  have hfactor : 0 ≤ 2 * (m 0 - m N) := mul_nonneg (by norm_num) hrange
  have h := sum_massSq_abs_massiveResponseTrace_sub_le_mass_range D m hm hanti N
  calc
    (∑ n ∈ Finset.range N, (m (n + 1)) ^ 2 *
      |massiveResponseTrace D (hm (n + 1)) - massiveResponseTrace D (hm n)|) ≤
        2 * (m 0 - m N) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := h
    _ ≤ 2 * (m 0 - m N) * 2 := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      linarith
    _ = 4 * (m 0 - m N) := by ring

end SquareIce.FullPlaneWalk
