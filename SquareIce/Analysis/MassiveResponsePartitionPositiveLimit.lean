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

Positive-floor unweighted variation and endpoint limits for massive response.
-/
import SquareIce.Analysis.MassiveResponsePartitionLimitTails

set_option autoImplicit false

/-!
# Positive-limit partitions remove the mixed mass weight

If a positive nonincreasing mass partition converges to `ell > 0`, then
`ell² ≤ m_(n+1) * m_n`. Hence the mixed-weight variation from Wave 90
controls the **unweighted** absolute response variation. The increment
series is therefore absolutely convergent and the response sequence is
Cauchy. The coercive endpoint estimate identifies its limit with the actual
response at `ell`; the partition approaches that endpoint from above, so this
is not an application of lower-mass continuity.

The same conclusions hold for the literal anisotropic trace, with both source
norms retained. No mass-zero limit, response monotonicity, isotropy,
bounded-ratio ladder, or logarithmic small-mass asymptotic is asserted.
-/

open Filter Topology
open scoped BigOperators Topology

noncomputable section

namespace SquareIce

private theorem limit_le_of_antitone_nat_positiveFloor {m : ℕ → ℝ} {ell : ℝ}
    (hanti : ∀ n, m (n + 1) ≤ m n) (hlim : Tendsto m atTop (𝓝 ell)) (N : ℕ) :
    ell ≤ m N := by
  have hanti' : Antitone m := antitone_nat_of_succ_le hanti
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hanti' hn

/-- A positive lower bound on every mixed weight removes that weight from
absolute variation, at the exact cost of the factor `ell²`. -/
private theorem summable_abs_tail_of_positiveFloor_weighted
    (r m : ℕ → ℝ) {ell B : ℝ} (hell : 0 < ell)
    (hfloor : ∀ n, ell ≤ m n) (N : ℕ)
    (hw : Summable (fun n : ℕ => m (N + n + 1) * m (N + n) *
      |r (N + n + 1) - r (N + n)|))
    (hb : (∑' n : ℕ, m (N + n + 1) * m (N + n) *
      |r (N + n + 1) - r (N + n)|) ≤ B) :
    Summable (fun n : ℕ => |r (N + n + 1) - r (N + n)|) ∧
      ell ^ 2 * (∑' n : ℕ, |r (N + n + 1) - r (N + n)|) ≤ B := by
  let f : ℕ → ℝ := fun n => |r (N + n + 1) - r (N + n)|
  let g : ℕ → ℝ := fun n => m (N + n + 1) * m (N + n) * f n
  change Summable g at hw
  change (∑' n, g n) ≤ B at hb
  change Summable f ∧ ell ^ 2 * (∑' n, f n) ≤ B
  have hpoint (n : ℕ) : ell ^ 2 * f n ≤ g n := by
    have hmass : ell * ell ≤ m (N + n + 1) * m (N + n) :=
      mul_le_mul (hfloor _) (hfloor _) hell.le (hell.le.trans (hfloor _))
    dsimp only [f, g]
    calc
      ell ^ 2 * |r (N + n + 1) - r (N + n)| =
          (ell * ell) * |r (N + n + 1) - r (N + n)| := by ring
      _ ≤ (m (N + n + 1) * m (N + n)) * |r (N + n + 1) - r (N + n)| :=
        mul_le_mul_of_nonneg_right hmass (abs_nonneg _)
  have hscale : Summable (fun n => ell ^ 2 * f n) :=
    hw.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (abs_nonneg _)) hpoint
  have hf : Summable f :=
    (summable_mul_left_iff (pow_ne_zero 2 hell.ne')).mp hscale
  refine ⟨hf, ?_⟩
  rw [← tsum_mul_left]
  exact (hscale.tsum_le_tsum hpoint hw).trans hb

/-- Absolute summability of successive differences gives a convergent
telescoping representation and an exact shifted-tail formula. -/
private theorem summable_cauchySeq_tendsto_add_tsum_of_abs
    (r : ℕ → ℝ) (hr : Summable (fun n : ℕ => |r (n + 1) - r n|)) :
    Summable (fun n : ℕ => r (n + 1) - r n) ∧ CauchySeq r ∧
      Tendsto r atTop (𝓝 (r 0 + ∑' n : ℕ, (r (n + 1) - r n))) ∧
      ∀ N : ℕ, (r 0 + ∑' n : ℕ, (r (n + 1) - r n)) - r N =
        ∑' n : ℕ, (r (N + n + 1) - r (N + n)) := by
  let f : ℕ → ℝ := fun n => r (n + 1) - r n
  have hnorm : Summable (fun n => ‖f n‖) := by
    simpa only [f, Real.norm_eq_abs] using hr
  have hs : Summable f := hnorm.of_norm
  have htele (N : ℕ) : (∑ n ∈ Finset.range N, f n) = r N - r 0 := by
    exact Finset.sum_range_sub r N
  have hdiff : Tendsto (fun N => r N - r 0) atTop (𝓝 (∑' n, f n)) := by
    simpa only [htele] using hs.hasSum.tendsto_sum_nat
  have hlim : Tendsto r atTop (𝓝 (r 0 + ∑' n, f n)) := by
    simpa only [add_sub_cancel] using hdiff.const_add (r 0)
  refine ⟨hs, hlim.cauchySeq, hlim, fun N => ?_⟩
  have hsplit := hs.sum_add_tsum_nat_add N
  simp only [Nat.add_comm] at hsplit
  rw [htele N] at hsplit
  change r 0 + (∑' n, f n) - r N = ∑' n, f (N + n)
  rw [← hsplit]
  ring

end SquareIce

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- Along a positive nonincreasing partition converging to `ell > 0`, the
shifted **unweighted** response variation is summable. Its exact budget is
the Wave-90 mixed-weight budget multiplied by `ell⁻²`, written here without a
division as `ell² * variation ≤ 2 * (m_N - ell) * ‖V‖²`. -/
theorem summable_and_tsum_abs_massiveResponse_sub_tail_mul_floor_sq_le
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (hell : 0 < ell) (N : ℕ) :
    Summable (fun n : ℕ =>
      |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|) ∧
    ell ^ 2 * (∑' n : ℕ,
      |D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V|) ≤
      2 * (m N - ell) * ‖V‖ ^ 2 := by
  have hw := D.summable_and_tsum_massMul_abs_massiveResponse_sub_tail_le_mass_sub_limit
    V m hm hanti hlim N
  exact SquareIce.summable_abs_tail_of_positiveFloor_weighted
    (fun n => D.massiveResponse (hm n) V) m hell
    (fun n => SquareIce.limit_le_of_antitone_nat_positiveFloor hanti hlim n)
    N hw.1 hw.2

/-- With a strictly positive mass floor, the actual source response is
Cauchy and converges to its value at the endpoint mass. It is also the
absolutely convergent telescoping series of its unweighted increments, with
an exact remainder after every finite prefix. -/
theorem summable_cauchySeq_tendsto_massiveResponse_of_positive_limit
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (hell : 0 < ell) :
    Summable (fun n : ℕ =>
      D.massiveResponse (hm (n + 1)) V - D.massiveResponse (hm n) V) ∧
    CauchySeq (fun n : ℕ => D.massiveResponse (hm n) V) ∧
    Tendsto (fun n : ℕ => D.massiveResponse (hm n) V) atTop
      (𝓝 (D.massiveResponse hell V)) ∧
    ∀ N : ℕ, D.massiveResponse hell V - D.massiveResponse (hm N) V =
      ∑' n : ℕ, (D.massiveResponse (hm (N + n + 1)) V -
        D.massiveResponse (hm (N + n)) V) := by
  let r : ℕ → ℝ := fun n => D.massiveResponse (hm n) V
  have hfloor : ∀ n, ell ≤ m n :=
    fun n => SquareIce.limit_le_of_antitone_nat_positiveFloor hanti hlim n
  have htail := D.summable_and_tsum_abs_massiveResponse_sub_tail_mul_floor_sq_le
    V m hm hanti hlim hell 0
  have habs : Summable (fun n : ℕ => |r (n + 1) - r n|) := by
    simpa only [r, Nat.zero_add] using htail.1
  have hseries := SquareIce.summable_cauchySeq_tendsto_add_tsum_of_abs r habs
  have hratio : Tendsto (fun n => ell / m n) atTop (𝓝 1) := by
    change Tendsto ((fun _ : ℕ => ell) / m) atTop (𝓝 1)
    have h := (tendsto_const_nhds (x := ell)).div hlim hell.ne'
    simpa only [div_self hell.ne'] using h
  have hfactor : Tendsto (fun n => 1 - ell / m n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have hmajorant : Tendsto
      (fun n => 2 * ell⁻¹ * (1 - ell / m n) * ‖V‖ ^ 2) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_const_nhds (x := ell⁻¹))).mul hfactor).mul
      (tendsto_const_nhds (x := ‖V‖ ^ 2))
    simpa only [mul_zero, zero_mul] using h
  have hactual : Tendsto r atTop (𝓝 (D.massiveResponse hell V)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hmajorant
    filter_upwards [] with n
    rw [Real.dist_eq, abs_sub_comm]
    exact D.abs_massiveResponse_mass_sub_le_of_le (hm n) hell (hfloor n) V
  have heq : r 0 + (∑' n : ℕ, (r (n + 1) - r n)) = D.massiveResponse hell V :=
    tendsto_nhds_unique hseries.2.2.1 hactual
  refine ⟨?_, hactual.cauchySeq, hactual, fun N => ?_⟩
  · exact hseries.1
  · have ht := hseries.2.2.2 N
    dsimp only [r] at ht
    rw [← heq]
    exact ht

/-- The exact unweighted endpoint remainder inherits the positive-floor
variation budget. The absolute value is not replaced by a response sign or
monotonicity assumption. -/
theorem abs_massiveResponse_limit_sub_mul_floor_sq_le_mass_gap
    (V : D.H) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (hell : 0 < ell) (N : ℕ) :
    ell ^ 2 * |D.massiveResponse hell V - D.massiveResponse (hm N) V| ≤
      2 * (m N - ell) * ‖V‖ ^ 2 := by
  let f : ℕ → ℝ := fun n =>
    D.massiveResponse (hm (N + n + 1)) V - D.massiveResponse (hm (N + n)) V
  have htail := D.summable_and_tsum_abs_massiveResponse_sub_tail_mul_floor_sq_le
    V m hm hanti hlim hell N
  have hmain := D.summable_cauchySeq_tendsto_massiveResponse_of_positive_limit
    V m hm hanti hlim hell
  have hid := hmain.2.2.2 N
  have hnorm : Summable (fun n => ‖f n‖) := by
    simpa only [f, Real.norm_eq_abs] using htail.1
  change ell ^ 2 * |D.massiveResponse hell V - D.massiveResponse (hm N) V| ≤ _
  rw [hid]
  change ell ^ 2 * |∑' n, f n| ≤ _
  calc
    ell ^ 2 * |∑' n, f n| = ell ^ 2 * ‖∑' n, f n‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ell ^ 2 * ∑' n, ‖f n‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) (sq_nonneg _)
    _ = ell ^ 2 * ∑' n, |D.massiveResponse (hm (N + n + 1)) V -
        D.massiveResponse (hm (N + n)) V| := by
      simp only [f, Real.norm_eq_abs]
    _ ≤ 2 * (m N - ell) * ‖V‖ ^ 2 := htail.2

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Positive-floor unweighted absolute variation for the literal
anisotropic two-axis trace, retaining both physical source norms. -/
theorem summable_and_tsum_abs_massiveResponseTrace_sub_tail_mul_floor_sq_le
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (hell : 0 < ell) (N : ℕ) :
    Summable (fun n : ℕ => |massiveResponseTrace D (hm (N + n + 1)) -
      massiveResponseTrace D (hm (N + n))|) ∧
    ell ^ 2 * (∑' n : ℕ, |massiveResponseTrace D (hm (N + n + 1)) -
      massiveResponseTrace D (hm (N + n))|) ≤
      2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  have hw := summable_and_tsum_massMul_abs_massiveResponseTrace_sub_tail_le_mass_sub_limit
    D m hm hanti hlim N
  exact SquareIce.summable_abs_tail_of_positiveFloor_weighted
    (fun n => massiveResponseTrace D (hm n)) m hell
    (fun n => SquareIce.limit_le_of_antitone_nat_positiveFloor hanti hlim n)
    N hw.1 hw.2

/-- The literal anisotropic trace has the same positive-endpoint Cauchy
limit, absolutely convergent increment representation and exact tail. -/
theorem summable_cauchySeq_tendsto_massiveResponseTrace_of_positive_limit
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (hell : 0 < ell) :
    Summable (fun n : ℕ => massiveResponseTrace D (hm (n + 1)) -
      massiveResponseTrace D (hm n)) ∧
    CauchySeq (fun n : ℕ => massiveResponseTrace D (hm n)) ∧
    Tendsto (fun n : ℕ => massiveResponseTrace D (hm n)) atTop
      (𝓝 (massiveResponseTrace D hell)) ∧
    ∀ N : ℕ, massiveResponseTrace D hell - massiveResponseTrace D (hm N) =
      ∑' n : ℕ, (massiveResponseTrace D (hm (N + n + 1)) -
        massiveResponseTrace D (hm (N + n))) := by
  let r : ℕ → ℝ := fun n => massiveResponseTrace D (hm n)
  have htail := summable_and_tsum_abs_massiveResponseTrace_sub_tail_mul_floor_sq_le
    D m hm hanti hlim hell 0
  have habs : Summable (fun n : ℕ => |r (n + 1) - r n|) := by
    simpa only [r, Nat.zero_add] using htail.1
  have hseries := SquareIce.summable_cauchySeq_tendsto_add_tsum_of_abs r habs
  have h0 := D.summable_cauchySeq_tendsto_massiveResponse_of_positive_limit
    (D.phi 0) m hm hanti hlim hell
  have h1 := D.summable_cauchySeq_tendsto_massiveResponse_of_positive_limit
    (D.phi 1) m hm hanti hlim hell
  have hactual : Tendsto r atTop (𝓝 (massiveResponseTrace D hell)) := by
    simp only [r, massiveResponseTrace, Fin.sum_univ_two]
    exact tendsto_const_nhds.add (h0.2.2.1.add h1.2.2.1)
  have heq : r 0 + (∑' n : ℕ, (r (n + 1) - r n)) = massiveResponseTrace D hell :=
    tendsto_nhds_unique hseries.2.2.1 hactual
  refine ⟨hseries.1, hactual.cauchySeq, hactual, fun N => ?_⟩
  rw [← heq]
  exact hseries.2.2.2 N

/-- Positive-floor endpoint remainder for the anisotropic trace. -/
theorem abs_massiveResponseTrace_limit_sub_mul_floor_sq_le_mass_gap
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hanti : ∀ n, m (n + 1) ≤ m n) {ell : ℝ}
    (hlim : Tendsto m atTop (𝓝 ell)) (hell : 0 < ell) (N : ℕ) :
    ell ^ 2 * |massiveResponseTrace D hell - massiveResponseTrace D (hm N)| ≤
      2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := by
  let f : ℕ → ℝ := fun n => massiveResponseTrace D (hm (N + n + 1)) -
    massiveResponseTrace D (hm (N + n))
  have htail := summable_and_tsum_abs_massiveResponseTrace_sub_tail_mul_floor_sq_le
    D m hm hanti hlim hell N
  have hmain := summable_cauchySeq_tendsto_massiveResponseTrace_of_positive_limit
    D m hm hanti hlim hell
  have hid := hmain.2.2.2 N
  have hnorm : Summable (fun n => ‖f n‖) := by
    simpa only [f, Real.norm_eq_abs] using htail.1
  change ell ^ 2 * |massiveResponseTrace D hell - massiveResponseTrace D (hm N)| ≤ _
  rw [hid]
  change ell ^ 2 * |∑' n, f n| ≤ _
  calc
    ell ^ 2 * |∑' n, f n| = ell ^ 2 * ‖∑' n, f n‖ := by rw [Real.norm_eq_abs]
    _ ≤ ell ^ 2 * ∑' n, ‖f n‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm) (sq_nonneg _)
    _ = ell ^ 2 * ∑' n, |massiveResponseTrace D (hm (N + n + 1)) -
        massiveResponseTrace D (hm (N + n))| := by
      simp only [f, Real.norm_eq_abs]
    _ ≤ 2 * (m N - ell) * (‖D.phi 0‖ ^ 2 + ‖D.phi 1‖ ^ 2) := htail.2

end SquareIce.FullPlaneWalk
