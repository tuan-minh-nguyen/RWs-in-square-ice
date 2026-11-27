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
-/

import SquareIce.TorusLimit.BalancedDiagonalUniformity
import SquareIce.TorusLimit.BalancedMaximalWindingComplement

/-!
# Sharp finite-volume defects for conditioning on a winding sector

For a probability measure `μ`, a measurable conditioning event `H`, and every
measurable `C`, the charged intersection defect is at most `p * (1 - p)`,
where `p = μ.real H`. The event `H` itself attains this bound. The defect
between the conditioned and unconditioned probabilities is at most `1 - p`,
also sharply. These are finite-volume statements, not asymptotic
independence assumptions.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeWindingConditioningDefect

open InfiniteVolume EnvironmentCompact

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real-valued conditional probability as a charged mass divided by the
conditioning mass, including Lean's zero-denominator convention. -/
lemma measureReal_cond_apply (μ : Measure Ω) {H : Set Ω}
    (hH : MeasurableSet H) (C : Set Ω) :
    (μ[|H]).real C = μ.real (H ∩ C) / μ.real H := by
  simp only [Measure.real_def, ProbabilityTheory.cond_apply hH,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring

/-- The optimal uniform estimate for the difference between an intersection
and its independence approximation. Only set algebra and probability are
used; `C = H` below proves that the coefficient cannot be improved. -/
theorem abs_measureReal_inter_sub_mul_le (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H C : Set Ω}
    (hH : MeasurableSet H) (_hC : MeasurableSet C) :
    |μ.real (H ∩ C) - μ.real C * μ.real H| ≤
      μ.real H * (1 - μ.real H) := by
  let a := μ.real (H ∩ C)
  let b := μ.real (C \ H)
  let p := μ.real H
  let q := 1 - p
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have ha : a ≤ p := measureReal_mono Set.inter_subset_left
  have hb : b ≤ q := by
    calc
      b ≤ μ.real Hᶜ := measureReal_mono (fun _ hx => hx.2)
      _ = q := by rw [measureReal_compl hH, probReal_univ]
  have hCdecomp : μ.real C = a + b := by
    have h := measureReal_inter_add_sdiff (μ := μ) (s := C) hH
    rw [Set.inter_comm] at h
    exact h.symm
  change |a - μ.real C * p| ≤ p * q
  rw [hCdecomp, show a - (a + b) * p = a * q - b * p by
    dsimp [q]; ring]
  apply abs_le.mpr
  constructor
  · calc
      -(p * q) ≤ -(b * p) := by
        have hbp : b * p ≤ q * p := mul_le_mul_of_nonneg_right hb hp0
        nlinarith
      _ ≤ a * q - b * p := by
        have haq : 0 ≤ a * q := mul_nonneg ha0 hq0
        linarith
  · calc
      a * q - b * p ≤ a * q := sub_le_self _ (mul_nonneg hb0 hp0)
      _ ≤ p * q := mul_le_mul_of_nonneg_right ha hq0

/-- Sharpness of the charged-defect estimate on the conditioning event. -/
theorem measureReal_inter_sub_mul_self (μ : Measure Ω) (H : Set Ω) :
    μ.real (H ∩ H) - μ.real H * μ.real H =
      μ.real H * (1 - μ.real H) := by
  rw [Set.inter_self]
  ring

/-- The conditioned and original probabilities differ by at most the mass of
the complement. This is valid even when the conditioning event is null. -/
theorem abs_measureReal_cond_sub_le (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H C : Set Ω}
    (hH : MeasurableSet H) (hC : MeasurableSet C) :
    |(μ[|H]).real C - μ.real C| ≤ 1 - μ.real H := by
  rw [measureReal_cond_apply μ hH]
  by_cases hp : μ.real H = 0
  · have ha0 : μ.real (H ∩ C) = 0 := by
      have hle := measureReal_mono (μ := μ)
        (Set.inter_subset_left : H ∩ C ⊆ H)
      exact le_antisymm (by simpa [hp] using hle) measureReal_nonneg
    rw [ha0, hp]
    norm_num
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one (μ := μ) (s := C)
  · have hp0 : 0 < μ.real H := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
    have hid : μ.real (H ∩ C) / μ.real H - μ.real C =
        (μ.real (H ∩ C) - μ.real C * μ.real H) / μ.real H := by
      field_simp
    rw [hid, abs_div, abs_of_pos hp0]
    calc
      |μ.real (H ∩ C) - μ.real C * μ.real H| / μ.real H ≤
          (μ.real H * (1 - μ.real H)) / μ.real H :=
        div_le_div_of_nonneg_right
          (abs_measureReal_inter_sub_mul_le μ hH hC) hp0.le
      _ = 1 - μ.real H := by field_simp

/-- On a nonnull conditioning event, the defect between conditioned and
original probabilities is exactly the complementary mass. -/
theorem measureReal_cond_self_sub (μ : Measure Ω) {H : Set Ω}
    (hH : MeasurableSet H) (hp : μ.real H ≠ 0) :
    (μ[|H]).real H - μ.real H = 1 - μ.real H := by
  rw [measureReal_cond_apply μ hH, Set.inter_self, div_self hp]

/-- Every conditioning event gives a lower probability bound after
conditioning with an explicit, non-asymptotic loss. -/
theorem measureReal_sub_complement_le_cond (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H C : Set Ω}
    (hH : MeasurableSet H) (hC : MeasurableSet C) :
    μ.real C - (1 - μ.real H) ≤ (μ[|H]).real C := by
  have h := (abs_le.mp (abs_measureReal_cond_sub_le μ hH hC)).1
  linarith

end

end SquareIce.TorusLimit.NativeWindingConditioningDefect


namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact NativeWindingConditioningDefect

noncomputable section

/-- The actual balanced second-winding mixing defect has the sharp bound
`pₖ(1-pₖ)` on every measurable full-plane event. -/
theorem abs_balancedHorizontalPeriodIntersectionProbability_sub_mul_le
    (k : ℕ) (C : Set Environment) (hC : MeasurableSet C) :
    |balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k| ≤
      balancedHorizontalPeriodProbability k *
        (1 - balancedHorizontalPeriodProbability k) := by
  exact abs_measureReal_inter_sub_mul_le
    (balancedProbability k : Measure Environment)
    (measurableSet_horizontalPeriodZero (2 * (k + 1))) hC

/-- The bound is attained by the changing winding event itself. -/
theorem abs_balancedHorizontalPeriodIntersectionProbability_self_sub_mul (k : ℕ) :
    |balancedHorizontalPeriodIntersectionProbability k
          (horizontalPeriodZero (2 * (k + 1))) -
        (balancedProbability k : Measure Environment).real
          (horizontalPeriodZero (2 * (k + 1))) *
          balancedHorizontalPeriodProbability k| =
      balancedHorizontalPeriodProbability k *
        (1 - balancedHorizontalPeriodProbability k) := by
  rw [show balancedHorizontalPeriodIntersectionProbability k
        (horizontalPeriodZero (2 * (k + 1))) -
      (balancedProbability k : Measure Environment).real
        (horizontalPeriodZero (2 * (k + 1))) *
        balancedHorizontalPeriodProbability k =
      balancedHorizontalPeriodProbability k *
        (1 - balancedHorizontalPeriodProbability k) by
    exact measureReal_inter_sub_mul_self
      (balancedProbability k : Measure Environment)
      (horizontalPeriodZero (2 * (k + 1)))]
  exact abs_of_nonneg (mul_nonneg measureReal_nonneg
    (sub_nonneg.mpr measureReal_le_one))

/-- The actual balanced and both-zero-winding probabilities differ by at most
`1-pₖ`, for every measurable event and without any asymptotic hypothesis. -/
theorem abs_zeroWindingProbability_real_sub_balanced_le
    (k : ℕ) (C : Set Environment) (hC : MeasurableSet C) :
    |(zeroWindingProbability k : Measure Environment).real C -
        (balancedProbability k : Measure Environment).real C| ≤
      1 - balancedHorizontalPeriodProbability k := by
  rw [zeroWindingProbability_eq_cond_balancedProbability]
  exact abs_measureReal_cond_sub_le (balancedProbability k : Measure Environment)
    (measurableSet_horizontalPeriodZero (2 * (k + 1))) hC

/-- Sharpness of the conditioned-law defect on the second-winding event. -/
theorem zeroWindingProbability_real_horizontalPeriod_sub_balanced (k : ℕ) :
    (zeroWindingProbability k : Measure Environment).real
        (horizontalPeriodZero (2 * (k + 1))) -
      (balancedProbability k : Measure Environment).real
        (horizontalPeriodZero (2 * (k + 1))) =
      1 - balancedHorizontalPeriodProbability k := by
  rw [zeroWindingProbability_eq_cond_balancedProbability]
  exact measureReal_cond_self_sub (balancedProbability k : Measure Environment)
    (measurableSet_horizontalPeriodZero (2 * (k + 1)))
    (ne_of_gt (balancedHorizontalPeriodProbability_pos k))

/-- The charged mixing coefficient `pₖ(1-pₖ)` is optimal uniformly over all
measurable events, not merely an upper bound on a selected cylinder. -/
theorem optimal_balancedHorizontalPeriod_charged_defect (k : ℕ) (c : ℝ) :
    (∀ C : Set Environment, MeasurableSet C →
      |balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k| ≤ c) ↔
      balancedHorizontalPeriodProbability k *
        (1 - balancedHorizontalPeriodProbability k) ≤ c := by
  constructor
  · intro h
    rw [← abs_balancedHorizontalPeriodIntersectionProbability_self_sub_mul k]
    exact h _ (measurableSet_horizontalPeriodZero (2 * (k + 1)))
  · intro hc C hC
    exact (abs_balancedHorizontalPeriodIntersectionProbability_sub_mul_le k C hC).trans hc

/-- The coefficient `1-pₖ` is likewise optimal for every nonnull native
balanced-to-zero-winding conditioning step. -/
theorem optimal_zeroWindingProbability_real_sub_balanced (k : ℕ) (c : ℝ) :
    (∀ C : Set Environment, MeasurableSet C →
      |(zeroWindingProbability k : Measure Environment).real C -
        (balancedProbability k : Measure Environment).real C| ≤ c) ↔
      1 - balancedHorizontalPeriodProbability k ≤ c := by
  have hself :
      |(zeroWindingProbability k : Measure Environment).real
          (horizontalPeriodZero (2 * (k + 1))) -
        (balancedProbability k : Measure Environment).real
          (horizontalPeriodZero (2 * (k + 1)))| =
        1 - balancedHorizontalPeriodProbability k := by
    rw [zeroWindingProbability_real_horizontalPeriod_sub_balanced]
    exact abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)
  constructor
  · intro h
    rw [← hself]
    exact h _ (measurableSet_horizontalPeriodZero (2 * (k + 1)))
  · intro hc C hC
    exact (abs_zeroWindingProbability_real_sub_balanced_le k C hC).trans hc

/-- A finite-volume event floor passes from the balanced law to the
both-zero-winding law with loss exactly bounded by `1-pₖ`. -/
theorem balanced_real_sub_complement_le_zeroWindingProbability_real
    (k : ℕ) (C : Set Environment) (hC : MeasurableSet C) :
    (balancedProbability k : Measure Environment).real C -
        (1 - balancedHorizontalPeriodProbability k) ≤
      (zeroWindingProbability k : Measure Environment).real C := by
  rw [zeroWindingProbability_eq_cond_balancedProbability]
  exact measureReal_sub_complement_le_cond
    (balancedProbability k : Measure Environment)
    (measurableSet_horizontalPeriodZero (2 * (k + 1))) hC

/-- Size-indexed floor transport: after `pₖ → 1`, a persistent positive
balanced-sector floor gives an eventual half-strength floor on the actual
both-zero-winding sequence. This is an exact sufficient condition, not a
proof of either displayed statistical premise. -/
theorem eventually_zeroWindingProbability_real_floor_of_balanced_floor
    {C : Set Environment} (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ᶠ k in atTop,
      δ ≤ (balancedProbability k : Measure Environment).real C)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)) :
    ∀ᶠ k in atTop, δ / 2 ≤
      (zeroWindingProbability k : Measure Environment).real C := by
  have hcomp : Tendsto (fun k => 1 - balancedHorizontalPeriodProbability k)
      atTop (𝓝 0) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hone.sub hp
  have hsmall : ∀ᶠ k in atTop,
      1 - balancedHorizontalPeriodProbability k < δ / 2 :=
    (tendsto_order.1 hcomp).2 (δ / 2) (half_pos hδ)
  filter_upwards [hfloor, hsmall] with k hk hks
  have hbound := balanced_real_sub_complement_le_zeroWindingProbability_real k C hC
  linarith

/-- `pₖ → 1` proves every fixed-cylinder winding-mixing estimate, using the
optimal finite-volume defect bound rather than an independence hypothesis. -/
theorem tendsto_balancedHorizontalPeriod_mixing_of_probability_tendsto_one
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)) :
    ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0) := by
  intro C hC
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have hcomp : Tendsto (fun k => 1 - balancedHorizontalPeriodProbability k)
      atTop (𝓝 0) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hone.sub hp
  have hprod : Tendsto (fun k => balancedHorizontalPeriodProbability k *
      (1 - balancedHorizontalPeriodProbability k)) atTop (𝓝 0) := by
    simpa using hp.mul hcomp
  exact squeeze_zero (fun _ => abs_nonneg _)
    (fun k => abs_balancedHorizontalPeriodIntersectionProbability_sub_mul_le k C
      (isClopen_of_mem_finiteArrowCylinders hC).1.measurableSet) hprod

/-- On a supplied balanced full-sequence limit, `pₖ → 1` is sufficient for the
actual both-zero-winding sequence to have the same limit. -/
theorem zeroWinding_tendsto_of_balanced_of_horizontalProbability_tendsto_one
    (π : ProbabilityMeasure Environment)
    (hbal : Tendsto balancedProbability atTop (𝓝 π))
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)) :
    Tendsto zeroWindingProbability atTop (𝓝 π) := by
  exact zeroWinding_tendsto_of_balanced_mixing π hbal hp one_ne_zero
    (tendsto_balancedHorizontalPeriod_mixing_of_probability_tendsto_one hp)

/-- Rectangular-limit form: raw arbitrary-rectangle convergence and the two
high-probability winding estimates identify the positive-even balanced and
both-zero-winding full sequences with one law. No separate cylinder-mixing
hypothesis is needed. -/
theorem balanced_and_zeroWinding_tendsto_same_law_of_probability_tendsto_one
    (H : RectangularTorusLimitInput)
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1))
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)) :
    Tendsto balancedProbability atTop (𝓝 H.law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 H.law) := by
  have hbal : Tendsto balancedProbability atTop (𝓝 H.law) :=
    balanced_tendsto_of_evenTorus_probability_tendsto_one H.law
      H.evenTorus_tendsto hq
  exact ⟨hbal,
    zeroWinding_tendsto_of_balanced_of_horizontalProbability_tendsto_one
      H.law hbal hp⟩

end

end SquareIce.TorusLimit
