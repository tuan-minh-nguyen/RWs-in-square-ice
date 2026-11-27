import SquareIce.TorusLimit.BalancedPlaneHighProbability
import SquareIce.TorusLimit.OrderedBalancedSliceEstimate
import SquareIce.TorusLimit.WindingSectorCardinalities

/-!
# Uniform slice floors and the balanced square diagonal

The fixed-transverse-size slice theorem does not by itself control the square
diagonal. This file makes the distinction quantitative on the actual native
rectangular and square torus laws.

A single conditional success floor valid for every pair of side lengths gives
`1 - (1 - ε)^n ≤ rectBalancedProbability n n`. On positive even squares this
is exactly the existing `evenTorusVerticalPeriodProbability`; hence the floor
implies convergence to one and, with the separately retained raw torus limit,
constructs the existing full `E1.BalancedPlaneLimit`.

Without uniformity, fixed-transverse-size convergence yields only an accelerated
diagonal. The horizontal side map in that conclusion is chosen using the
convergence rates and is not asserted to be the positive-even square map.
No slice family, raw torus limit, or full even-square limit is constructed here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate

noncomputable section

/-- On a square torus, rectangular balanced-sector probability is exactly the
vertical-period probability under the original unconditioned finite-volume law. -/
theorem rectBalancedProbability_square_finiteVolume (n : ℕ) [NeZero n] :
    rectBalancedProbability n n =
      (finiteVolumeMeasure n).real (verticalPeriodZero n) := by
  rw [preimage_verticalPeriodProbability]
  unfold rectBalancedProbability
  rw [← rectUniformMeasure_square n]
  rw [map_measureReal_apply Measurable.of_discrete
    (show MeasurableSet {ω : IceEnvironment n | Balanced ω} from trivial)]
  congr 1

/-- The native rectangular probability on the positive even square is the
existing probability consumed by the high-probability conditioning theorem. -/
theorem rectBalancedProbability_evenSquare (k : ℕ) :
    rectBalancedProbability (2 * (k + 1)) (2 * (k + 1)) =
      evenTorusVerticalPeriodProbability k := by
  rw [rectBalancedProbability_square_finiteVolume]
  rfl

/-- A size-uniform conditional slice floor gives an explicit lower bound on the
actual positive-even square probability. The premises concern finite native
slice events; none is a hypothesis that the limiting probability is one. -/
theorem one_sub_pow_le_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) (k : ℕ) :
    1 - (1 - ε) ^ (2 * (k + 1)) ≤ evenTorusVerticalPeriodProbability k := by
  rw [← rectBalancedProbability_evenSquare]
  have h := one_sub_pow_le_rectBalancedProbability
    (2 * (k + 1)) (2 * (k + 1)) (S (2 * k + 1) (2 * k + 1)) hε1
    (hsub (2 * k + 1) (2 * k + 1)) (2 * (k + 1))
    (hcond (2 * k + 1) (2 * k + 1))
  convert h using 1

/-- The quantitative uniform-floor bound implies the full positive-even square
probability limit, not merely an ordered or subsequence limit. -/
theorem tendsto_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1) := by
  have hgeom : Tendsto (fun n : ℕ => (1 - ε) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε1) (by linarith)
  have hidx : Tendsto (fun k : ℕ => 2 * (k + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    omega
  have hpow : Tendsto (fun k : ℕ => (1 - ε) ^ (2 * (k + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hgeom.comp hidx
  have hlower : Tendsto (fun k : ℕ => 1 - (1 - ε) ^ (2 * (k + 1)))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
  · intro k
    exact one_sub_pow_le_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
      S hε1 hsub hcond k
  · intro k
    exact measureReal_le_one

/-- With the independently retained raw rectangular torus limit, a uniform
native slice floor gives the actual full balanced positive-even square limit. -/
theorem balanced_tendsto_of_rectangularLimit_of_uniform_slice_floor
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    Tendsto balancedProbability atTop (𝓝 H.law) :=
  balanced_tendsto_of_evenTorus_probability_tendsto_one H.law H.evenTorus_tendsto
    (tendsto_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
      S hε0 hε1 hsub hcond)

/-- Existing E1 packaging of the preceding full-sequence theorem. Both the raw
rectangular limit and the uniform geometric floor remain explicit inputs. -/
def E1.BalancedPlaneLimit.of_rectangularLimit_of_uniform_slice_floor
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    E1.BalancedPlaneLimit :=
  E1.BalancedPlaneLimit.of_fullTorusLimit_of_probability_tendsto_one
    H.law H.torus_tendsto
    (tendsto_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
      S hε0 hε1 hsub hcond)

/-- If every column of a two-index real sequence tends to one, some diagonal
with first index tending to infinity also tends to one. The selected first
index depends on the columnwise rates; no uniformity is inferred. -/
private theorem exists_divergent_diagonal_tendsto_one
    (q : ℕ → ℕ → ℝ)
    (hq : ∀ l, Tendsto (fun m => q m l) atTop (𝓝 1)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun l => q (m l) l) atTop (𝓝 1) := by
  let good : ℕ → ℕ → Prop := fun l m =>
    l ≤ m ∧ dist (q m l) 1 < 1 / (l + 1)
  have hgood (l : ℕ) : ∃ m, good l m := by
    have hδ : (0 : ℝ) < 1 / (l + 1) := by positivity
    have hball : ∀ᶠ m in atTop, q m l ∈ Metric.ball (1 : ℝ) (1 / (l + 1)) :=
      (hq l) (Metric.ball_mem_nhds 1 hδ)
    have hev : ∀ᶠ m in atTop, good l m := by
      filter_upwards [eventually_ge_atTop l, hball] with m hlm hm
      exact ⟨hlm, hm⟩
    exact hev.exists
  let m : ℕ → ℕ := fun l => Nat.find (hgood l)
  have hm (l : ℕ) : good l (m l) := Nat.find_spec (hgood l)
  refine ⟨m, tendsto_atTop_mono (fun l => (hm l).1) tendsto_id, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun l => dist_nonneg) (fun l => (hm l).2.le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Fixed-transverse-size native slice floors imply high probability along an
accelerated diagonal. This is deliberately not a theorem about the prescribed
positive-even square diagonal. -/
theorem exists_accelerated_diagonal_rectBalancedProbability
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    (ε : ℕ → ℝ) (hε0 : ∀ l, 0 < ε l) (hε1 : ∀ l, ε l ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε l ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun l => rectBalancedProbability (m l + 1) (l + 1))
        atTop (𝓝 1) := by
  refine exists_divergent_diagonal_tendsto_one
    (fun m l => rectBalancedProbability (m + 1) (l + 1)) ?_
  intro l
  exact tendsto_rectBalancedProbability_of_slice_floor (l + 1)
    (fun m => S m l) (hε0 l) (hε1 l) (hcond · l) (hsub · l)

/-- High-probability conditioning on arbitrary pairs of native rectangular side
maps. The nonzero-denominator witnesses are retained pointwise; the high-
probability conclusion itself is not one of the hypotheses. -/
theorem tendsto_rectBalancedProbabilityMeasure_of_probability_tendsto_one
    {m l : ℕ → ℕ} (π : ProbabilityMeasure Environment)
    (hraw : Tendsto (fun k => rectProbability (m k) (l k)) atTop (𝓝 π))
    (hq : Tendsto (fun k => rectBalancedProbability (m k + 1) (l k + 1))
      atTop (𝓝 1))
    (hpos : ∀ k, (rectUniformMeasure (m k + 1) (l k + 1))
      {ω | RectBalanced ω} ≠ 0) :
    Tendsto (fun k => rectBalancedProbabilityMeasure
      (m k + 1) (l k + 1) (hpos k)) atTop (𝓝 π) := by
  apply tendsto_of_finiteArrowCylinder_tendsto
  intro C hC
  have hCmeas : MeasurableSet C :=
    (isClopen_of_mem_finiteArrowCylinders hC).1.measurableSet
  change Tendsto (fun k => (rectBalancedFiniteVolumeMeasure
    (m k + 1) (l k + 1)).real C) atTop
    (𝓝 ((π : Measure Environment).real C))
  have hrawC : Tendsto (fun k => (rectFiniteVolumeMeasure
      (m k + 1) (l k + 1)).real C) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
    simpa only [rectProbability_toMeasure] using
      (tendsto_probability_real_of_mem_finiteArrowCylinders hraw hC)
  let e : ℕ → ℝ := fun k => rectNonbalancedError (m k + 1) (l k + 1) C
  have hcomp : Tendsto (fun k =>
      1 - rectBalancedProbability (m k + 1) (l k + 1)) atTop (𝓝 0) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hone.sub hq
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero (fun k => measureReal_nonneg)
      (fun k => rectNonbalancedError_le_one_sub_probability
        (m k + 1) (l k + 1) C) hcomp
  have hdecomp (k : ℕ) :
      rectBalancedChargedProbability (m k + 1) (l k + 1) C =
        (rectFiniteVolumeMeasure (m k + 1) (l k + 1)).real C - e k :=
    rectCharged_eq_raw_sub_error (m k + 1) (l k + 1) hCmeas
  have hcharged : Tendsto (fun k => rectBalancedChargedProbability
      (m k + 1) (l k + 1) C) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
    have hsub' := hrawC.sub he
    simp only [sub_zero] at hsub'
    exact Filter.Tendsto.congr (fun k => (hdecomp k).symm) hsub'
  have hquot := hcharged.div hq one_ne_zero
  simp only [div_one] at hquot
  exact Filter.Tendsto.congr (fun k =>
    (rectBalancedFiniteVolumeMeasure_real_apply
      (m k + 1) (l k + 1) hCmeas).symm) hquot

/-- Fixed-transverse-size floors and the raw arbitrary-rectangle limit yield a
balanced weak limit along an accelerated diagonal. This is not the full E1
record: the selected horizontal side map is rate-dependent and no convergence
of the prescribed positive-even balanced sequence is asserted. -/
theorem exists_accelerated_diagonal_balancedLimit
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    (ε : ℕ → ℝ) (hε0 : ∀ l, 0 < ε l) (hε1 : ∀ l, ε l ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε l ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    ∃ m : ℕ → ℕ, ∃ hpos : ∀ l,
        (rectUniformMeasure (m l + 1) (l + 1)) {ω | RectBalanced ω} ≠ 0,
      Tendsto m atTop atTop ∧
      Tendsto (fun l => rectBalancedProbabilityMeasure
        (m l + 1) (l + 1) (hpos l)) atTop (𝓝 H.law) := by
  obtain ⟨m, hm, hq⟩ :=
    exists_accelerated_diagonal_rectBalancedProbability S ε hε0 hε1 hsub hcond
  have hp (l : ℕ) : 0 < rectBalancedProbability (m l + 1) (l + 1) := by
    apply rectBalancedProbability_pos_of_slice_floor
      (m l + 1) (l + 1) (S (m l) l) (hε0 l) (hε1 l) (hsub (m l) l)
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    exact hcond (m l) l 0 (by omega)
  let hpos : ∀ l, (rectUniformMeasure (m l + 1) (l + 1))
      {ω | RectBalanced ω} ≠ 0 :=
    fun l => (measureReal_ne_zero_iff).mp (hp l).ne'
  refine ⟨m, hpos, hm, ?_⟩
  exact tendsto_rectBalancedProbabilityMeasure_of_probability_tendsto_one
    H.law (H.tendsto_along hm tendsto_id) hq hpos

end

end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.rectBalancedProbability_square_finiteVolume
#print axioms SquareIce.TorusLimit.rectBalancedProbability_evenSquare
#print axioms SquareIce.TorusLimit.one_sub_pow_le_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
#print axioms SquareIce.TorusLimit.tendsto_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
#print axioms SquareIce.TorusLimit.balanced_tendsto_of_rectangularLimit_of_uniform_slice_floor
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_rectangularLimit_of_uniform_slice_floor
#print axioms SquareIce.TorusLimit.exists_accelerated_diagonal_rectBalancedProbability
#print axioms SquareIce.TorusLimit.tendsto_rectBalancedProbabilityMeasure_of_probability_tendsto_one
#print axioms SquareIce.TorusLimit.exists_accelerated_diagonal_balancedLimit
