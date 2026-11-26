import SquareIce.TorusLimit.OrderedBalancedSliceEstimate
import SquareIce.TorusLimit.BalancedCenteredDensityComparisonClient
import SquareIce.SixVertexBridge

/-!
# An actual two-slice client on the square-ice two-torus

The checkerboard and its global reversal are two distinct balanced states.
Using them successively gives conditional success probability `1/18` on the
first attempt and `1/17` on the second, so the common floor is `1/18`.  The
resulting two-slice lower bound is `35/324`.  The exact balanced probability
on this finite torus is `10/18 = 5/9`.

This is deliberately a finite native client, not an asymptotic or QIP claim.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.OrderedBalancedSliceEstimate.Client

open InfiniteVolume OrderedBalancedSliceEstimate
open SquareIce.Environment.Torus.SixVertexBridge

noncomputable section

/-- The native square-ice two-torus has eighteen configurations. -/
theorem card_iceEnvironment_two : Fintype.card (IceEnvironment 2) = 18 := by
  rw [card_iceEnvironment_filter 1]
  decide

/-- The rectangular two-torus has the same cardinality, by the native square
configuration equivalence. -/
theorem card_rectIceEnvironment_two : Fintype.card (RectIceEnvironment 2 2) = 18 := by
  rw [Fintype.card_congr (squareIceEnvironmentEquiv 2), card_iceEnvironment_two]

/-- The rectangular balanced two-torus has ten configurations, by the same
square equivalence and the existing native sector computation. -/
theorem card_rectBalancedEnvironment_two :
    Fintype.card (RectBalancedEnvironment 2 2) = 10 := by
  let e : RectBalancedEnvironment 2 2 ≃ BalancedEnvironment 2 :=
    Equiv.subtypeEquiv (squareIceEnvironmentEquiv 2)
      (fun ω => rectBalanced_square_iff ω)
  rw [Fintype.card_congr e, card_balancedEnvironment_two]

/-- Exact balanced probability on the actual unconditioned two-torus. -/
theorem rectBalancedProbability_two : rectBalancedProbability 2 2 = 5 / 9 := by
  rw [rectBalancedProbability_eq_card, card_rectBalancedEnvironment_two,
    card_rectIceEnvironment_two]
  norm_num

/-- The checkerboard, transported to the native rectangular carrier. -/
noncomputable def twoTorusSample : RectIceEnvironment 2 2 :=
  (squareIceEnvironmentEquiv 2).symm (checkerEnvironment 2)

@[simp] theorem square_twoTorusSample :
    squareIceEnvironmentEquiv 2 twoTorusSample = checkerEnvironment 2 :=
  Equiv.apply_symm_apply _ _

/-- The checkerboard is rectangular-balanced. -/
theorem twoTorusSample_balanced : RectBalanced twoTorusSample := by
  apply (rectBalanced_square_iff twoTorusSample).mp
  rw [square_twoTorusSample]
  exact (checker_zeroWinding 1).1

/-- Global reversal also gives a rectangular-balanced state. -/
theorem reverse_twoTorusSample_balanced : RectBalanced (rectReverse twoTorusSample) := by
  apply (rectBalanced_square_iff _).mp
  rw [squareIceEnvironmentEquiv_reverse, square_twoTorusSample]
  exact (zeroWinding_reverse _ (checker_zeroWinding 1)).1

/-- Reversal produces a genuinely different sample. -/
theorem reverse_twoTorusSample_ne : rectReverse twoTorusSample ≠ twoTorusSample := by
  intro h
  have hs := congrArg (fun ω : RectIceEnvironment 2 2 =>
    squareIceEnvironmentEquiv 2 ω) h
  simp only [squareIceEnvironmentEquiv_reverse, square_twoTorusSample] at hs
  have ha := congrArg (fun ω : IceEnvironment 2 => ω.1.arrow 0 0) hs
  norm_num [checkerEnvironment, checkerConfiguration,
    SquareIce.TorusLimit.reverse, SquareIce.TorusLimit.reverseConfiguration,
    arrowFlip] at ha
  cases ha

/-- Each of the two states has mass exactly `1/18`. -/
theorem twoTorusSample_real_mass :
    (rectUniformMeasure 2 2).real {twoTorusSample} = 1 / 18 := by
  rw [Measure.real_def, rectUniformMeasure_singleton, card_rectIceEnvironment_two]
  norm_num

/-- The same exact mass for the reversed state. -/
theorem reverse_twoTorusSample_real_mass :
    (rectUniformMeasure 2 2).real {rectReverse twoTorusSample} = 1 / 18 := by
  rw [Measure.real_def, rectUniformMeasure_singleton, card_rectIceEnvironment_two]
  norm_num

/-- Two slices, followed by the empty family (which is irrelevant to the
finite two-attempt estimate). -/
def twoTorusSamples (n : ℕ) : Set (RectIceEnvironment 2 2) :=
  if n = 0 then {twoTorusSample}
  else if n = 1 then {rectReverse twoTorusSample}
  else ∅

@[simp] theorem twoTorusSamples_zero :
    twoTorusSamples 0 = {twoTorusSample} := by simp [twoTorusSamples]

@[simp] theorem twoTorusSamples_one :
    twoTorusSamples 1 = {rectReverse twoTorusSample} := by simp [twoTorusSamples]

/-- Before the second slice, exactly the first singleton has failed. -/
theorem sliceUnion_twoTorusSamples_one :
    sliceUnion twoTorusSamples 1 = {twoTorusSample} := by
  rw [show 1 = 0 + 1 by omega, sliceUnion_succ, sliceUnion_zero,
    twoTorusSamples_zero, Set.empty_union]

/-- Every proposed slice is contained in the actual balanced event. -/
theorem twoTorusSamples_subset_balanced :
    ∀ n, twoTorusSamples n ⊆ {ω | RectBalanced ω} := by
  intro n x hx
  change RectBalanced x
  by_cases h0 : n = 0
  · subst n
    have hx' : x = twoTorusSample := by simpa using hx
    simpa [hx'] using twoTorusSample_balanced
  by_cases h1 : n = 1
  · subst n
    have hx' : x = rectReverse twoTorusSample := by simpa [twoTorusSamples, h0] using hx
    simpa [hx'] using reverse_twoTorusSample_balanced
  · simp [twoTorusSamples, h0, h1] at hx

/-- The two actual attempts have the common conditional floor `1/18`.
The second conditional probability is in fact `1/17`, since the reversed
sample cannot occur when the original sample has failed. -/
theorem twoTorusSamples_cond_floor : ∀ k < 2,
    (1 / 18 : ℝ) ≤
      ((rectUniformMeasure 2 2)[|(sliceUnion twoTorusSamples k)ᶜ]).real
        (twoTorusSamples k) := by
  intro k hk
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · rw [sliceUnion_zero, Set.compl_empty, ProbabilityTheory.cond_univ,
      twoTorusSamples_zero, twoTorusSample_real_mass]
  · rw [sliceUnion_twoTorusSamples_one, twoTorusSamples_one]
    have hprod := congrArg ENNReal.toReal
      (ProbabilityTheory.cond_mul_eq_inter (measurableSet_singleton twoTorusSample).compl
        {rectReverse twoTorusSample} (rectUniformMeasure 2 2))
    simp only [ENNReal.toReal_mul] at hprod
    change ((rectUniformMeasure 2 2)[|{twoTorusSample}ᶜ]).real
        {rectReverse twoTorusSample} *
      (rectUniformMeasure 2 2).real {twoTorusSample}ᶜ =
        (rectUniformMeasure 2 2).real
          ({twoTorusSample}ᶜ ∩ {rectReverse twoTorusSample}) at hprod
    have hinter : ({twoTorusSample}ᶜ ∩ {rectReverse twoTorusSample} :
        Set (RectIceEnvironment 2 2)) = {rectReverse twoTorusSample} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · exact fun hx => hx.2
      · intro hx
        subst x
        exact ⟨reverse_twoTorusSample_ne, rfl⟩
    rw [hinter, reverse_twoTorusSample_real_mass,
      measureReal_compl (measurableSet_singleton twoTorusSample),
      twoTorusSample_real_mass] at hprod
    norm_num at hprod ⊢
    nlinarith

/-- The two-slice estimate is a genuine nonzero lower bound on the actual
balanced probability of the native square-ice two-torus. -/
theorem twoTorus_twoSlice_lower_bound :
    (35 / 324 : ℝ) ≤ rectBalancedProbability 2 2 := by
  have h := one_sub_pow_le_rectBalancedProbability 2 2 twoTorusSamples
    (ε := 1 / 18) (by norm_num) twoTorusSamples_subset_balanced 2
    twoTorusSamples_cond_floor
  norm_num at h ⊢
  exact h

/-- The finite lower bound is weaker than the independently computed exact
value, providing a direct consistency check rather than a tautological
probability upper bound. -/
theorem twoTorus_twoSlice_lt_exact :
    (35 / 324 : ℝ) < 5 / 9 := by norm_num

end

end SquareIce.TorusLimit.OrderedBalancedSliceEstimate.Client
