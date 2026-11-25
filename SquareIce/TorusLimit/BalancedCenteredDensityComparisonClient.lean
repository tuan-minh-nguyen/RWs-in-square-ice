import SquareIce.TorusLimit.BalancedCenteredDensityComparison
import SquareIce.TorusLimit.DCHLRRCenteredComparisonClient
import SquareIce.SixVertexBothWindingNormalizedBridgeClient

/-!
# Charged two-torus client for balanced centred density comparison

On the native two-torus there are ten configurations in either one-sided
winding sector and six with both winding constraints.  Hence the balanced
probability of the additional horizontal-zero-winding event is exactly `3/5`,
not one.  The antipodal both-zero-winding second moment is `4/3`, so its charged
contribution to the balanced second moment is exactly `4/5`.  The remaining
`Q` is retained explicitly in the final upper-gap identity.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexWeightedBridge
open SquareIce.Environment.Torus.SixVertexWindingDictionary

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact
open Classical

noncomputable section

/-- The literal unit-weight vertical-half partition function at size two. -/
theorem twoTorusVerticalHalfPartitionFunction :
    Z6Vn 1 2 2 1 = 10 := by
  unfold Z6Vn
  simp only [SixVertexWeightedBridge.w6V1, SixVertexWeightedBridge.w6V_one_eq_indicator]
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.univ.filter fun ω : ArrowConfig 2 2 => ω.absUp = 2 / 2).filter
        (fun ω => ω.IceRule) =
      Finset.univ.filter (fun ω : ArrowConfig 2 2 => ω.IceRule ∧ ω.absUp = 2 / 2) := by
    ext ω
    simp [and_comm]
  rw [hfilter]
  have hcard :
      (Finset.univ.filter fun ω : ArrowConfig 2 2 =>
        ω.IceRule ∧ ω.absUp = 2 / 2).card = 10 := by
    decide
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  norm_num

/-- The balanced two-torus state space has ten configurations. -/
theorem card_balancedEnvironment_two :
    Fintype.card (BalancedEnvironment 2) = 10 := by
  have h := Z6Vn_unit_half_eq_card_balanced 2 (by decide)
  norm_num [twoTorusVerticalHalfPartitionFunction] at h
  exact_mod_cast h.symm

/-- The additional horizontal-zero-winding event is genuinely charged by the
balanced two-torus law, with probability exactly `3/5`. -/
theorem twoTorusBalancedHorizontalPeriodProbability :
    balancedHorizontalPeriodProbability 0 = 3 / 5 := by
  norm_num [balancedHorizontalPeriodProbability_eq_card,
    card_balancedEnvironment_two, card_zeroWindingEnvironment_two]

/-- Its complementary winding event also has positive mass, exactly `2/5`. -/
theorem twoTorusBalancedHorizontalPeriodComplementProbability :
    (balancedProbability 0 : Measure Environment).real
      (horizontalPeriodZero (2 * (0 + 1)))ᶜ = 2 / 5 := by
  rw [measureReal_compl
    (measurableSet_horizontalPeriodZero (2 * (0 + 1))), probReal_univ]
  change 1 - balancedHorizontalPeriodProbability 0 = 2 / 5
  rw [twoTorusBalancedHorizontalPeriodProbability]
  norm_num

/-- The both-zero-winding second moment at the full-plane antipodal
representative is the existing exact two-torus value `4/3`. -/
theorem twoTorusAntipodalZeroWindingHeightSecondMoment :
    zeroWindingHeightSecondMoment 0 (0, 0) (1, 1) = 4 / 3 := by
  rw [zeroWindingHeightSecondMoment_eq_torusHeightSecondAverage]
  norm_num only [Nat.zero_add, mul_one]
  simpa [centeredTwoTorusOrigin, centeredTwoTorusAntipode, vertexMod] using
    twoTorusAntipodalSecondAverage

/-- Exact charged antipodal contribution: `p * Z = (3/5) * (4/3) = 4/5`. -/
theorem twoTorusAntipodalChargedSecondMoment :
    balancedHorizontalPeriodChargedSecondMoment 0 (0, 0) (1, 1) = 4 / 5 := by
  rw [← balancedHorizontalPeriodChargedSecondMoment_eq,
    twoTorusBalancedHorizontalPeriodProbability,
    twoTorusAntipodalZeroWindingHeightSecondMoment]
  norm_num

/-- The same exact value is obtained from the genuinely centred conditional
zero-winding moment, by reversal. -/
theorem twoTorusAntipodalCenteredChargedSecondMoment :
    balancedHorizontalPeriodProbability 0 *
      centeredHeightSecondMoment (zeroWindingProbability 0 : Measure Environment)
        (0, 0) (1, 1) = 4 / 5 := by
  rw [zeroWinding_centeredHeightSecondMoment_eq_raw,
    twoTorusBalancedHorizontalPeriodProbability,
    twoTorusAntipodalZeroWindingHeightSecondMoment]
  norm_num

/-- Exact two-torus upper-gap identity.  The unconditioned balanced antipodal
second moment is not asserted to equal `4/5`: the full complementary integral
`Q` remains on the right. -/
theorem twoTorusAntipodalBalancedSecondMoment_gap :
    balancedHeightSecondMoment 0 (0, 0) (1, 1) =
      4 / 5 + balancedHorizontalPeriodComplementSecondMoment 0 (0, 0) (1, 1) := by
  rw [balancedHeightSecondMoment_eq_charged_add_complement,
    twoTorusBalancedHorizontalPeriodProbability,
    twoTorusAntipodalZeroWindingHeightSecondMoment]
  norm_num

/-- The retained complementary term in the preceding identity is nonnegative. -/
theorem twoTorusAntipodalComplementSecondMoment_nonneg :
    0 ≤ balancedHorizontalPeriodComplementSecondMoment 0 (0, 0) (1, 1) :=
  balancedHorizontalPeriodComplementSecondMoment_nonneg 0 (0, 0) (1, 1)

end
end SquareIce.TorusLimit
