/-
Successive renewal decomposition: the whole post-straddle future is independent of
an arbitrary measurable statistic of the strict gap prefix.

Using the conditional product law in `ResidualFuture`, we prove independence
of the increments of the counting process on disjoint time intervals.
-/
import SquareIce.Probability.Stopping.CanonicalIndependentIncrement
import SquareIce.Probability.Poisson.AEIncrementClockBridge
import SquareIce.Probability.Poisson.FiniteIncrementComposition

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart

/-- Independence of the past and the residual gaps for the rate-two clock. -/
theorem indepFun_actual_rateTwo_gapPrefix_futureGap_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IndepFun (gapPrefix canonicalGap k) (fun g i ↦ futureGap canonicalGap s k i g)
      rateTwoGapLaw[|straddleEvent canonicalGap s k] := by
  exact indepFun_gapPrefix_futureGap_cond_straddle (by norm_num) hs
    measurable_canonicalGap hasLaw_rateTwoGap iIndepFun_rateTwoGap k

/-- The conditional independence input left abstract in the root's residual
increment module is now discharged for the actual post-straddle dictionary. -/
theorem indepFun_actual_gapPrefix_postStraddleGap_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IndepFun (gapPrefix canonicalGap k)
      (fun g i ↦ postStraddleGap canonicalGap s k i g)
      rateTwoGapLaw[|straddleEvent canonicalGap s k] := by
  rw [postStraddleGap_eq_futureGap]
  exact indepFun_actual_rateTwo_gapPrefix_futureGap_cond_straddle hs k

/-- Exact joint law of an arbitrary past-prefix statistic and the entire
post-straddle residual on the actual rate-two clock. -/
theorem hasLaw_actual_rateTwo_prefixStatistic_futureGap_cond_straddle
    {𝓧 : Type*} [MeasurableSpace 𝓧] {s : ℝ} (hs : 0 < s) (k : ℕ)
    (F : (↥(Finset.range k) → ℝ) → 𝓧) (hF : Measurable F) :
    let Q := rateTwoGapLaw[|straddleEvent canonicalGap s k]
    HasLaw (fun g ↦ (F (gapPrefix canonicalGap k g), fun i ↦ futureGap canonicalGap s k i g))
      ((Q.map (fun g ↦ F (gapPrefix canonicalGap k g))).prod rateTwoGapLaw) Q := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap s k]
  have hX : HasLaw (fun g ↦ F (gapPrefix canonicalGap k g))
      (Q.map (fun g ↦ F (gapPrefix canonicalGap k g))) Q :=
    ⟨(hF.comp (measurable_gapPrefix measurable_canonicalGap k)).aemeasurable, rfl⟩
  have hindep : IndepFun (fun g ↦ F (gapPrefix canonicalGap k g))
      (fun g i ↦ futureGap canonicalGap s k i g) Q := by
    exact indepFun_prefixStatistic_futureGap_cond_straddle (by norm_num) hs
      measurable_canonicalGap hasLaw_rateTwoGap iIndepFun_rateTwoGap k F hF
  exact hindep.hasLaw_prod hX (hasLaw_actual_rateTwo_futureGap_cond_straddle hs k)

/-- Conditional independence of the strict prefix from the literal final
interval increment, including the original Nat subtraction. -/
theorem indepFun_actual_gapPrefix_countIncrement_cond_straddle
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
    IndepFun (gapPrefix canonicalGap k)
      (fun g ↦ count canonicalGap t g - count canonicalGap s g)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  apply indepFun_gapPrefix_increment_conditional_of_whole_residual hs hst k
  exact indepFun_actual_gapPrefix_postStraddleGap_cond_straddle hs k

/-- Full conditional joint law of the strict prefix and the actual final
interval count.  The second factor is Poisson with the deterministic duration
parameter; no AE holding or independent-increment premise is used. -/
theorem hasLaw_actual_gapPrefix_countIncrement_cond_straddle
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
    let Q := rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]
    HasLaw (fun g ↦ (gapPrefix canonicalGap k g,
      count canonicalGap t g - count canonicalGap s g))
      ((Q.map (gapPrefix canonicalGap k)).prod (poissonMeasure ((2 : ℝ≥0) * (t - s)))) Q := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]
  have hUlaw : HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      canonicalGapMeasure Q := by
    rw [postStraddleGap_eq_futureGap]
    exact hasLaw_actual_rateTwo_futureGap_cond_straddle hs k
  have hUindep : IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g) Q :=
    indepFun_actual_gapPrefix_postStraddleGap_cond_straddle hs k
  have hpack := conditional_increment_law_and_gapPrefix_indep_of_whole_residual
    hs hst k hUlaw hUindep
  have hX : HasLaw (gapPrefix canonicalGap k) (Q.map (gapPrefix canonicalGap k)) Q :=
    ⟨(measurable_gapPrefix measurable_canonicalGap k).aemeasurable, rfl⟩
  exact hpack.2.hasLaw_prod hX hpack.1

/-- The whole vector of earlier consecutive increments, reconstructed from a
strict prefix. -/
noncomputable def prefixIncrementVector (k : ℕ) (v : ↥(Finset.range k) → ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) (j : Fin n) : ℕ :=
  prefixCount k v (t (j.1 + 1)) - prefixCount k v (t j.1)

lemma measurable_prefixIncrementVector (k n : ℕ) (t : ℕ → ℝ≥0) :
    Measurable (fun v : ↥(Finset.range k) → ℝ ↦ prefixIncrementVector k v t n) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_prefixCount k (t (j.1 + 1))).sub (measurable_prefixCount k (t j.1))

/-- On each fixed straddle, the entire vector of all previous increments is
independent of the actual last interval increment.  The left vector is not
merely coordinated separately on `k`; the joint straddle is retained. -/
theorem indepFun_actual_incrementVector_countIncrement_cond_straddle
    {t : ℕ → ℝ≥0} (ht : Monotone t) {n : ℕ} (hs : 0 < t n) (k : ℕ) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k] := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k]
  have hst : t n ≤ t (n + 1) := ht (Nat.le_succ n)
  have hstat : IndepFun
      (fun ω ↦ prefixIncrementVector k (gapPrefix canonicalGap k ω) t n)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω) Q := by
    simpa only [Function.comp_def, id_eq] using
      (indepFun_actual_gapPrefix_countIncrement_cond_straddle hs hst k).comp
        (measurable_prefixIncrementVector k n t) measurable_id
  have hgood0 : ∀ᵐ g ∂rateTwoGapLaw, GoodPath canonicalGap g :=
    SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath
      (P := rateTwoGapLaw) (T := canonicalGap) (r := (2 : ℝ≥0)) (by norm_num)
      hasLaw_rateTwoGap iIndepFun_rateTwoGap
  have hgood : ∀ᵐ g ∂Q, GoodPath canonicalGap g :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hgood0
  have hE : MeasurableSet (straddleEvent canonicalGap (t n : ℝ) k) :=
    measurableSet_straddleEvent measurable_canonicalGap (t n : ℝ) k
  refine hstat.congr ?_ Filter.EventuallyEq.rfl
  filter_upwards [hgood, ae_cond_mem hE] with g hg hgE
  funext j
  have hj : t j.1 ≤ t n := ht (Nat.le_of_lt j.2)
  have hjsucc : t (j.1 + 1) ≤ t n := ht j.2
  have h₁ := count_eq_prefixCount_of_mem_straddle canonicalGap g hg hj k hgE
  have h₂ := count_eq_prefixCount_of_mem_straddle canonicalGap g hg hjsucc k hgE
  change prefixCount k (gapPrefix canonicalGap k g) (t (j.1 + 1)) -
      prefixCount k (gapPrefix canonicalGap k g) (t j.1) = _
  rw [← h₁, ← h₂]

/-- Common conditional Poisson law for the literal last increment. -/
theorem hasLaw_actual_countIncrement_cond_straddle
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
    HasLaw (fun g ↦ count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s)))
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]
  have hUlaw : HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      canonicalGapMeasure Q := by
    rw [postStraddleGap_eq_futureGap]
    exact hasLaw_actual_rateTwo_futureGap_cond_straddle hs k
  have hUindep : IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g) Q :=
    indepFun_actual_gapPrefix_postStraddleGap_cond_straddle hs k
  exact (conditional_increment_law_and_gapPrefix_indep_of_whole_residual
    hs hst k hUlaw hUindep).1

/-- Decondition the simultaneous straddle/past-vector decomposition.  The
common conditional law of the last increment is essential: it prevents the
conditional partition indices from remaining in the conclusion. -/
theorem indepFun_canonicalCount_incrementVector_final
    {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) (hs : 0 < t n) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      rateTwoGapLaw := by
  let E : ℕ → Set RateTwoClockSpace := fun k ↦ straddleEvent canonicalGap (t n : ℝ) k
  have hgood : ∀ᵐ g ∂rateTwoGapLaw, GoodPath canonicalGap g :=
    SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath
      (P := rateTwoGapLaw) (T := canonicalGap) (r := (2 : ℝ≥0)) (by norm_num)
      hasLaw_rateTwoGap iIndepFun_rateTwoGap
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_straddleEvent measurable_canonicalGap (t n : ℝ) k
  have hdisjoint : Pairwise (Function.onFun (AEDisjoint rateTwoGapLaw) E) := by
    intro i j hij
    change AEDisjoint rateTwoGapLaw (E i) (E j)
    rw [AEDisjoint]
    apply measure_mono_null_ae (t := ∅) ?_ measure_empty
    filter_upwards [hgood] with g hg
    rintro ⟨hi, hj⟩
    have hci := count_eq_of_mem_straddleEvent hg hi
    have hcj := count_eq_of_mem_straddleEvent hg hj
    exact hij (hci.symm.trans hcj)
  have hcover : ∀ᵐ g ∂rateTwoGapLaw, g ∈ ⋃ k, E k := by
    filter_upwards [hgood] with g hg
    exact mem_iUnion_straddleEvent hg (t n)
  have hX : Measurable
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω) :=
    measurable_pi_lambda _ (fun j ↦ (measurable_canonicalCount _).sub (measurable_canonicalCount _))
  have hY : Measurable
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω) :=
    (measurable_canonicalCount _).sub (measurable_canonicalCount _)
  have hst : t n ≤ t (n + 1) := ht (Nat.le_succ n)
  exact indepFun_of_conditional_aePartition
    (ν := poissonMeasure ((2 : ℝ≥0) * (t (n + 1) - t n))) (E := E)
    hX hY hE hdisjoint hcover
    (fun k _hk ↦ hasLaw_actual_countIncrement_cond_straddle hs hst k)
    (fun k _hk ↦ indepFun_actual_incrementVector_countIncrement_cond_straddle ht hs k)

/-- Independence of the last increment from all preceding increments.
At a zero left endpoint every preceding increment is zero; otherwise the
countable straddle decomposition applies. -/
theorem indepFun_canonicalCount_prefix_increments
    (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      canonicalGapMeasure := by
  change IndepFun
    (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
    (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
    rateTwoGapLaw
  by_cases hz : t n = 0
  · have hzero :
        (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω) =
          (fun _ _ ↦ 0) := by
      funext ω j
      have hj : t j.1 = 0 := by
        exact le_antisymm ((ht (Nat.le_of_lt j.2)).trans_eq hz) bot_le
      have hjs : t (j.1 + 1) = 0 := by
        exact le_antisymm ((ht j.2).trans_eq hz) bot_le
      change count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω = 0
      rw [hj, hjs, Nat.sub_self]
    rw [hzero]
    exact indepFun_const_left _ _
  · exact indepFun_canonicalCount_incrementVector_final ht n (pos_iff_ne_zero.mpr hz)

/-- **Independent increments of the literal canonical rate-two count.**  This
uses no hypothesis corresponding to the former `hseq`; it is obtained from the
whole-residual renewal factorisation and the exact finite-prefix dictionary. -/
theorem hasIndepIncrements_actual_rateTwo_canonicalCount :
    HasIndepIncrements (fun t (g : RateTwoClockSpace) ↦ count canonicalGap t g)
      rateTwoGapLaw := by
  apply hasIndepIncrements_canonicalCount_of_indepFun_prefix
  intro t ht n
  exact indepFun_canonicalCount_prefix_increments t ht n

end SquareIce.FixedTimePoisson.IncrementDeconditioning

namespace SquareIce.FullPlaneWalk.ClockBridge

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- The AE cadlag realization inherits the proved canonical independent
increments; no arrival-index-only statement is involved. -/
theorem hasIndepIncrements_actual_rateTwo_realizedCount :
    HasIndepIncrements (fun t (g : RateTwoClockSpace) ↦ realizedCount g t)
      rateTwoGapLaw :=
  hasIndepIncrements_realizedCount_iff.mpr hasIndepIncrements_actual_rateTwo_canonicalCount

/-- Explicit quenched clock/skeleton product specialization.  This remains a
statement about the count clock, not yet a spatial-process FCLT. -/
theorem hasIndepIncrements_actual_quenchedRealizedCount
    (ω : Environment) (start : Lattice) :
    HasIndepIncrements (fun t (z : RateTwoClockSpace × (ℕ → Choice)) ↦
      realizedCount z.1 t) (independentQuenchedLaw ω start) :=
  hasIndepIncrements_quenchedRealizedCount_of_canonical ω start
    hasIndepIncrements_actual_rateTwo_canonicalCount

end SquareIce.FullPlaneWalk.ClockBridge

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.PoissonRestart

/-- Full conditional joint law of the entire past increment vector and the
actual last count.  The first marginal is retained as the joint vector law;
no assertion that its coordinates are conditionally independent is smuggled in. -/
theorem hasLaw_actual_incrementVector_countIncrement_cond_straddle
    {t : ℕ → ℝ≥0} (ht : Monotone t) {n : ℕ} (hs : 0 < t n) (k : ℕ) :
    let Q := rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k]
    HasLaw (fun ω ↦ ((fun (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω),
      count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω))
      ((Q.map (fun ω (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)).prod
        (poissonMeasure ((2 : ℝ≥0) * (t (n + 1) - t n)))) Q := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k]
  have hX : HasLaw
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (Q.map (fun ω (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)) Q :=
    ⟨(measurable_pi_lambda _ (fun j ↦
      (measurable_canonicalCount _).sub (measurable_canonicalCount _))).aemeasurable, rfl⟩
  exact (indepFun_actual_incrementVector_countIncrement_cond_straddle ht hs k).hasLaw_prod
    hX (hasLaw_actual_countIncrement_cond_straddle hs (ht (Nat.le_succ n)) k)

/-- Unconditioned exact past-vector/final-count product law for a positive
left endpoint.  The previous coordinates remain coupled through their actual
joint pushforward law. -/
theorem hasLaw_canonicalCount_incrementVector_final
    {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) (hs : 0 < t n) :
    HasLaw (fun ω ↦ ((fun (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω),
      count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω))
      ((rateTwoGapLaw.map (fun ω (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)).prod
        (poissonMeasure ((2 : ℝ≥0) * (t (n + 1) - t n)))) rateTwoGapLaw := by
  have hX : HasLaw
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (rateTwoGapLaw.map (fun ω (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)) rateTwoGapLaw :=
    ⟨(measurable_pi_lambda _ (fun j ↦
      (measurable_canonicalCount _).sub (measurable_canonicalCount _))).aemeasurable, rfl⟩
  exact (indepFun_canonicalCount_incrementVector_final ht n hs).hasLaw_prod hX
    (hasLaw_canonical_count_sub_of_actual_residual_law hs (ht (Nat.le_succ n)))

end SquareIce.FixedTimePoisson.IncrementDeconditioning
