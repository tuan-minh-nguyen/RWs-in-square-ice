/-
Conditional residual-count law and prefix independence for the rate-two clock.

This module consumes the independently checked pathwise dictionary in
`SquareIce.Probability.PostStraddleCount` (swarm member m2) and the new
root-only deconditioning module. It proves the one-interval reduction from a
law for the whole residual sequence; it does not assume that law itself.
-/
import SquareIce.Probability.IncrementDeconditioning
import SquareIce.Probability.PostStraddleCount

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart

/-- On one fixed straddle event, a law for the entire residual gap sequence
implies the law of `N_t - k`. The latter is precisely the interface consumed
by the unconditional deconditioning theorem. -/
theorem hasLaw_residual_conditional_of_whole_residual_law
    {s t : ℝ≥0} (_hs : 0 < s) (hst : s ≤ t) (k : ℕ)
    (hU : HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      canonicalGapMeasure rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]) :
    HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap t g - k)
      (poissonMeasure ((2 : ℝ≥0) * (t - s)))
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  let E := straddleEvent canonicalGap (s : ℝ) k
  let U : RateTwoClockSpace → RateTwoClockSpace :=
    fun g i ↦ postStraddleGap canonicalGap (s : ℝ) k i g
  have hcount : HasLaw (fun g ↦ count canonicalGap (t - s) (U g))
      (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw[|E] :=
    hasLaw_count_comp_of_hasLaw_canonicalGapMeasure hU (t - s)
  have hgood : ∀ᵐ g ∂rateTwoGapLaw[|E],
      SquareIce.FullPlaneWalk.ArrivalCount.GoodPath canonicalGap g :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath
        (P := rateTwoGapLaw) (T := canonicalGap) (r := (2 : ℝ≥0)) (by norm_num)
        hasLaw_rateTwoGap iIndepFun_rateTwoGap)
  have hE : MeasurableSet E := measurableSet_straddleEvent measurable_canonicalGap (s : ℝ) k
  apply hcount.congr
  filter_upwards [hgood, ae_cond_mem hE] with g hg hgE
  have hdict := count_sub_eq_postStraddleGap canonicalGap g hg s t hst k hgE
  rw [count_eq_of_mem_straddleEvent hg hgE] at hdict
  exact hdict

/-- Conditional independence of the actual increment from the complete gap
prefix, assuming independence from the entire residual sequence. The latter
is stronger than the existing one-time prefix/overshoot theorem and is left
explicit rather than inferred from it. -/
theorem indepFun_gapPrefix_increment_conditional_of_whole_residual
    {s t : ℝ≥0} (_hs : 0 < s) (hst : s ≤ t) (k : ℕ)
    (hU : IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]) :
    IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  let E := straddleEvent canonicalGap (s : ℝ) k
  let U : RateTwoClockSpace → RateTwoClockSpace :=
    fun g i ↦ postStraddleGap canonicalGap (s : ℝ) k i g
  have hcount : IndepFun (gapPrefix canonicalGap k)
      (fun g ↦ count canonicalGap (t - s) (U g)) rateTwoGapLaw[|E] :=
    indepFun_comp_canonicalCount hU (t - s)
  have hgood : ∀ᵐ g ∂rateTwoGapLaw[|E],
      SquareIce.FullPlaneWalk.ArrivalCount.GoodPath canonicalGap g :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath
        (P := rateTwoGapLaw) (T := canonicalGap) (r := (2 : ℝ≥0)) (by norm_num)
        hasLaw_rateTwoGap iIndepFun_rateTwoGap)
  have hE : MeasurableSet E := measurableSet_straddleEvent measurable_canonicalGap (s : ℝ) k
  apply hcount.congr Filter.EventuallyEq.rfl
  filter_upwards [hgood, ae_cond_mem hE] with g hg hgE
  exact (count_sub_eq_postStraddleGap canonicalGap g hg s t hst k hgE).symm

/-- Combined conditional one-interval package: exact Poisson law and
independence of the actual increment from the gap prefix. -/
theorem conditional_increment_law_and_gapPrefix_indep_of_whole_residual
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (k : ℕ)
    (hUlaw : HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      canonicalGapMeasure rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k])
    (hUindep : IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]) :
    HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
        (poissonMeasure ((2 : ℝ≥0) * (t - s)))
        rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] ∧
      IndepFun (gapPrefix canonicalGap k)
        (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
        rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  let E := straddleEvent canonicalGap (s : ℝ) k
  have hres := hasLaw_residual_conditional_of_whole_residual_law hs hst k hUlaw
  have hlaw : HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw[|E] := by
    apply hres.congr
    have hgood : ∀ᵐ g ∂rateTwoGapLaw[|E],
        SquareIce.FullPlaneWalk.ArrivalCount.GoodPath canonicalGap g :=
      ProbabilityTheory.cond_absolutelyContinuous.ae_le
        (SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath
          (P := rateTwoGapLaw) (T := canonicalGap) (r := (2 : ℝ≥0)) (by norm_num)
          hasLaw_rateTwoGap iIndepFun_rateTwoGap)
    filter_upwards [hgood,
      ae_cond_mem (measurableSet_straddleEvent measurable_canonicalGap (s : ℝ) k)]
      with g hg hgE
    rw [count_eq_of_mem_straddleEvent hg hgE]
  exact ⟨hlaw, indepFun_gapPrefix_increment_conditional_of_whole_residual hs hst k hUindep⟩

/-- The unconditional literal rate-two increment law from whole-residual laws
on every fixed straddle stratum. No independence premise is needed for this
scalar law; conditional prefix independence is proved separately above. -/
theorem hasLaw_rateTwo_count_sub_of_whole_residual_law
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (hU : ∀ k, HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      canonicalGapMeasure rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]) :
    HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw := by
  apply hasLaw_rateTwo_count_sub_of_conditional_stratified hs hst
  intro k
  exact hasLaw_residual_conditional_of_whole_residual_law hs hst k (hU k)

/-- Same reduction from the coordinatewise conclusion of the post-straddle
IID-future programme: independent exponential marginals are assembled here
into the whole-product law, rather than silently assumed. -/
theorem hasLaw_rateTwo_count_sub_of_independent_residual_marginals
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (hUmarg : ∀ k i, HasLaw
      (fun g : RateTwoClockSpace ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      (expMeasure (2 : ℝ)) rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k])
    (hUindep : ∀ k, iIndepFun
      (fun (i : ℕ) (g : RateTwoClockSpace) ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]) :
    HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw := by
  apply hasLaw_rateTwo_count_sub_of_whole_residual_law hs hst
  intro k
  exact hasLaw_canonicalGapMeasure_of_independent_marginals (hUmarg k) (hUindep k)

end SquareIce.FixedTimePoisson.IncrementDeconditioning
