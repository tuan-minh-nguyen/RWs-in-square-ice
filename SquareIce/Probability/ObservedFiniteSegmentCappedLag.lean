/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentMoments

set_option pp.fullNames true
set_option maxHeartbeats 1000000

/-!
# Capped residual holding and the unfinished-lag bracket

At a positive-count real-time straddle, residual coordinate zero is the holding
time in the current observed state.  For a further deterministic lag `h`, its
actual current-state occupation is `min g h`; the unfinished part is
`max (g - h) 0`.  This file computes their exponential moments and, crucially,
the mixed centred second moment.  That term is generally nonzero and is not
removed by memorylessness.

The prediction convention is the same as `ObservedFiniteSegmentMoments`:
condition on the proper completed `realTimePast`.  At segment length zero,
observed spatial coordinate zero is the current state before the next choice.
No optional sampling or natural-path adaptedness beyond this explicit sigma
algebra is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.CappedLag

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.PoissonRestart

local instance rateTwoExpProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- The current-state holding duration, censored at further natural time `h`. -/
def cappedHolding (h r : ℝ) : ℝ := min r h

/-- The part of the residual holding duration which remains after lag `h`. -/
def unfinishedLag (h r : ℝ) : ℝ := max (r - h) 0

/-- Mean of the capped rate-two residual holding duration. -/
def cappedHoldingMean (h : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * h))) / 2

/-- Mean of the unfinished positive overshoot beyond lag `h`. -/
def unfinishedLagMean (h : ℝ) : ℝ :=
  Real.exp (-(2 * h)) / 2

/-- Centred capped current-state holding duration. -/
def cappedHoldingInnovation (h r : ℝ) : ℝ :=
  cappedHolding h r - cappedHoldingMean h

/-- Centred unfinished overshoot beyond lag `h`. -/
def unfinishedLagInnovation (h r : ℝ) : ℝ :=
  unfinishedLag h r - unfinishedLagMean h

/-- Exact second moment of `cappedHoldingInnovation`. -/
def cappedHoldingBracket (h : ℝ) : ℝ :=
  1 / 4 - h * Real.exp (-(2 * h)) - (Real.exp (-(2 * h))) ^ 2 / 4

/-- Exact second moment of `unfinishedLagInnovation`. -/
def unfinishedLagBracket (h : ℝ) : ℝ :=
  Real.exp (-(2 * h)) / 2 - (Real.exp (-(2 * h))) ^ 2 / 4

/-- Exact mixed second moment of the capped and unfinished innovations. -/
def cappedUnfinishedCrossBracket (h : ℝ) : ℝ :=
  Real.exp (-(2 * h)) / 2 * (h - cappedHoldingMean h)

@[simp] lemma cappedHoldingMean_add_unfinishedLagMean (h : ℝ) :
    cappedHoldingMean h + unfinishedLagMean h = 1 / 2 := by
  unfold cappedHoldingMean unfinishedLagMean
  ring

lemma measurable_cappedHolding (h : ℝ) : Measurable (cappedHolding h) := by
  exact measurable_id.min measurable_const

lemma measurable_unfinishedLag (h : ℝ) : Measurable (unfinishedLag h) := by
  exact (measurable_id.sub measurable_const).max measurable_const

lemma measurable_cappedHoldingInnovation (h : ℝ) :
    Measurable (cappedHoldingInnovation h) :=
  (measurable_cappedHolding h).sub measurable_const

lemma measurable_unfinishedLagInnovation (h : ℝ) :
    Measurable (unfinishedLagInnovation h) :=
  (measurable_unfinishedLag h).sub measurable_const

/-- Endpoint decomposition of the original residual gap. -/
lemma cappedHolding_add_unfinishedLag (h r : ℝ) :
    cappedHolding h r + unfinishedLag h r = r := by
  rcases le_total r h with hr | hr
  · simp [cappedHolding, unfinishedLag, min_eq_left hr,
      max_eq_right (sub_nonpos.mpr hr)]
  · simp [cappedHolding, unfinishedLag, min_eq_right hr,
      max_eq_left (sub_nonneg.mpr hr)]

lemma cappedHolding_eq_sub_unfinishedLag (h r : ℝ) :
    cappedHolding h r = r - unfinishedLag h r := by
  have he := cappedHolding_add_unfinishedLag h r
  linarith

/-- The compensation sign is the original full-gap centre minus one half. -/
lemma rateTwoCenteredResidual_eq_capped_add_unfinished (h r : ℝ) :
    rateTwoCenteredResidual r =
      cappedHoldingInnovation h r + unfinishedLagInnovation h r := by
  have he := cappedHolding_add_unfinishedLag h r
  have hm := cappedHoldingMean_add_unfinishedLagMean h
  unfold rateTwoCenteredResidual cappedHoldingInnovation unfinishedLagInnovation
  linarith

/-- Integrability of the identity in every `L²` exponential-moment argument. -/
private lemma memLp_id_rateTwo : MemLp id 2 (expMeasure (2 : ℝ)) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  simpa only [id_eq] using
    (SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2)

lemma memLp_unfinishedLag (h : ℝ) :
    MemLp (unfinishedLag h) 2 (expMeasure (2 : ℝ)) := by
  have hsub : MemLp (fun r : ℝ => r - h) 2 (expMeasure (2 : ℝ)) :=
    memLp_id_rateTwo.sub (memLp_const h)
  exact hsub.pos_part

lemma memLp_cappedHolding (h : ℝ) :
    MemLp (cappedHolding h) 2 (expMeasure (2 : ℝ)) := by
  have hsub := memLp_id_rateTwo.sub (memLp_unfinishedLag h)
  refine MemLp.ae_eq ?_ hsub
  filter_upwards with r
  exact (cappedHolding_eq_sub_unfinishedLag h r).symm

lemma memLp_cappedHoldingInnovation (h : ℝ) :
    MemLp (cappedHoldingInnovation h) 2 (expMeasure (2 : ℝ)) :=
  (memLp_cappedHolding h).sub (memLp_const _)

lemma memLp_unfinishedLagInnovation (h : ℝ) :
    MemLp (unfinishedLagInnovation h) 2 (expMeasure (2 : ℝ)) :=
  (memLp_unfinishedLag h).sub (memLp_const _)

/-- Measure-valued memorylessness gives every strict-tail shifted moment in
one step.  Integrability is deliberately not needed for this integral-map
identity. -/
private lemma setIntegral_tail_shift (f : ℝ → ℝ) (hf : Measurable f)
    {h : ℝ} (hh : 0 ≤ h) :
    (∫ r in Ioi h, f (r - h) ∂expMeasure (2 : ℝ)) =
      Real.exp (-(2 * h)) * ∫ y, f y ∂expMeasure (2 : ℝ) := by
  calc
    (∫ r in Ioi h, f (r - h) ∂expMeasure (2 : ℝ)) =
        ∫ y, f y ∂((expMeasure (2 : ℝ)).restrict (Ioi h)).map (fun r => r - h) := by
      exact (integral_map (μ := (expMeasure (2 : ℝ)).restrict (Ioi h))
        (by fun_prop) hf.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂shiftedTailExpMeasure 2 h := rfl
    _ = Real.exp (-(2 * h)) * ∫ y, f y ∂expMeasure (2 : ℝ) := by
      rw [shiftedTailExpMeasure_eq_smul (by norm_num) hh, integral_smul_measure,
        PoissonRestart.expMeasure_Ioi (by norm_num) hh,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- Every positive power of the unfinished lag has the exact exponential tail
factor.  The zero power is excluded pathwise by using `n + 1`. -/
theorem integral_unfinishedLag_pow_succ {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    (∫ r, (unfinishedLag h r) ^ (n + 1) ∂expMeasure (2 : ℝ)) =
      Real.exp (-(2 * h)) * (((n + 1).factorial : ℝ) / 2 ^ (n + 1)) := by
  calc
    (∫ r, (unfinishedLag h r) ^ (n + 1) ∂expMeasure (2 : ℝ)) =
        ∫ r in Ioi h, (r - h) ^ (n + 1) ∂expMeasure (2 : ℝ) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : r ∈ Ioi h
      · have hr0 : 0 ≤ r - h := sub_nonneg.mpr (le_of_lt hr)
        simp [Set.indicator_of_mem hr, unfinishedLag, max_eq_left hr0]
      · have hr0 : r - h ≤ 0 := sub_nonpos.mpr (le_of_not_gt hr)
        simp [Set.indicator_of_notMem hr, unfinishedLag, max_eq_right hr0,
          zero_pow (Nat.succ_ne_zero n)]
    _ = Real.exp (-(2 * h)) * ∫ y, y ^ (n + 1) ∂expMeasure (2 : ℝ) :=
      setIntegral_tail_shift (fun y => y ^ (n + 1)) (by fun_prop) hh
    _ = Real.exp (-(2 * h)) * (((n + 1).factorial : ℝ) / 2 ^ (n + 1)) := by
      rw [SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num)]

lemma integral_unfinishedLag {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, unfinishedLag h r ∂expMeasure (2 : ℝ)) = unfinishedLagMean h := by
  have hpow := integral_unfinishedLag_pow_succ hh 0
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one] at hpow
  simpa [unfinishedLagMean, div_eq_mul_inv, mul_comm] using hpow

lemma integral_unfinishedLag_sq {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, (unfinishedLag h r) ^ 2 ∂expMeasure (2 : ℝ)) =
      Real.exp (-(2 * h)) / 2 := by
  have hpow := integral_unfinishedLag_pow_succ hh 1
  norm_num [Nat.factorial] at hpow ⊢
  simpa [div_eq_mul_inv, mul_comm] using hpow

lemma integral_id_mul_unfinishedLag {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, r * unfinishedLag h r ∂expMeasure (2 : ℝ)) =
      h * unfinishedLagMean h + Real.exp (-(2 * h)) / 2 := by
  have hL := (memLp_unfinishedLag h).integrable (by norm_num)
  have hLsq := (memLp_unfinishedLag h).integrable_sq
  have hpoint (r : ℝ) : r * unfinishedLag h r =
      h * unfinishedLag h r + (unfinishedLag h r) ^ 2 := by
    by_cases hr : h ≤ r
    · simp only [unfinishedLag, max_eq_left (sub_nonneg.mpr hr)]
      ring
    · have hr' : r ≤ h := le_of_not_ge hr
      simp [unfinishedLag, max_eq_right (sub_nonpos.mpr hr')]
  rw [show (fun r => r * unfinishedLag h r) =
      fun r => h * unfinishedLag h r + (unfinishedLag h r) ^ 2 by
    funext r; exact hpoint r]
  rw [integral_add (hL.const_mul h) hLsq, integral_const_mul,
    integral_unfinishedLag hh, integral_unfinishedLag_sq hh]

lemma integral_cappedHolding {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, cappedHolding h r ∂expMeasure (2 : ℝ)) = cappedHoldingMean h := by
  have hYi := (memLp_cappedHolding h).integrable (by norm_num)
  have hLi := (memLp_unfinishedLag h).integrable (by norm_num)
  calc
    (∫ r, cappedHolding h r ∂expMeasure (2 : ℝ)) =
        ∫ r, r - unfinishedLag h r ∂expMeasure (2 : ℝ) := by
      apply integral_congr_ae
      filter_upwards with r
      exact cappedHolding_eq_sub_unfinishedLag h r
    _ = (∫ r, r ∂expMeasure (2 : ℝ)) -
        ∫ r, unfinishedLag h r ∂expMeasure (2 : ℝ) :=
      integral_sub SquareIce.Probability.integrable_id_expMeasure_two hLi
    _ = cappedHoldingMean h := by
      rw [SquareIce.Probability.integral_id_expMeasure_two,
        integral_unfinishedLag hh]
      unfold cappedHoldingMean unfinishedLagMean
      ring

private lemma integrable_id_mul_unfinishedLag_aux (h : ℝ) :
    Integrable (fun r => r * unfinishedLag h r) (expMeasure (2 : ℝ)) := by
  have hLi := (memLp_unfinishedLag h).integrable (by norm_num)
  have hLsq := (memLp_unfinishedLag h).integrable_sq
  rw [show (fun r => r * unfinishedLag h r) =
      fun r => h * unfinishedLag h r + (unfinishedLag h r) ^ 2 by
    funext r
    by_cases hr : h ≤ r
    · simp only [unfinishedLag, max_eq_left (sub_nonneg.mpr hr)]
      ring
    · have hr' : r ≤ h := le_of_not_ge hr
      simp [unfinishedLag, max_eq_right (sub_nonpos.mpr hr')]]
  exact (hLi.const_mul h).add hLsq

private lemma integral_cappedHolding_sq_expand_aux (h : ℝ) :
    (∫ r, (cappedHolding h r) ^ 2 ∂expMeasure (2 : ℝ)) =
      ∫ r, r ^ 2 - 2 * (r * unfinishedLag h r) +
        (unfinishedLag h r) ^ 2 ∂expMeasure (2 : ℝ) := by
  apply integral_congr_ae
  filter_upwards with r
  rw [cappedHolding_eq_sub_unfinishedLag]
  ring

private lemma integral_cappedHolding_sq_add_split_aux (h : ℝ) :
    (∫ r, r ^ 2 - 2 * (r * unfinishedLag h r) +
        (unfinishedLag h r) ^ 2 ∂expMeasure (2 : ℝ)) =
      (∫ r, r ^ 2 - 2 * (r * unfinishedLag h r) ∂expMeasure (2 : ℝ)) +
        ∫ r, (unfinishedLag h r) ^ 2 ∂expMeasure (2 : ℝ) := by
  have hLsq := (memLp_unfinishedLag h).integrable_sq
  have hmuli := integrable_id_mul_unfinishedLag_aux h
  have h2 : Integrable (fun r : ℝ => r ^ 2) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2
  exact integral_add (h2.sub (hmuli.const_mul 2)) hLsq

private lemma integral_cappedHolding_sq_sub_split_aux (h : ℝ) :
    (∫ r, r ^ 2 - 2 * (r * unfinishedLag h r) ∂expMeasure (2 : ℝ)) =
      (∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ)) -
        (∫ r, 2 * (r * unfinishedLag h r) ∂expMeasure (2 : ℝ)) := by
  have hmuli := integrable_id_mul_unfinishedLag_aux h
  have h2 : Integrable (fun r : ℝ => r ^ 2) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2
  exact integral_sub h2 (hmuli.const_mul 2)

lemma integral_cappedHolding_sq {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, (cappedHolding h r) ^ 2 ∂expMeasure (2 : ℝ)) =
      1 / 2 - Real.exp (-(2 * h)) * (h + 1 / 2) := by
  calc
    _ = ∫ r, r ^ 2 - 2 * (r * unfinishedLag h r) +
        (unfinishedLag h r) ^ 2 ∂expMeasure (2 : ℝ) :=
      integral_cappedHolding_sq_expand_aux h
    _ = (∫ r, r ^ 2 - 2 * (r * unfinishedLag h r) ∂expMeasure (2 : ℝ)) +
        ∫ r, (unfinishedLag h r) ^ 2 ∂expMeasure (2 : ℝ) :=
      integral_cappedHolding_sq_add_split_aux h
    _ = (∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ)) -
        (∫ r, 2 * (r * unfinishedLag h r) ∂expMeasure (2 : ℝ)) +
        ∫ r, (unfinishedLag h r) ^ 2 ∂expMeasure (2 : ℝ) := by
      rw [integral_cappedHolding_sq_sub_split_aux]
    _ = (∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ)) -
        2 * (∫ r, r * unfinishedLag h r ∂expMeasure (2 : ℝ)) +
        ∫ r, (unfinishedLag h r) ^ 2 ∂expMeasure (2 : ℝ) := by
      rw [integral_const_mul]
    _ = _ := by
      have hpow : (∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ)) = 1 / 2 := by
        rw [SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num) 2]
        norm_num [Nat.factorial]
      rw [hpow, integral_id_mul_unfinishedLag hh, integral_unfinishedLag_sq hh]
      unfold unfinishedLagMean
      ring

lemma integral_cappedHolding_mul_unfinishedLag {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, cappedHolding h r * unfinishedLag h r ∂expMeasure (2 : ℝ)) =
      h * unfinishedLagMean h := by
  have hLsq := (memLp_unfinishedLag h).integrable_sq
  calc
    (∫ r, cappedHolding h r * unfinishedLag h r ∂expMeasure (2 : ℝ)) =
        ∫ r, r * unfinishedLag h r - (unfinishedLag h r) ^ 2
          ∂expMeasure (2 : ℝ) := by
      apply integral_congr_ae
      filter_upwards with r
      rw [cappedHolding_eq_sub_unfinishedLag]
      ring
    _ = h * unfinishedLagMean h := by
      have hmuli : Integrable (fun r => r * unfinishedLag h r)
          (expMeasure (2 : ℝ)) := by
        have hLi := (memLp_unfinishedLag h).integrable (by norm_num)
        rw [show (fun r => r * unfinishedLag h r) =
            fun r => h * unfinishedLag h r + (unfinishedLag h r) ^ 2 by
          funext r
          by_cases hr : h ≤ r
          · simp only [unfinishedLag, max_eq_left (sub_nonneg.mpr hr)]
            ring
          · have hr' : r ≤ h := le_of_not_ge hr
            simp [unfinishedLag, max_eq_right (sub_nonpos.mpr hr')]]
        exact (hLi.const_mul h).add hLsq
      rw [integral_sub hmuli hLsq, integral_id_mul_unfinishedLag hh,
        integral_unfinishedLag_sq hh]
      ring

lemma integral_cappedHoldingInnovation {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, cappedHoldingInnovation h r ∂expMeasure (2 : ℝ)) = 0 := by
  have hYi := (memLp_cappedHolding h).integrable (by norm_num)
  unfold cappedHoldingInnovation
  rw [integral_sub hYi (integrable_const _),
    integral_cappedHolding hh, integral_const, probReal_univ, one_smul, sub_self]

lemma integral_unfinishedLagInnovation {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, unfinishedLagInnovation h r ∂expMeasure (2 : ℝ)) = 0 := by
  have hLi := (memLp_unfinishedLag h).integrable (by norm_num)
  unfold unfinishedLagInnovation
  rw [integral_sub hLi (integrable_const _),
    integral_unfinishedLag hh, integral_const, probReal_univ, one_smul, sub_self]

/-- The capped bracket is a variance, not an invented upper bound. -/
theorem integral_cappedHoldingInnovation_sq {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, (cappedHoldingInnovation h r) ^ 2 ∂expMeasure (2 : ℝ)) =
      cappedHoldingBracket h := by
  let μ := expMeasure (2 : ℝ)
  let Y := cappedHolding h
  have hY := memLp_cappedHolding h
  calc
    (∫ r, (cappedHoldingInnovation h r) ^ 2 ∂μ) = Var[Y; μ] := by
      rw [variance_eq_integral hY.1.aemeasurable, integral_cappedHolding hh]
      rfl
    _ = (∫ r, (Y r) ^ 2 ∂μ) - (∫ r, Y r ∂μ) ^ 2 := variance_eq_sub hY
    _ = cappedHoldingBracket h := by
      rw [integral_cappedHolding_sq hh, integral_cappedHolding hh]
      unfold cappedHoldingBracket cappedHoldingMean
      ring

/-- The unfinished bracket likewise retains the Bernoulli tail-atom correction. -/
theorem integral_unfinishedLagInnovation_sq {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, (unfinishedLagInnovation h r) ^ 2 ∂expMeasure (2 : ℝ)) =
      unfinishedLagBracket h := by
  let μ := expMeasure (2 : ℝ)
  let L := unfinishedLag h
  have hL := memLp_unfinishedLag h
  calc
    (∫ r, (unfinishedLagInnovation h r) ^ 2 ∂μ) = Var[L; μ] := by
      rw [variance_eq_integral hL.1.aemeasurable, integral_unfinishedLag hh]
      rfl
    _ = (∫ r, (L r) ^ 2 ∂μ) - (∫ r, L r ∂μ) ^ 2 := variance_eq_sub hL
    _ = unfinishedLagBracket h := by
      rw [integral_unfinishedLag_sq hh, integral_unfinishedLag hh]
      unfold unfinishedLagBracket unfinishedLagMean
      ring

/-- **The missing mixed bracket.** Capped and unfinished innovations are not
orthogonal: their exact covariance is the displayed tail-weighted lag defect. -/
theorem integral_cappedInnovation_mul_unfinishedInnovation {h : ℝ} (hh : 0 ≤ h) :
    (∫ r, cappedHoldingInnovation h r * unfinishedLagInnovation h r
      ∂expMeasure (2 : ℝ)) = cappedUnfinishedCrossBracket h := by
  let μ := expMeasure (2 : ℝ)
  let Y := cappedHolding h
  let L := unfinishedLag h
  have hY := memLp_cappedHolding h
  have hL := memLp_unfinishedLag h
  rw [show cappedHoldingInnovation h = fun r => Y r - μ[Y] by
      funext r; rw [integral_cappedHolding hh]; rfl,
    show unfinishedLagInnovation h = fun r => L r - μ[L] by
      funext r; rw [integral_unfinishedLag hh]; rfl]
  change cov[Y, L; μ] = cappedUnfinishedCrossBracket h
  rw [covariance_eq_sub hY hL]
  change (∫ r, cappedHolding h r * unfinishedLag h r ∂μ) -
    (∫ r, cappedHolding h r ∂μ) * (∫ r, unfinishedLag h r ∂μ) = _
  rw [integral_cappedHolding_mul_unfinishedLag hh, integral_cappedHolding hh,
    integral_unfinishedLag hh]
  unfold cappedUnfinishedCrossBracket unfinishedLagMean
  ring

/-- The three displayed terms really do reconstitute the original rate-two
variance.  In particular, omitting the mixed term breaks this exact identity. -/
theorem capped_unfinished_bracket_add_cross (h : ℝ) :
    cappedHoldingBracket h + unfinishedLagBracket h +
      2 * cappedUnfinishedCrossBracket h = 1 / 4 := by
  unfold cappedHoldingBracket unfinishedLagBracket cappedUnfinishedCrossBracket
    cappedHoldingMean
  ring

lemma cappedHoldingBracket_nonneg {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ cappedHoldingBracket h := by
  rw [← integral_cappedHoldingInnovation_sq hh]
  exact integral_nonneg (fun r => sq_nonneg _)

lemma unfinishedLagBracket_nonneg {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ unfinishedLagBracket h := by
  rw [← integral_unfinishedLagInnovation_sq hh]
  exact integral_nonneg (fun r => sq_nonneg _)

/-! ## The current observed state and its conditional bracket -/

/-- The sole index of a zero-length observed future segment. -/
def segmentZero : ↥(Finset.Iic 0) := ⟨0, by simp⟩

/-- Actual current-state holding occupation, capped at further lag `h`. -/
def observedCappedCurrentOccupation (h : ℝ) (F : ObservedWalkSegment 0 → ℝ)
    (z : ResidualGapSegment 0 × ObservedWalkSegment 0) : ℝ :=
  cappedHolding h (z.1 segmentZero) * F z.2

/-- Its centred innovation, with sign `occupation - compensator`. -/
def observedCappedCurrentInnovation (h : ℝ) (F : ObservedWalkSegment 0 → ℝ)
    (z : ResidualGapSegment 0 × ObservedWalkSegment 0) : ℝ :=
  cappedHoldingInnovation h (z.1 segmentZero) * F z.2

/-- Centred occupation in the unfinished overshoot beyond the horizon. -/
def observedUnfinishedCurrentInnovation (h : ℝ) (F : ObservedWalkSegment 0 → ℝ)
    (z : ResidualGapSegment 0 × ObservedWalkSegment 0) : ℝ :=
  unfinishedLagInnovation h (z.1 segmentZero) * F z.2

lemma measurable_observedCappedCurrentOccupation (h : ℝ)
    (F : ObservedWalkSegment 0 → ℝ) :
    Measurable (observedCappedCurrentOccupation h F) := by
  exact ((measurable_cappedHolding h).comp
    ((measurable_pi_apply segmentZero).comp measurable_fst)).mul
      ((measurable_of_countable F).comp measurable_snd)

lemma measurable_observedCappedCurrentInnovation (h : ℝ)
    (F : ObservedWalkSegment 0 → ℝ) :
    Measurable (observedCappedCurrentInnovation h F) := by
  exact ((measurable_cappedHoldingInnovation h).comp
    ((measurable_pi_apply segmentZero).comp measurable_fst)).mul
      ((measurable_of_countable F).comp measurable_snd)

lemma measurable_observedUnfinishedCurrentInnovation (h : ℝ)
    (F : ObservedWalkSegment 0 → ℝ) :
    Measurable (observedUnfinishedCurrentInnovation h F) := by
  exact ((measurable_unfinishedLagInnovation h).comp
    ((measurable_pi_apply segmentZero).comp measurable_fst)).mul
      ((measurable_of_countable F).comp measurable_snd)

/-- Exact pathwise compensation, with the predicted spatial state left intact. -/
lemma observedCappedCurrentOccupation_eq_innovation_add (h : ℝ)
    (F : ObservedWalkSegment 0 → ℝ) (z : ResidualGapSegment 0 × ObservedWalkSegment 0) :
    observedCappedCurrentOccupation h F z = observedCappedCurrentInnovation h F z +
      cappedHoldingMean h * F z.2 := by
  unfold observedCappedCurrentOccupation observedCappedCurrentInnovation
    cappedHoldingInnovation
  ring

/-- On one coordinate, the accepted finite-segment statistic is precisely the
current residual innovation. -/
lemma observedCompensatedSum_zero_eq (F : ObservedWalkSegment 0 → ℝ)
    (z : ResidualGapSegment 0 × ObservedWalkSegment 0) :
    observedCompensatedSum (fun _ : ↥(Finset.Iic 0) => F) z =
      rateTwoCenteredResidual (z.1 segmentZero) * F z.2 := by
  simp [observedCompensatedSum, segmentZero,
    show (default : ↥(Finset.Iic 0)) = segmentZero from Subsingleton.elim _ _]

/-- Endpoint-indexed split of the full accepted finite-segment innovation. -/
theorem observedCompensatedSum_zero_eq_capped_add_unfinished (h : ℝ)
    (F : ObservedWalkSegment 0 → ℝ) (z : ResidualGapSegment 0 × ObservedWalkSegment 0) :
    observedCompensatedSum (fun _ : ↥(Finset.Iic 0) => F) z =
      observedCappedCurrentInnovation h F z + observedUnfinishedCurrentInnovation h F z := by
  rw [observedCompensatedSum_zero_eq,
    rateTwoCenteredResidual_eq_capped_add_unfinished]
  unfold observedCappedCurrentInnovation observedUnfinishedCurrentInnovation
  ring

/-- The real-time offset-zero state is literally the current skeleton state at
`a+1`; the next unobserved choice has index `a+1`. -/
theorem observedRealTimeFuture_zero_walkState (s : ℝ) (start : Lattice) (a : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    (observedRealTimeFuture s start a 0 z).2 segmentZero = walkState start z.2 (a + 1) := by
  exact observedWalkSegment_zero start a 0 z.2

lemma memLp_observedCappedCurrentInnovation_prod {ν : Measure (ObservedWalkSegment 0)}
    [IsProbabilityMeasure ν] (h : ℝ) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) :
    MemLp (observedCappedCurrentInnovation h F) 2
      ((Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ)).prod ν) := by
  have hc : MemLp (fun z : ResidualGapSegment 0 × ObservedWalkSegment 0 =>
      cappedHoldingInnovation h (z.1 segmentZero)) 2
      ((Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ)).prod ν) := by
    exact ((memLp_cappedHoldingInnovation h).comp_measurePreserving
      (measurePreserving_eval (fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))
        segmentZero)).comp_fst ν
  have hF : MemLp F ∞ ν := MemLp.of_bound
    (measurable_of_countable F).aestronglyMeasurable B (ae_of_all _ hB)
  exact (hF.comp_snd (Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))).mul' hc

lemma memLp_observedUnfinishedCurrentInnovation_prod {ν : Measure (ObservedWalkSegment 0)}
    [IsProbabilityMeasure ν] (h : ℝ) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) :
    MemLp (observedUnfinishedCurrentInnovation h F) 2
      ((Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ)).prod ν) := by
  have hc : MemLp (fun z : ResidualGapSegment 0 × ObservedWalkSegment 0 =>
      unfinishedLagInnovation h (z.1 segmentZero)) 2
      ((Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ)).prod ν) := by
    exact ((memLp_unfinishedLagInnovation h).comp_measurePreserving
      (measurePreserving_eval (fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))
        segmentZero)).comp_fst ν
  have hF : MemLp F ∞ ν := MemLp.of_bound
    (measurable_of_countable F).aestronglyMeasurable B (ae_of_all _ hB)
  exact (hF.comp_snd (Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))).mul' hc

private lemma integrable_currentSq_of_bound {ν : Measure (ObservedWalkSegment 0)}
    [IsProbabilityMeasure ν] (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) : Integrable (fun w => (F w) ^ 2) ν := by
  apply Integrable.of_bound ((measurable_of_countable F).pow_const 2).aestronglyMeasurable
    (B ^ 2)
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hB0 : 0 ≤ B := (norm_nonneg (F w)).trans (hB w)
  simpa only [Real.norm_eq_abs, sq_abs] using
    (sq_le_sq₀ (norm_nonneg (F w)) hB0).2 (hB w)

/-- Conditional first moment on any spatial law: no spatial independence is
used, only the product with the scalar residual clock. -/
lemma integral_observedCappedCurrentInnovation_prod {ν : Measure (ObservedWalkSegment 0)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h) (F : ObservedWalkSegment 0 → ℝ)
    (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    (∫ z, observedCappedCurrentInnovation h F z
      ∂((Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ)).prod ν)) = 0 := by
  rw [integral_prod_symm _ ((memLp_observedCappedCurrentInnovation_prod h F B hB).integrable
    (by norm_num))]
  have hi (w : ObservedWalkSegment 0) :
      (∫ g, observedCappedCurrentInnovation h F (g, w)
        ∂(Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))) = 0 := by
    change (∫ g, cappedHoldingInnovation h (g segmentZero) * F w
      ∂(Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))) = 0
    rw [integral_comp_eval
      (μ := fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ)) (i := segmentZero)
      (f := fun r : ℝ => cappedHoldingInnovation h r * F w)
      ((measurable_cappedHoldingInnovation h).mul_const (F w)).aestronglyMeasurable,
      integral_mul_const, integral_cappedHoldingInnovation hh, zero_mul]
  calc
    _ = ∫ _w : ObservedWalkSegment 0, (0 : ℝ) ∂ν := integral_congr_ae (ae_of_all _ hi)
    _ = 0 := integral_zero _ _

/-- Exact conditional capped bracket with the original spatial law. -/
lemma integral_observedCappedCurrentInnovation_sq_prod {ν : Measure (ObservedWalkSegment 0)}
    [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 ≤ h) (F : ObservedWalkSegment 0 → ℝ)
    (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    (∫ z, (observedCappedCurrentInnovation h F z) ^ 2
      ∂((Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ)).prod ν)) =
      cappedHoldingBracket h * ∫ w, (F w) ^ 2 ∂ν := by
  rw [integral_prod_symm _ (memLp_observedCappedCurrentInnovation_prod h F B hB).integrable_sq]
  have hi (w : ObservedWalkSegment 0) :
      (∫ g, (observedCappedCurrentInnovation h F (g, w)) ^ 2
        ∂(Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))) =
        cappedHoldingBracket h * (F w) ^ 2 := by
    change (∫ g, (cappedHoldingInnovation h (g segmentZero) * F w) ^ 2
      ∂(Measure.pi fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))) = _
    rw [show (fun g : ResidualGapSegment 0 =>
        (cappedHoldingInnovation h (g segmentZero) * F w) ^ 2) =
        fun g => (cappedHoldingInnovation h (g segmentZero)) ^ 2 * (F w) ^ 2 by
      funext g; ring,
      integral_comp_eval (μ := fun _ : ↥(Finset.Iic 0) => expMeasure (2 : ℝ))
        (i := segmentZero)
        (f := fun r : ℝ => (cappedHoldingInnovation h r) ^ 2 * (F w) ^ 2)
        (((measurable_cappedHoldingInnovation h).pow_const 2).mul_const
          ((F w) ^ 2)).aestronglyMeasurable,
      integral_mul_const, integral_cappedHoldingInnovation_sq hh]
  calc
    _ = ∫ w, cappedHoldingBracket h * (F w) ^ 2 ∂ν := integral_congr_ae (ae_of_all _ hi)
    _ = cappedHoldingBracket h * ∫ w, (F w) ^ 2 ∂ν := integral_const_mul _ _

/-- Square-integrability on the actual history-conditioned observed kernel. -/
theorem memLp_observedCappedCurrentInnovation (ω : Environment) (start : Lattice)
    (a : ℕ) (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (h : ℝ) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    MemLp (observedCappedCurrentInnovation h F) 2 (observedFiniteKernel ω start a 0 p) := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + 0) p.2).map (observedWalkSegmentOfPrefix start a 0)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a 0).aemeasurable
  rw [observedFiniteKernel_apply]
  exact memLp_observedCappedCurrentInnovation_prod h F B hB

/-- Zero conditional mean on the actual finite observed kernel. -/
theorem integral_observedCappedCurrentInnovation (ω : Environment) (start : Lattice)
    (a : ℕ) (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    {h : ℝ} (hh : 0 ≤ h) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) :
    (∫ z, observedCappedCurrentInnovation h F z ∂observedFiniteKernel ω start a 0 p) = 0 := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + 0) p.2).map (observedWalkSegmentOfPrefix start a 0)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a 0).aemeasurable
  rw [observedFiniteKernel_apply]
  exact integral_observedCappedCurrentInnovation_prod hh F B hB

/-- Exact current-state capped bracket on the actual observed kernel. -/
theorem integral_observedCappedCurrentInnovation_sq (ω : Environment) (start : Lattice)
    (a : ℕ) (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    {h : ℝ} (hh : 0 ≤ h) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) :
    (∫ z, (observedCappedCurrentInnovation h F z) ^ 2 ∂observedFiniteKernel ω start a 0 p) =
      cappedHoldingBracket h * ∫ w, (F w) ^ 2
        ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start)
          a (a + 0) p.2).map (observedWalkSegmentOfPrefix start a 0)) := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + 0) p.2).map (observedWalkSegmentOfPrefix start a 0)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a 0).aemeasurable
  rw [observedFiniteKernel_apply]
  exact integral_observedCappedCurrentInnovation_sq_prod hh F B hB

/-- Uniform kernel-independent cap for the current-state second moment. -/
def observedCappedSecondMomentCap (h B : ℝ) : ℝ := cappedHoldingBracket h * B ^ 2

lemma integral_currentSq_le {ν : Measure (ObservedWalkSegment 0)}
    [IsProbabilityMeasure ν] (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) : (∫ w, (F w) ^ 2 ∂ν) ≤ B ^ 2 := by
  calc
    _ ≤ ∫ _w : ObservedWalkSegment 0, B ^ 2 ∂ν := by
      apply integral_mono (integrable_currentSq_of_bound F B hB) (integrable_const _)
      intro w
      have hB0 : 0 ≤ B := (norm_nonneg (F w)).trans (hB w)
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg (F w)) hB0).2 (hB w)
    _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]

theorem integral_observedCappedCurrentInnovation_sq_le (ω : Environment) (start : Lattice)
    (a : ℕ) (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    {h : ℝ} (hh : 0 ≤ h) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) :
    (∫ z, (observedCappedCurrentInnovation h F z) ^ 2 ∂observedFiniteKernel ω start a 0 p) ≤
      observedCappedSecondMomentCap h B := by
  let _ : IsProbabilityMeasure ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel ω start) a (a + 0) p.2).map (observedWalkSegmentOfPrefix start a 0)) :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start a 0).aemeasurable
  rw [integral_observedCappedCurrentInnovation_sq ω start a p hh F B hB]
  exact mul_le_mul_of_nonneg_left (integral_currentSq_le F B hB)
    (cappedHoldingBracket_nonneg hh)

/-- Absolute first-moment estimate used only to justify the real-time AE
statements; it is not substituted for the exact bracket. -/
theorem integral_observedCappedCurrentInnovation_norm_le (ω : Environment)
    (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    {h : ℝ} (hh : 0 ≤ h) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) :
    (∫ z, ‖observedCappedCurrentInnovation h F z‖ ∂observedFiniteKernel ω start a 0 p) ≤
      1 + observedCappedSecondMomentCap h B := by
  have hM := memLp_observedCappedCurrentInnovation ω start a p h F B hB
  calc
    _ ≤ ∫ z, 1 + (observedCappedCurrentInnovation h F z) ^ 2
        ∂observedFiniteKernel ω start a 0 p := by
      apply integral_mono (hM.integrable (by norm_num)).norm
        ((integrable_const _).add hM.integrable_sq)
      intro z
      change ‖observedCappedCurrentInnovation h F z‖ ≤
        1 + (observedCappedCurrentInnovation h F z) ^ 2
      rw [Real.norm_eq_abs, ← sq_abs (observedCappedCurrentInnovation h F z)]
      nlinarith [sq_nonneg (|observedCappedCurrentInnovation h F z| - 1),
        abs_nonneg (observedCappedCurrentInnovation h F z)]
    _ = 1 + ∫ z, (observedCappedCurrentInnovation h F z) ^ 2
        ∂observedFiniteKernel ω start a 0 p := by
      rw [integral_add (integrable_const _) hM.integrable_sq, integral_const,
        probReal_univ, one_smul]
    _ ≤ 1 + observedCappedSecondMomentCap h B :=
      add_le_add (le_refl 1) (integral_observedCappedCurrentInnovation_sq_le
        ω start a p hh F B hB)

lemma integrable_observedCappedCurrentInnovation_sq_compProd (ω : Environment)
    (start : Lattice) (a : ℕ)
    (μ : Measure ((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)))
    [IsFiniteMeasure μ] {h : ℝ} (hh : 0 ≤ h) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) :
    Integrable (fun q => (observedCappedCurrentInnovation h F q.2) ^ 2)
      (μ ⊗ₘ observedFiniteKernel ω start a 0) := by
  have hm : Measurable (fun q : ((↥(Finset.range (a + 1)) → ℝ) ×
      ((i : ↥(Finset.Iic a)) → Choice)) ×
      (ResidualGapSegment 0 × ObservedWalkSegment 0) =>
      (observedCappedCurrentInnovation h F q.2) ^ 2) :=
    ((measurable_observedCappedCurrentInnovation h F).comp measurable_snd).pow_const 2
  apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards with p
    exact (memLp_observedCappedCurrentInnovation ω start a p h F B hB).integrable_sq
  · apply Integrable.of_bound
      (hm.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable)
      (observedCappedSecondMomentCap h B)
    filter_upwards with p
    rw [Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg _))]
    have hi : (∫ z, ‖(observedCappedCurrentInnovation h F z) ^ 2‖
        ∂observedFiniteKernel ω start a 0 p) =
        ∫ z, (observedCappedCurrentInnovation h F z) ^ 2
          ∂observedFiniteKernel ω start a 0 p := by
      apply integral_congr_ae
      filter_upwards with z
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hi]
    exact integral_observedCappedCurrentInnovation_sq_le ω start a p hh F B hB

lemma integrable_observedCappedCurrentInnovation_compProd (ω : Environment)
    (start : Lattice) (a : ℕ)
    (μ : Measure ((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)))
    [IsFiniteMeasure μ] {h : ℝ} (hh : 0 ≤ h) (F : ObservedWalkSegment 0 → ℝ) (B : ℝ)
    (hB : ∀ w, ‖F w‖ ≤ B) :
    Integrable (fun q => observedCappedCurrentInnovation h F q.2)
      (μ ⊗ₘ observedFiniteKernel ω start a 0) := by
  have hm : Measurable (fun q : ((↥(Finset.range (a + 1)) → ℝ) ×
      ((i : ↥(Finset.Iic a)) → Choice)) ×
      (ResidualGapSegment 0 × ObservedWalkSegment 0) =>
      observedCappedCurrentInnovation h F q.2) :=
    (measurable_observedCappedCurrentInnovation h F).comp measurable_snd
  apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards with p
    exact (memLp_observedCappedCurrentInnovation ω start a p h F B hB).integrable (by norm_num)
  · apply Integrable.of_bound
      (hm.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable)
      (1 + observedCappedSecondMomentCap h B)
    filter_upwards with p
    rw [Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg _))]
    exact integral_observedCappedCurrentInnovation_norm_le ω start a p hh F B hB

lemma integrable_observedCappedCurrentInnovation_realTimeFuture (ω : Environment)
    (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (a : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (F : ObservedWalkSegment 0 → ℝ) (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Integrable (fun z => observedCappedCurrentInnovation h F
      (observedRealTimeFuture (s : ℝ) start a 0 z)) Q := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs (a + 1))
  let X := realTimePast a
  let Y := observedRealTimeFuture (s : ℝ) start a 0
  let pair : (RateTwoClockSpace × (ℕ → Choice)) →
      (((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) ×
        (ResidualGapSegment 0 × ObservedWalkSegment 0)) := fun z => (X z, Y z)
  let _ : IsProbabilityMeasure (Q.map X) :=
    Measure.isProbabilityMeasure_map (measurable_realTimePast a).aemeasurable
  have hmap : Q.map pair = Q.map X ⊗ₘ observedFiniteKernel ω start a 0 := by
    exact map_past_observedRealTimeFuture_succ ω start hs a 0
  have hjoint : Integrable (fun q => observedCappedCurrentInnovation h F q.2) (Q.map pair) := by
    rw [hmap]
    exact integrable_observedCappedCurrentInnovation_compProd ω start a (Q.map X) hh F B hB
  have hp : AEMeasurable pair Q :=
    ((measurable_realTimePast a).prodMk
      (measurable_observedRealTimeFuture (s : ℝ) start a 0)).aemeasurable
  exact (integrable_map_measure hjoint.1 hp).1 hjoint

lemma integrable_observedCappedCurrentInnovation_sq_realTimeFuture (ω : Environment)
    (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (a : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (F : ObservedWalkSegment 0 → ℝ) (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Integrable (fun z => (observedCappedCurrentInnovation h F
      (observedRealTimeFuture (s : ℝ) start a 0 z)) ^ 2) Q := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs (a + 1))
  let X := realTimePast a
  let Y := observedRealTimeFuture (s : ℝ) start a 0
  let pair : (RateTwoClockSpace × (ℕ → Choice)) →
      (((↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice)) ×
        (ResidualGapSegment 0 × ObservedWalkSegment 0)) := fun z => (X z, Y z)
  let _ : IsProbabilityMeasure (Q.map X) :=
    Measure.isProbabilityMeasure_map (measurable_realTimePast a).aemeasurable
  have hmap : Q.map pair = Q.map X ⊗ₘ observedFiniteKernel ω start a 0 := by
    exact map_past_observedRealTimeFuture_succ ω start hs a 0
  have hjoint : Integrable (fun q => (observedCappedCurrentInnovation h F q.2) ^ 2)
      (Q.map pair) := by
    rw [hmap]
    exact integrable_observedCappedCurrentInnovation_sq_compProd ω start a (Q.map X) hh F B hB
  have hp : AEMeasurable pair Q :=
    ((measurable_realTimePast a).prodMk
      (measurable_observedRealTimeFuture (s : ℝ) start a 0)).aemeasurable
  exact (integrable_map_measure hjoint.1 hp).1 hjoint

/-- **Real-time conditional centre.** The prediction sigma algebra is exactly
the proper completed gap/choice past, and innovation is occupation minus the
capped mean times the current observable. -/
theorem condExp_observedCappedCurrentInnovation_succ (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (F : ObservedWalkSegment 0 → ℝ) (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[fun z => observedCappedCurrentInnovation h F
      (observedRealTimeFuture (s : ℝ) start a 0 z) |
      MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[Q] 0 := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs (a + 1))
  let X := realTimePast a
  let Y := observedRealTimeFuture (s : ℝ) start a 0
  have hfi : Integrable (fun z => observedCappedCurrentInnovation h F (Y z)) Q :=
    integrable_observedCappedCurrentInnovation_realTimeFuture ω start hs a hh F B hB
  have hcond := condExp_ae_eq_integral_condDistrib (μ := Q) (X := X) (Y := Y)
    (f := observedCappedCurrentInnovation h F) (measurable_realTimePast a)
    (measurable_observedRealTimeFuture (s : ℝ) start a 0).aemeasurable
    (measurable_observedCappedCurrentInnovation h F).stronglyMeasurable hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] observedFiniteKernel ω start a 0 :=
    condDistrib_observedRealTimeFuture_succ ω start hs a 0
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) = observedFiniteKernel ω start a 0 (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  change Q[fun z => observedCappedCurrentInnovation h F (Y z) |
    MeasurableSpace.comap X inferInstance] =ᵐ[Q] 0
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_observedCappedCurrentInnovation ω start a (X z) hh F B hB

/-- **Real-time conditional capped bracket.** The right side still uses the
actual prefix-conditioned partial trajectory at skeleton time `a+1`. -/
theorem condExp_observedCappedCurrentInnovation_sq_succ (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (F : ObservedWalkSegment 0 → ℝ) (B : ℝ) (hB : ∀ w, ‖F w‖ ≤ B) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[fun z => (observedCappedCurrentInnovation h F
      (observedRealTimeFuture (s : ℝ) start a 0 z)) ^ 2 |
      MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[Q]
      fun z => cappedHoldingBracket h * ∫ w, (F w) ^ 2
        ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start)
          a (a + 0) (realTimePast a z).2).map (observedWalkSegmentOfPrefix start a 0)) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs (a + 1))
  let X := realTimePast a
  let Y := observedRealTimeFuture (s : ℝ) start a 0
  have hfi : Integrable (fun z => (observedCappedCurrentInnovation h F (Y z)) ^ 2) Q :=
    integrable_observedCappedCurrentInnovation_sq_realTimeFuture ω start hs a hh F B hB
  have hcond := condExp_ae_eq_integral_condDistrib (μ := Q) (X := X) (Y := Y)
    (f := fun z => (observedCappedCurrentInnovation h F z) ^ 2)
    (measurable_realTimePast a)
    (measurable_observedRealTimeFuture (s : ℝ) start a 0).aemeasurable
    ((measurable_observedCappedCurrentInnovation h F).pow_const 2).stronglyMeasurable hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] observedFiniteKernel ω start a 0 :=
    condDistrib_observedRealTimeFuture_succ ω start hs a 0
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) = observedFiniteKernel ω start a 0 (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  change Q[fun z => (observedCappedCurrentInnovation h F (Y z)) ^ 2 |
    MeasurableSpace.comap X inferInstance] =ᵐ[Q]
    fun z => cappedHoldingBracket h * ∫ w, (F w) ^ 2
      ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start)
        a (a + 0) (X z).2).map (observedWalkSegmentOfPrefix start a 0))
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_observedCappedCurrentInnovation_sq ω start a (X z) hh F B hB

-- Private-helper and module-local-instance audit hooks.
#check @memLp_id_rateTwo
#print axioms memLp_id_rateTwo
#check @setIntegral_tail_shift
#print axioms setIntegral_tail_shift
#check @integrable_id_mul_unfinishedLag_aux
#print axioms integrable_id_mul_unfinishedLag_aux
#check @integral_cappedHolding_sq_expand_aux
#print axioms integral_cappedHolding_sq_expand_aux
#check @integral_cappedHolding_sq_add_split_aux
#print axioms integral_cappedHolding_sq_add_split_aux
#check @integral_cappedHolding_sq_sub_split_aux
#print axioms integral_cappedHolding_sq_sub_split_aux
#check @integrable_currentSq_of_bound
#print axioms integrable_currentSq_of_bound
#check @rateTwoExpProbability
#print axioms rateTwoExpProbability

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.CappedLag
