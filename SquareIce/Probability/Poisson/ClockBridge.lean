/-
Canonical exponential-clock and exact-arrival bridge for square ice.

The pathwise adapters are new project-owned proofs.  The almost-sure
nonexplosion argument independently adapts the bounded-truncation/strong-law
mechanism of `MathlibExt/Probability/Process/PoissonProcess.lean` in
facebookresearch/atlas-lean at commit
640a566a380c30f7eaa05a9349e635d32ca710bf (Apache-2.0).  No Elboim--Sly
source is imported or copied here.  This module proves no independent
increment, full Poisson-process, continuous-time martingale, FCLT, or qip
statement.
-/

import Mathlib.Probability.StrongLaw
import SquareIce.Probability.Poisson.ExactArrivalCount
import SquareIce.Probability.Poisson.RateTwoFixedTime
import SquareIce.Probability.Walk.IndependentClockSkeleton

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SquareIce.FullPlaneWalk.ClockBridge

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ArrivalCount
open InfiniteVolume

/-- The two arrival-time conventions in the canonical clock agree after the
explicit index shift: `S (n+1)` is the `n`-th positive arrival. -/
theorem canonical_arrivalTime_shift (g : RateTwoClockSpace) (n : ℕ) :
    SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g =
      SquareIce.FullPlaneWalk.arrivalTime g n := by
  rfl

/-- The fixed-time `Set.ncard` carrier and the exact real-arrival carrier are
literally the same count, including on non-good fibres. -/
theorem canonical_count_eq_arrivalNCardNN (g : RateTwoClockSpace) (t : ℝ≥0) :
    SquareIce.FixedTimePoisson.count canonicalGap t g =
      SquareIce.FullPlaneWalk.ArrivalCount.arrivalNCardNN canonicalGap t g := by
  rfl

end SquareIce.FullPlaneWalk.ClockBridge

namespace SquareIce.FullPlaneWalk.ClockBridge

open Filter Set
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ArrivalCount
open InfiniteVolume

/-- Proof fields of a `JumpClock` are irrelevant once the jump-time function
is fixed. -/
lemma jumpClock_ext {c c' : JumpClock} (h : c.jumpTime = c'.jumpTime) : c = c' := by
  cases c
  cases c'
  simpa only [JumpClock.mk.injEq] using h

/-- The good-fibre predicates used by the exact-arrival and quenched-clock
modules are equivalent for the canonical gap coordinates. -/
theorem goodRateTwoGapsOfGoodPath (g : RateTwoClockSpace)
    (h : ArrivalCount.GoodPath canonicalGap g) : GoodRateTwoGaps g where
  positive := h.interarrival_pos
  unbounded t := h.unbounded t

/-- The reverse good-fibre adapter, with no change to the underlying gaps. -/
theorem goodPathOfGoodRateTwoGaps (g : RateTwoClockSpace)
    (h : GoodRateTwoGaps g) : ArrivalCount.GoodPath canonicalGap g where
  interarrival_pos := h.positive
  unbounded t := h.unbounded t

/-- On the good fibre, the two explicit clock structures are the same clock. -/
theorem canonical_jumpClock_eq (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g) :
    ArrivalCount.jumpClock canonicalGap g (goodPathOfGoodRateTwoGaps g hg) =
      goodJumpClock g hg := by
  apply jumpClock_ext
  rfl

/-- The fixed-time canonical count is exactly the `Nat.find` count used by the
quenched continuous trajectory on its good fibre. -/
theorem canonical_count_eq_goodJumpClock_count (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (t : ℝ≥0) :
    SquareIce.FixedTimePoisson.count canonicalGap t g =
      (goodJumpClock g hg).count (t : ℝ) := by
  rw [canonical_count_eq_arrivalNCardNN,
    ArrivalCount.arrivalNCardNN_eq_jumpClock_count canonicalGap g
      (goodPathOfGoodRateTwoGaps g hg) t,
    canonical_jumpClock_eq g hg]

/-- The realized trajectory uses the canonical fixed-time count on its good
fibre.  There is no assertion about the regular-clock fallback off that fibre. -/
theorem quenchedContinuousPath_eq_walkState_canonical_count
    (start : Lattice) (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (C : ℕ → Choice) (t : ℝ≥0) :
    quenchedContinuousPath start (g, C) (t : ℝ) =
      walkState start C (SquareIce.FixedTimePoisson.count canonicalGap t g) := by
  rw [quenchedContinuousPath_of_good start g hg C (t : ℝ),
    canonical_count_eq_goodJumpClock_count g hg t]

end SquareIce.FullPlaneWalk.ClockBridge

namespace SquareIce.FullPlaneWalk.ClockBridge

open Filter Set
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ArrivalCount
open InfiniteVolume

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma expMeasure_Iic_real {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Set.Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_cdf, cdf_expMeasure_eq hr]

/-- Exponential laws make every interarrival gap strictly positive almost
surely.  This is a marginal-law consequence, not an independence assertion. -/
theorem ae_interarrival_pos {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) :
    ∀ᵐ ω ∂P, ∀ i, 0 < T i ω := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have h := (hT i).measure_eq (p := fun x ↦ x ≤ 0) measurableSet_Iic
  change P {ω | T i ω ≤ 0} = expMeasure r (Set.Iic 0) at h
  simpa [expMeasure_Iic_real (NNReal.coe_pos.mpr hr) 0] using h

/-- Under the actual joint independence hypothesis, partial sums of positive
exponential gaps diverge almost surely.  The proof applies the strong law to
bounded gap truncations, so no moment machinery beyond the existing laws is
required. -/
theorem ae_arrivalTime_tendsto {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ SquareIce.FixedTimePoisson.arrivalTime T n ω)
      atTop atTop := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hr)
  have := (hT 0).isProbabilityMeasure
  let f : ℝ → ℝ := (Set.Ioi 1).indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hint : Integrable (f ∘ T 0) P := by
    refine Integrable.of_bound
      (hf.comp_aemeasurable (hT 0).aemeasurable).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    change ‖f (T 0 ω)‖ ≤ 1
    by_cases h : 1 < T 0 ω <;> simp [f, h]
  have hmean : 0 < ∫ x, f x ∂expMeasure r := by
    change 0 < ∫ x, (Set.Ioi 1).indicator (fun _ ↦ (1 : ℝ)) x ∂expMeasure r
    rw [integral_indicator_const 1 measurableSet_Ioi, smul_eq_mul, mul_one]
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      ← cdf_eq_real, cdf_expMeasure_eq (NNReal.coe_pos.mpr hr)]
    simp only [if_pos (zero_le_one : (0 : ℝ) ≤ 1)]
    linarith [Real.exp_pos (-(r * (1 : ℝ)))]
  have hmean' : 0 < ∫ ω, (f ∘ T 0) ω ∂P := by
    rw [(hT 0).integral_comp hf.aestronglyMeasurable]
    exact hmean
  have hlim := strong_law_ae_real (fun i ↦ f ∘ T i) hint
    (fun i j hij ↦ (hind.indepFun hij).comp hf hf)
    (fun i ↦ ((hT i).identDistrib (hT 0)).comp hf)
  filter_upwards [hlim, ae_interarrival_pos hr hT] with ω hω hpos
  have hsum : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f (T i ω)) atTop atTop := by
    have h := Filter.Tendsto.atTop_mul_pos hmean'
      (tendsto_natCast_atTop_atTop (R := ℝ)) hω
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Function.comp_apply]
    field_simp
  apply Filter.tendsto_atTop_mono _ hsum
  intro n
  apply Finset.sum_le_sum
  intro i hi
  change (Set.Ioi 1).indicator (fun _ ↦ (1 : ℝ)) (T i ω) ≤ T i ω
  by_cases h : 1 < T i ω
  · simpa [h] using h.le
  · simpa [h] using (hpos i).le

/-- Almost every realization has exactly the good-path data needed by the
root's pathwise `JumpClock` dictionary. -/
theorem ae_goodPath {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) :
    ∀ᵐ ω ∂P, ArrivalCount.GoodPath T ω := by
  filter_upwards [ae_interarrival_pos hr hT, ae_arrivalTime_tendsto hr hT hind]
    with ω hpos hlim
  exact ArrivalCount.goodPath_of_pos_tendsto hpos hlim

/-- The concrete rate-two product clock is good almost surely: its fallback
clock is therefore needed only on a null fibre. -/
theorem ae_goodRateTwoGaps :
    ∀ᵐ g ∂rateTwoGapLaw, GoodRateTwoGaps g := by
  filter_upwards [ae_goodPath (P := rateTwoGapLaw)
    (T := fun i (g : RateTwoClockSpace) ↦ g i) (r := (2 : ℝ≥0))
    (by norm_num) hasLaw_rateTwoGap iIndepFun_rateTwoGap] with g hg
  exact goodRateTwoGapsOfGoodPath g hg

end SquareIce.FullPlaneWalk.ClockBridge

namespace SquareIce.FullPlaneWalk.ClockBridge

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open InfiniteVolume

/-- On the independent quenched product, almost every clock gives the canonical
fixed-time count in the actual continuous path at every nonnegative time. -/
theorem ae_quenchedContinuousPath_eq_walkState_canonical_count
    (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t : ℝ≥0,
      quenchedContinuousPath start z (t : ℝ) =
        walkState start z.2 (SquareIce.FixedTimePoisson.count canonicalGap t z.1) := by
  have hgood : ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 := by
    exact Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  intro t
  exact quenchedContinuousPath_eq_walkState_canonical_count start z.1 hz z.2 t

end SquareIce.FullPlaneWalk.ClockBridge
