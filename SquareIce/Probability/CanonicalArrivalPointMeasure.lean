/-
The canonical exponential arrivals as a random counting measure.

The Giry-measurability argument is an independent Lean 4.33.1 adaptation of
`ElboimSly/Foundations/PPP/Giry.lean` in scottnarmstrong/elboim-sly at
commit 3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46 (Apache-2.0).
Only the random-measure construction and its exact pathwise count dictionary
are proved here.  No disjoint-cylinder Poisson law or independent-increment
statement is asserted.
-/
import SquareIce.Probability.ClockBridge

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge

/-- The nonnegative realization of the `(n + 1)`-st canonical partial sum.
On a good fibre no truncation occurs. -/
noncomputable def pointTime (g : RateTwoClockSpace) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g)

/-- The locally finite (on the good fibre) counting measure with one unit
atom at each canonical arrival.  This is total: bad fibres can have atoms
at zero, and are not identified with a regular-clock fallback. -/
noncomputable def pointMeasure (g : RateTwoClockSpace) : Measure ℝ≥0 :=
  Measure.sum (fun n => Measure.dirac (pointTime g n))

/-- The two infinite-product laws are definitionally the same object. -/
theorem canonicalGapMeasure_eq_rateTwoGapLaw :
    canonicalGapMeasure = rateTwoGapLaw := rfl

lemma measurable_pointTime (n : ℕ) : Measurable (fun g => pointTime g n) := by
  apply Measurable.real_toNNReal
  unfold SquareIce.FixedTimePoisson.arrivalTime canonicalGap
  fun_prop

/-- Giry measurability follows from measurability of every evaluation. -/
theorem measurable_pointMeasure : Measurable pointMeasure := by
  have hterm (n : ℕ) : Measurable (fun g => Measure.dirac (pointTime g n)) :=
    Measure.measurable_dirac.comp (measurable_pointTime n)
  rw [Measure.measurable_measure]
  intro A hA
  simp_rw [pointMeasure, Measure.sum_apply _ hA]
  exact Measurable.tsum fun n => (Measure.measurable_coe hA).comp (hterm n)

/-- Evaluation of a sum of Dirac measures is the extended cardinality of
its index carrier.  This formula does not need a good-path hypothesis. -/
theorem pointMeasure_apply (g : RateTwoClockSpace) {A : Set ℝ≥0}
    (hA : MeasurableSet A) :
    pointMeasure g A = ({n | pointTime g n ∈ A}.encard : ℝ≥0∞) := by
  rw [pointMeasure, Measure.sum_apply _ hA]
  simp_rw [Measure.dirac_apply' _ hA]
  let S : Set ℕ := {n | pointTime g n ∈ A}
  calc
    (∑' i, A.indicator (fun _ => (1 : ℝ≥0∞)) (pointTime g i)) =
        ∑' i, S.indicator (fun _ => (1 : ℝ≥0∞)) i := by
      apply tsum_congr
      intro n
      by_cases hn : pointTime g n ∈ A <;> simp [S, hn]
    _ = ∑' _ : S, (1 : ℝ≥0∞) := (tsum_subtype S (fun _ => 1)).symm
    _ = _ := ENNReal.tsum_set_one S

lemma pointTime_mem_Iic_iff (g : RateTwoClockSpace) (n : ℕ) (t : ℝ≥0) :
    pointTime g n ∈ Set.Iic t ↔ SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g ≤ (t : ℝ) := by
  exact Real.toNNReal_le_iff_le_coe

lemma pointTime_mem_Ioc_iff (g : RateTwoClockSpace) (n : ℕ) (s t : ℝ≥0) :
    pointTime g n ∈ Set.Ioc s t ↔
      (s : ℝ) < SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g ∧
        SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g ≤ (t : ℝ) := by
  exact and_congr Real.lt_toNNReal_iff_coe_lt Real.toNNReal_le_iff_le_coe

/-- The closed counting interval `[0,t]` contains exactly the canonical
`Set.ncard` arrivals, including an arrival at `t`. -/
theorem pointMeasure_Iic (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (t : ℝ≥0) :
    pointMeasure g (Set.Iic t) = (count canonicalGap t g : ℝ≥0∞) := by
  rw [pointMeasure_apply g measurableSet_Iic]
  have hset : {n | pointTime g n ∈ Set.Iic t} =
      {n | SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g ≤ (t : ℝ)} := by
    ext n
    exact pointTime_mem_Iic_iff g n t
  rw [hset]
  have hp := goodPathOfGoodRateTwoGaps g hg
  have hfin : {n | SquareIce.FixedTimePoisson.arrivalTime canonicalGap
      (n + 1) g ≤ (t : ℝ)}.Finite := by
    simpa only [SquareIce.FullPlaneWalk.ArrivalCount.arrivalTime,
      SquareIce.FixedTimePoisson.arrivalTime] using
      SquareIce.FullPlaneWalk.ArrivalCount.finite_arrival_set canonicalGap g hp (t : ℝ)
  simpa only [count, ENat.toENNReal_coe] using
    congrArg ENat.toENNReal hfin.cast_ncard_eq.symm

/-- The point measure is finite on compact time sets on every good fibre. -/
theorem isFiniteMeasureOnCompacts_pointMeasure (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) : IsFiniteMeasureOnCompacts (pointMeasure g) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨t, ht⟩ := hK.bddAbove
  refine (measure_mono (show K ⊆ Set.Iic t from fun _ hx => ht hx)).trans_lt ?_
  rw [pointMeasure_Iic g hg t]
  simp

/-- In particular the canonical arrival point measure is locally finite in
Mathlib's neighbourhood sense on every good fibre. -/
theorem isLocallyFiniteMeasure_pointMeasure (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) : IsLocallyFiniteMeasure (pointMeasure g) := by
  let _ := isFiniteMeasureOnCompacts_pointMeasure g hg
  infer_instance


lemma finite_canonical_arrivals (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (t : ℝ) :
    {n | SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g ≤ t}.Finite := by
  have hp := goodPathOfGoodRateTwoGaps g hg
  simpa only [SquareIce.FullPlaneWalk.ArrivalCount.arrivalTime,
    SquareIce.FixedTimePoisson.arrivalTime] using
    SquareIce.FullPlaneWalk.ArrivalCount.finite_arrival_set canonicalGap g hp t

/-- The half-open interval `(s,t]` contains the exact natural-number
increment.  In particular it is zero when `s = t`; arrivals at `s` are
excluded and arrivals at `t` are included. -/
theorem pointMeasure_Ioc (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    {s t : ℝ≥0} (hst : s ≤ t) :
    pointMeasure g (Set.Ioc s t) =
      ((count canonicalGap t g - count canonicalGap s g : ℕ) : ℝ≥0∞) := by
  rw [pointMeasure_apply g measurableSet_Ioc]
  let St : Set ℕ := {n | SquareIce.FixedTimePoisson.arrivalTime canonicalGap
    (n + 1) g ≤ (t : ℝ)}
  let Ss : Set ℕ := {n | SquareIce.FixedTimePoisson.arrivalTime canonicalGap
    (n + 1) g ≤ (s : ℝ)}
  have hset : {n | pointTime g n ∈ Set.Ioc s t} = St \ Ss := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, St, Ss, pointTime_mem_Ioc_iff,
      not_le]
    tauto
  rw [hset]
  have hfin : St.Finite := finite_canonical_arrivals g hg (t : ℝ)
  have hsub : Ss ⊆ St := by
    intro n hn
    change SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g ≤ (s : ℝ) at hn
    change SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g ≤ (t : ℝ)
    exact hn.trans (mod_cast hst)
  calc
    _ = ((St \ Ss).ncard : ℝ≥0∞) := by
      simpa only [ENat.toENNReal_coe] using
        congrArg ENat.toENNReal (hfin.sdiff.cast_ncard_eq).symm
    _ = _ := by
      rw [Set.ncard_sdiff hsub (hfin.subset hsub)]
      rfl

/-- All closed-interval count identities hold simultaneously almost surely
under the actual rate-two product law. -/
theorem ae_pointMeasure_Iic :
    ∀ᵐ g ∂rateTwoGapLaw, ∀ t : ℝ≥0,
      pointMeasure g (Set.Iic t) = (count canonicalGap t g : ℝ≥0∞) := by
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact pointMeasure_Iic g hg

/-- All half-open increment identities hold simultaneously almost surely. -/
theorem ae_pointMeasure_Ioc :
    ∀ᵐ g ∂rateTwoGapLaw, ∀ (s t : ℝ≥0), s ≤ t →
      pointMeasure g (Set.Ioc s t) =
        ((count canonicalGap t g - count canonicalGap s g : ℕ) : ℝ≥0∞) := by
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact fun _ _ => pointMeasure_Ioc g hg

/-- The good local-finiteness conclusion holds almost surely. -/
theorem ae_isLocallyFiniteMeasure_pointMeasure :
    ∀ᵐ g ∂rateTwoGapLaw, IsLocallyFiniteMeasure (pointMeasure g) := by
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact isLocallyFiniteMeasure_pointMeasure g hg

lemma measurable_pointMeasure_apply {A : Set ℝ≥0} (hA : MeasurableSet A) :
    Measurable (fun g => pointMeasure g A) :=
  (Measure.measurable_coe hA).comp measurable_pointMeasure

/-- Strictly increasing real arrival times remain strictly increasing after
the nonnegative coercion on a good fibre. -/
theorem strictMono_pointTime (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g) :
    StrictMono (pointTime g) := by
  intro m n hmn
  have hlt : SquareIce.FixedTimePoisson.arrivalTime canonicalGap (m + 1) g <
      SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g := by
    rw [canonical_arrivalTime_shift, canonical_arrivalTime_shift]
    exact (goodJumpClock g hg).strictMono hmn
  have hpos : 0 < SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) g := by
    rw [canonical_arrivalTime_shift]
    exact (goodJumpClock g hg).first_pos.trans_le
      ((goodJumpClock g hg).strictMono.monotone (Nat.zero_le n))
  exact (Real.toNNReal_lt_toNNReal_iff hpos).2 hlt

/-- On a good fibre there are no double points: every singleton has point
measure at most one. -/
theorem pointMeasure_singleton_le_one (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (x : ℝ≥0) : pointMeasure g {x} ≤ 1 := by
  rw [pointMeasure_apply g (measurableSet_singleton x)]
  have henc : {n | pointTime g n ∈ ({x} : Set ℝ≥0)}.encard ≤ 1 :=
    Set.encard_le_one_iff.2 (by
      intro a b ha hb
      simp only [Set.mem_singleton_iff] at ha hb
      exact (strictMono_pointTime g hg).injective (ha.trans hb.symm))
  simpa using ENat.toENNReal_mono henc

/-- Simplicity holds simultaneously at every time point almost surely. -/
theorem ae_pointMeasure_singleton_le_one :
    ∀ᵐ g ∂rateTwoGapLaw, ∀ x : ℝ≥0, pointMeasure g {x} ≤ 1 := by
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact pointMeasure_singleton_le_one g hg

/-- Fixed-time consistency in the `ℝ≥0∞` count-law convention used by a
PPP.  The image of the ordinary Poisson law under `ℕ → ℝ≥0∞` is used here;
this theorem makes no assertion about a nontrivial disjoint family. -/
theorem hasLaw_pointMeasure_Iic (t : ℝ≥0) :
    HasLaw (fun g => pointMeasure g (Set.Iic t))
      ((poissonMeasure ((2 : ℝ≥0) * t)).map (fun n : ℕ => (n : ℝ≥0∞)))
      rateTwoGapLaw := by
  have hcount : HasLaw (count canonicalGap t)
      (poissonMeasure ((2 : ℝ≥0) * t)) rateTwoGapLaw := by
    rw [← canonicalGapMeasure_eq_rateTwoGapLaw]
    exact hasLaw_canonicalCount t
  have hc : MeasurePreserving (fun n : ℕ => (n : ℝ≥0∞))
      (poissonMeasure ((2 : ℝ≥0) * t))
      ((poissonMeasure ((2 : ℝ≥0) * t)).map (fun n : ℕ => (n : ℝ≥0∞))) :=
    ⟨measurable_of_countable _, rfl⟩
  apply (hc.hasLaw.fun_comp hcount).congr
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact pointMeasure_Iic g hg t

end SquareIce.FullPlaneWalk.ArrivalPointProcess
