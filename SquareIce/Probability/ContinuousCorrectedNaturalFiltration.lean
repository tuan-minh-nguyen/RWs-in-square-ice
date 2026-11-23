import SquareIce.Probability.RealTimeCountDeconditioning

set_option maxHeartbeats 400000

/-!
# The natural past of the continuous corrected trajectory

This file constructs the path-valued natural filtration of the literal
`continuousCorrectedProcess` on the realized jump clock. On every good
real-time count stratum, its entire past is reconstructed from the strict
clock/choice prefix used by `realTimePreStoppingMeasurableSpace`. The
resulting inclusion is one-way; the two sigma-algebras are not identified.

The inclusion lets the global pre-stopping increment law be restricted to the
natural path past. Together with monotonicity it gives a two-real-time tower
identity for the later raw increment. The nonzero age--drift correction is
retained. This is not yet a martingale theorem for two values of the
continuous corrected process itself.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival

/-- Holding times of the total realized clock, including its explicit regular
fallback off the good fibre. -/
noncomputable def realizedHoldingTime (g : RateTwoClockSpace) (k : ℕ) : ℝ :=
  (realizedJumpClock g).holdingTime k

lemma realizedHoldingTime_of_good (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (k : ℕ) : realizedHoldingTime g k = g k := by
  rw [realizedHoldingTime, realizedJumpClock_of_good g hg]
  cases k with
  | zero =>
      change arrivalTime g 0 - 0 = g 0
      simp [arrivalTime]
  | succ n =>
      change arrivalTime g (n + 1) - arrivalTime g n = g (n + 1)
      rw [arrivalTime_succ]
      ring

lemma realizedHoldingTime_of_not_good (g : RateTwoClockSpace)
    (hg : ¬GoodRateTwoGaps g) (k : ℕ) : realizedHoldingTime g k = 1 := by
  simp [realizedHoldingTime, realizedJumpClock, hg,
    JumpClock.regularClock_holdingTime]

lemma measurable_realizedHoldingTime (k : ℕ) :
    Measurable (fun g : RateTwoClockSpace => realizedHoldingTime g k) := by
  classical
  rw [show (fun g : RateTwoClockSpace => realizedHoldingTime g k) =
      fun g => if GoodRateTwoGaps g then g k else 1 by
    funext g
    by_cases hg : GoodRateTwoGaps g
    · rw [if_pos hg, realizedHoldingTime_of_good g hg]
    · rw [if_neg hg, realizedHoldingTime_of_not_good g hg]]
  exact Measurable.ite measurableSet_goodRateTwoGaps (measurable_pi_apply k)
    measurable_const

/-- The realized cardinality count, with the same explicit fallback as the
realized clock. -/
lemma realizedCount_eq_of_good (g : RateTwoClockSpace)
    (hg : GoodRateTwoGaps g) (t : ℝ≥0) :
    ClockBridge.realizedCount g t = count canonicalGap t g := by
  rw [ClockBridge.realizedCount, realizedJumpClock_of_good g hg]
  exact (ClockBridge.canonical_count_eq_goodJumpClock_count g hg t).symm

lemma measurable_realizedCount (t : ℝ≥0) :
    Measurable (fun g : RateTwoClockSpace => ClockBridge.realizedCount g t) := by
  classical
  rw [show (fun g : RateTwoClockSpace => ClockBridge.realizedCount g t) =
      fun g => if GoodRateTwoGaps g then count canonicalGap t g
        else JumpClock.regularClock.count (t : ℝ) by
    funext g
    by_cases hg : GoodRateTwoGaps g
    · rw [if_pos hg, realizedCount_eq_of_good g hg]
    · simp [ClockBridge.realizedCount, realizedJumpClock, hg]]
  exact Measurable.ite measurableSet_goodRateTwoGaps
    (SquareIce.FixedTimePoisson.IncrementDeconditioning.measurable_count
      measurable_canonicalGap t) measurable_const

/-- The holding start is the sum of all preceding completed holding times. -/
lemma jumpClock_holdingStart_eq_sum_holdingTime (c : JumpClock) (n : ℕ) :
    c.holdingStart n = ∑ k ∈ Finset.range n, c.holdingTime k := by
  induction n with
  | zero => simp [JumpClock.holdingStart]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      change c.jumpTime n = c.holdingStart n +
        (c.jumpTime n - c.holdingStart n)
      ring

/-- A finite raw Dynkin sum together with its unfinished age--drift term.
Unlike the completed-plus-next-correction formula, this expression at count
`n` never uses choice `n` or any later choice. -/
def rawCorrectedValue (T : ℕ → ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) (t : ℝ) : ℂ :=
  completedJumpRawProcess i F ω start n (T, C) -
    ((t - ∑ k ∈ Finset.range n, T k : ℝ) : ℂ) *
      continuousCorrectedDrift i F ω start C n

/-- Exact finite-sum form of the continuous corrected process for every jump
clock, not merely for its good exponential realization. -/
theorem continuousCorrectedProcess_eq_rawCorrectedValue
    (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) :
    continuousCorrectedProcess clock i F ω start C t =
      rawCorrectedValue (fun k => clock.holdingTime k) i F ω start C
        (clock.count t) t := by
  rw [continuousCorrectedProcess_eq_sum_dynkinInnovations]
  unfold rawCorrectedValue completedJumpRawProcess rawContinuousDynkinInnovation
    continuousDynkinInnovation rateTwoCenteredHolding
  rw [jumpClock_holdingStart_eq_sum_holdingTime]

/-- The exact finite-sum representation on the total realized clock. -/
noncomputable def realizedRawCorrectedValue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  rawCorrectedValue (realizedHoldingTime z.1) i F ω start z.2
    (ClockBridge.realizedCount z.1 t) (t : ℝ)

theorem continuousCorrectedProcess_realized_eq_rawCorrectedValue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) :
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ) =
      realizedRawCorrectedValue i F ω start t z := by
  change continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ) =
    rawCorrectedValue (fun k => (realizedJumpClock z.1).holdingTime k)
      i F ω start z.2 ((realizedJumpClock z.1).count (t : ℝ)) (t : ℝ)
  exact continuousCorrectedProcess_eq_rawCorrectedValue
    (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)

/-- Fixed-count measurability of the finite raw expression. -/
lemma measurable_rawCorrectedValue_at_count
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) (t : ℝ) :
    Measurable (fun z : QuenchedSpace =>
      rawCorrectedValue z.1 i F ω start z.2 n t) := by
  unfold rawCorrectedValue
  apply Measurable.sub
  · exact ((adapted_completedJumpRawProcess i F ω start n).mono
      (completedJumpFiltration.le n)).measurable
  · apply Measurable.mul
    · exact Complex.measurable_ofReal.comp (measurable_const.sub
        (Finset.measurable_sum _ (fun k _hk =>
          (measurable_pi_apply k).comp measurable_fst)))
    · exact (stronglyMeasurable_continuousCorrectedDrift
        i F ω start n).measurable.comp measurable_snd

/-- Fixed-count measurability, summed over the countable count coordinate. -/
lemma measurable_rawCorrectedValue_uncurried
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ) :
    Measurable (fun q : QuenchedSpace × ℕ =>
      rawCorrectedValue q.1.1 i F ω start q.1.2 q.2 t) := by
  apply measurable_from_prod_countable_left
  intro n
  exact measurable_rawCorrectedValue_at_count i F ω start n t

lemma measurable_realizedRawCorrectedValue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    Measurable (realizedRawCorrectedValue i F ω start t) := by
  have hT : Measurable (fun z : QuenchedSpace =>
      (fun k => realizedHoldingTime z.1 k)) := by
    exact measurable_pi_lambda _ (fun k =>
      (measurable_realizedHoldingTime k).comp measurable_fst)
  have hTC : Measurable (fun z : QuenchedSpace =>
      ((fun k => realizedHoldingTime z.1 k), z.2)) := hT.prodMk measurable_snd
  have hn : Measurable (fun z : QuenchedSpace =>
      ClockBridge.realizedCount z.1 t) :=
    (measurable_realizedCount t).comp measurable_fst
  change Measurable ((fun q : QuenchedSpace × ℕ =>
      rawCorrectedValue q.1.1 i F ω start q.1.2 q.2 (t : ℝ)) ∘
    (fun z : QuenchedSpace =>
      (((fun k => realizedHoldingTime z.1 k), z.2),
        ClockBridge.realizedCount z.1 t)))
  exact (measurable_rawCorrectedValue_uncurried i F ω start (t : ℝ)).comp
    (hTC.prodMk hn)

/-- Ambient measurability of the literal realized continuous process at every
nonnegative deterministic time, including the fallback fibre. -/
theorem measurable_realized_continuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    Measurable (fun z : QuenchedSpace =>
      continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)) := by
  rw [show (fun z : QuenchedSpace =>
      continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)) =
      realizedRawCorrectedValue i F ω start t by
    funext z
    exact continuousCorrectedProcess_realized_eq_rawCorrectedValue i F ω start t z]
  exact measurable_realizedRawCorrectedValue i F ω start t

/-- The data carried by the real-time pre-stopping past after `a+1`
completed arrivals. -/
abbrev RealTimePastData (a : ℕ) :=
  (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)

/-- The corrected value reconstructed solely from that strict prefix. -/
noncomputable def prefixCorrectedValue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℕ) (p : RealTimePastData a) (t : ℝ≥0) : ℂ :=
  rawCorrectedValue (prefixExtend (a + 1) p.1) i F ω start
    (prefixChoices p.2) (prefixCount (a + 1) p.1 t) (t : ℝ)

lemma measurable_prefixChoices_data (a j : ℕ) :
    Measurable (fun p : RealTimePastData a => prefixChoices p.2 j) := by
  classical
  by_cases hj : j ≤ a
  · have heq : (fun p : RealTimePastData a => prefixChoices p.2 j) =
        (fun p => p.2 ⟨j, Finset.mem_Iic.mpr hj⟩) := by
      funext p
      simp [prefixChoices, hj]
    rw [heq]
    change Measurable ((fun h : (i : ↥(Finset.Iic a)) → Choice =>
      h ⟨j, Finset.mem_Iic.mpr hj⟩) ∘ (fun p : RealTimePastData a => p.2))
    exact (measurable_pi_apply _).comp measurable_snd
  · simp [prefixChoices, hj]

lemma measurable_prefixCorrectedValue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℕ) (t : ℝ≥0) :
    Measurable (prefixCorrectedValue i F ω start a · t) := by
  have hT : Measurable (fun p : RealTimePastData a =>
      (fun j => prefixExtend (a + 1) p.1 j)) := by
    exact measurable_pi_lambda _ (fun j =>
      (measurable_prefixExtend (a + 1) j).comp measurable_fst)
  have hC : Measurable (fun p : RealTimePastData a => prefixChoices p.2) := by
    exact measurable_pi_lambda _ (fun j => measurable_prefixChoices_data a j)
  have hn : Measurable (fun p : RealTimePastData a =>
      prefixCount (a + 1) p.1 t) :=
    (measurable_prefixCount (a + 1) t).comp measurable_fst
  change Measurable ((fun q : QuenchedSpace × ℕ =>
      rawCorrectedValue q.1.1 i F ω start q.1.2 q.2 (t : ℝ)) ∘
    (fun p : RealTimePastData a =>
      (((fun j => prefixExtend (a + 1) p.1 j), prefixChoices p.2),
        prefixCount (a + 1) p.1 t)))
  exact (measurable_rawCorrectedValue_uncurried i F ω start (t : ℝ)).comp
    ((hT.prodMk hC).prodMk hn)

lemma measurable_prefixCorrectedValue_realTimePast
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℕ) (t : ℝ≥0) :
    Measurable[MeasurableSpace.comap (realTimePast a) inferInstance]
      (fun z : QuenchedSpace =>
        prefixCorrectedValue i F ω start a (realTimePast a z) t) := by
  exact (measurable_prefixCorrectedValue i F ω start a t).comp
    (Measurable.of_comap_le le_rfl)

/-- Before the first arrival the raw value is independent of both sequences. -/
lemma rawCorrectedValue_zero
    (T : ℕ → ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) :
    rawCorrectedValue T i F ω start C 0 t =
      -(t : ℂ) * (drift i (translate start ω) +
        complexEnvironmentGenerator F.toFun (translate start ω)) := by
  simp [rawCorrectedValue, completedJumpRawProcess,
    continuousCorrectedDrift, environmentSeen]

lemma continuousCorrectedDrift_congr_of_choice_prefix
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (C D : ℕ → Choice) (n : ℕ) (hCD : ∀ j < n, C j = D j) :
    continuousCorrectedDrift i F ω start C n =
      continuousCorrectedDrift i F ω start D n := by
  have hw : walkState start C n = walkState start D n :=
    walkState_congr_of_choice_prefix start C D n hCD
  simp only [continuousCorrectedDrift, environmentSeen, hw]

lemma rawContinuousDynkinInnovation_congr
    (T U : ℕ → ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C D : ℕ → Choice) (j : ℕ)
    (hT : T j = U j) (hCD : ∀ l < j + 1, C l = D l) :
    rawContinuousDynkinInnovation T i F ω start C j =
      rawContinuousDynkinInnovation U i F ω start D j := by
  have hMzero : correctedSkeletonMartingale i F ω start C j =
      correctedSkeletonMartingale i F ω start D j :=
    correctedSkeletonMartingale_congr_of_choice_prefix i F ω start C D j
      (fun l hl => hCD l (Nat.lt_succ_of_lt hl))
  have hMsucc : correctedSkeletonMartingale i F ω start C (j + 1) =
      correctedSkeletonMartingale i F ω start D (j + 1) :=
    correctedSkeletonMartingale_congr_of_choice_prefix i F ω start C D (j + 1) hCD
  have hcorr : correctedSkeletonInnovation i F ω start C j =
      correctedSkeletonInnovation i F ω start D j := by
    calc
      _ = correctedSkeletonMartingale i F ω start C (j + 1) -
          correctedSkeletonMartingale i F ω start C j := by
        rw [correctedSkeletonMartingale_succ_eq_add_innovation]
        ring
      _ = correctedSkeletonMartingale i F ω start D (j + 1) -
          correctedSkeletonMartingale i F ω start D j := by rw [hMzero, hMsucc]
      _ = _ := by
        rw [correctedSkeletonMartingale_succ_eq_add_innovation]
        ring
  have hdrift := continuousCorrectedDrift_congr_of_choice_prefix
    i F ω start C D j (fun l hl => hCD l (Nat.lt_succ_of_lt hl))
  unfold rawContinuousDynkinInnovation rateTwoCenteredHolding
  rw [hcorr, hT, hdrift]

/-- On the `a+1` stratum, a raw value at any earlier count needs exactly the
real-time past: gaps before `a+1` and choices through `a`. -/
lemma rawCorrectedValue_realized_eq_prefix
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (a n : ℕ)
    (hn : n ≤ a + 1) (t : ℝ) :
    rawCorrectedValue (realizedHoldingTime z.1) i F ω start z.2 n t =
      rawCorrectedValue (prefixExtend (a + 1) (realTimePast a z).1)
        i F ω start (prefixChoices (realTimePast a z).2) n t := by
  have hchoice {l : ℕ} (hl : l ≤ a) :
      prefixChoices (realTimePast a z).2 l = z.2 l := by
    simp [realTimePast, prefixChoices, frestrictLe_apply, hl]
  have hT {j : ℕ} (hj : j < a + 1) :
      realizedHoldingTime z.1 j =
        prefixExtend (a + 1) (realTimePast a z).1 j := by
    rw [realizedHoldingTime_of_good z.1 hg]
    simp [prefixExtend, gapPrefix, realTimePast, quenchedGap, hj]
  have hraw {j : ℕ} (hj : j < n) :
      rawContinuousDynkinInnovation (realizedHoldingTime z.1)
          i F ω start z.2 j =
        rawContinuousDynkinInnovation
          (prefixExtend (a + 1) (realTimePast a z).1)
          i F ω start (prefixChoices (realTimePast a z).2) j := by
    apply rawContinuousDynkinInnovation_congr
    · exact hT (hj.trans_le hn)
    · intro l hl
      have hla : l ≤ a := by omega
      exact (hchoice hla).symm
  have hcompleted : completedJumpRawProcess i F ω start n
        (realizedHoldingTime z.1, z.2) =
      completedJumpRawProcess i F ω start n
        (prefixExtend (a + 1) (realTimePast a z).1,
          prefixChoices (realTimePast a z).2) := by
    unfold completedJumpRawProcess
    exact Finset.sum_congr rfl (fun j hj => hraw (Finset.mem_range.mp hj))
  have hsum : (∑ j ∈ Finset.range n, realizedHoldingTime z.1 j) =
      ∑ j ∈ Finset.range n, prefixExtend (a + 1) (realTimePast a z).1 j := by
    exact Finset.sum_congr rfl (fun j hj => hT ((Finset.mem_range.mp hj).trans_le hn))
  have hdrift : continuousCorrectedDrift i F ω start z.2 n =
      continuousCorrectedDrift i F ω start (prefixChoices (realTimePast a z).2) n := by
    apply continuousCorrectedDrift_congr_of_choice_prefix
    intro l hl
    have hla : l ≤ a := by omega
    exact (hchoice hla).symm
  unfold rawCorrectedValue
  rw [hcompleted, hsum, hdrift]

lemma realizedRawCorrectedValue_eq_prefix_on_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} {a : ℕ} {z : QuenchedSpace}
    (hts : t ≤ s) (hz : z ∈ goodRealTimeStratum s (a + 1)) :
    realizedRawCorrectedValue i F ω start t z =
      prefixCorrectedValue i F ω start a (realTimePast a z) t := by
  have hg' : SquareIce.FullPlaneWalk.ArrivalCount.GoodPath quenchedGap z :=
    ⟨hz.2.positive, hz.2.unbounded⟩
  have hcount : ClockBridge.realizedCount z.1 t =
      prefixCount (a + 1) (realTimePast a z).1 t := by
    rw [realizedCount_eq_of_good z.1 hz.2]
    change count quenchedGap t z = prefixCount (a + 1)
      (gapPrefix quenchedGap (a + 1) z) t
    exact count_eq_prefixCount_of_mem_straddle quenchedGap z hg' hts (a + 1) hz.1
  have hsend : (goodJumpClock z.1 hz.2).count (s : ℝ) = a + 1 :=
    goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1
  have hnreal : ClockBridge.realizedCount z.1 t ≤ a + 1 := by
    rw [realizedCount_eq_of_good z.1 hz.2,
      ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hz.2]
    exact ((goodJumpClock z.1 hz.2).monotone_count
      (NNReal.coe_le_coe.mpr hts)).trans_eq hsend
  have hn : prefixCount (a + 1) (realTimePast a z).1 t ≤ a + 1 := by
    rw [← hcount]
    exact hnreal
  unfold realizedRawCorrectedValue prefixCorrectedValue
  rw [hcount]
  exact rawCorrectedValue_realized_eq_prefix i F ω start z hz.2 a _ hn (t : ℝ)

lemma realizedRawCorrectedValue_eq_initial_on_zero_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} {z : QuenchedSpace}
    (hts : t ≤ s) (hz : z ∈ goodRealTimeStratum s 0) :
    realizedRawCorrectedValue i F ω start t z =
      -(t : ℂ) * (drift i (translate start ω) +
        complexEnvironmentGenerator F.toFun (translate start ω)) := by
  have hsend : (goodJumpClock z.1 hz.2).count (s : ℝ) = 0 :=
    goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1
  have hcount : ClockBridge.realizedCount z.1 t = 0 := by
    rw [realizedCount_eq_of_good z.1 hz.2,
      ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hz.2]
    apply Nat.le_zero.mp
    exact ((goodJumpClock z.1 hz.2).monotone_count
      (NNReal.coe_le_coe.mpr hts)).trans_eq hsend
  unfold realizedRawCorrectedValue
  rw [hcount]
  exact rawCorrectedValue_zero (realizedHoldingTime z.1) i F ω start z.2 (t : ℝ)

/-- The whole continuous corrected path through `s`, indexed by the literal
bounded time subtype. -/
noncomputable def correctedPastPath
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : Set.Iic s → ℂ :=
  fun t => continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (t.1 : ℝ)

lemma measurable_correctedPastPath
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : Measurable (correctedPastPath i F ω start s) := by
  exact measurable_pi_lambda _ (fun t =>
    measurable_realized_continuousCorrectedProcess i F ω start t.1)

theorem correctedPastPath_eq_prefix_on_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {a : ℕ} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s (a + 1)) :
    correctedPastPath i F ω start s z =
      fun t => prefixCorrectedValue i F ω start a (realTimePast a z) t.1 := by
  funext t
  change continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (t.1 : ℝ) = _
  rw [continuousCorrectedProcess_realized_eq_rawCorrectedValue]
  exact realizedRawCorrectedValue_eq_prefix_on_stratum i F ω start t.2 hz

theorem correctedPastPath_eq_initial_on_zero_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s 0) :
    correctedPastPath i F ω start s z =
      fun t => -(t.1 : ℂ) * (drift i (translate start ω) +
        complexEnvironmentGenerator F.toFun (translate start ω)) := by
  funext t
  change continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (t.1 : ℝ) = _
  rw [continuousCorrectedProcess_realized_eq_rawCorrectedValue]
  exact realizedRawCorrectedValue_eq_initial_on_zero_stratum i F ω start t.2 hz

/-- The coordinate-generated sigma algebra of the corrected path through `s`.
The path-valued comap is exactly the product-sigma-algebra generated by all
evaluations at times at most `s`. -/
@[instance_reducible] noncomputable def correctedPastSigma
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : MeasurableSpace QuenchedSpace :=
  MeasurableSpace.comap (correctedPastPath i F ω start s) inferInstance

lemma measurable_correctedPastPath_own
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : Measurable[correctedPastSigma i F ω start s]
      (correctedPastPath i F ω start s) :=
  Measurable.of_comap_le le_rfl

lemma correctedPastSigma_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : correctedPastSigma i F ω start s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
  (measurable_correctedPastPath i F ω start s).comap_le

lemma correctedPastSigma_mono
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Monotone (correctedPastSigma i F ω start) := by
  intro s t hst
  let R : (Set.Iic t → ℂ) → (Set.Iic s → ℂ) :=
    fun x u => x ⟨u.1, u.2.trans hst⟩
  have hR : Measurable R := by
    exact measurable_pi_lambda _ (fun u =>
      measurable_pi_apply (⟨u.1, u.2.trans hst⟩ : Set.Iic t))
  have heq : correctedPastPath i F ω start s =
      R ∘ correctedPastPath i F ω start t := rfl
  have hm : Measurable[correctedPastSigma i F ω start t]
      (correctedPastPath i F ω start s) := by
    rw [heq]
    exact hR.comp (measurable_correctedPastPath_own i F ω start t)
  exact hm.comap_le

/-- The natural filtration of the quenched continuous corrected trajectory. -/
noncomputable def correctedNaturalFiltration
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace QuenchedSpace) where
  seq := correctedPastSigma i F ω start
  mono' := correctedPastSigma_mono i F ω start
  le' := correctedPastSigma_le i F ω start

/-- The actual continuous corrected values are adapted to their own path
filtration, not merely to an ambient or count-stratified one. -/
theorem stronglyAdapted_realized_continuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted (correctedNaturalFiltration i F ω start)
      (fun t z => continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) := by
  intro t
  exact ((measurable_pi_apply (⟨t, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic t)).comp
    (measurable_correctedPastPath_own i F ω start t)).stronglyMeasurable

/-- The literal corrected path is measurable for the global stratified
pre-stopping past. On each good stratum the test set agrees with the initial
constant or with a test set from the literal real-time prefix. -/
theorem measurable_correctedPastPath_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : Measurable[realTimePreStoppingMeasurableSpace s]
      (correctedPastPath i F ω start s) := by
  refine @measurable_pi_lambda QuenchedSpace (Set.Iic s) (fun _ => ℂ)
    (realTimePreStoppingMeasurableSpace s) (fun _ => inferInstance)
    (correctedPastPath i F ω start s) ?_
  intro t C hC
  refine ⟨measurable_realized_continuousCorrectedProcess i F ω start t.1 hC,
    fun k => ?_⟩
  cases k with
  | zero =>
      let v : ℂ := -(t.1 : ℂ) * (drift i (translate start ω) +
        complexEnvironmentGenerator F.toFun (translate start ω))
      refine ⟨(fun _ : QuenchedSpace => v) ⁻¹' C, measurable_const hC, ?_⟩
      ext z
      by_cases hz : z ∈ goodRealTimeStratum s 0
      · have heq := congrFun
          (correctedPastPath_eq_initial_on_zero_stratum i F ω start hz) t
        change ((correctedPastPath i F ω start s z t ∈ C) ∧
          z ∈ goodRealTimeStratum s 0) ↔ (v ∈ C ∧ z ∈ goodRealTimeStratum s 0)
        rw [heq]
      · simp [hz]
  | succ a =>
      refine ⟨(fun z : QuenchedSpace =>
        prefixCorrectedValue i F ω start a (realTimePast a z) t.1) ⁻¹' C,
        measurable_prefixCorrectedValue_realTimePast i F ω start a t.1 hC, ?_⟩
      ext z
      by_cases hz : z ∈ goodRealTimeStratum s (a + 1)
      · have heq := congrFun
          (correctedPastPath_eq_prefix_on_stratum i F ω start hz) t
        change ((correctedPastPath i F ω start s z t ∈ C) ∧
          z ∈ goodRealTimeStratum s (a + 1)) ↔
          (prefixCorrectedValue i F ω start a (realTimePast a z) t.1 ∈ C ∧
            z ∈ goodRealTimeStratum s (a + 1))
        rw [heq]
      · simp [hz]

/-- **Natural-path past is contained in the global pre-stopping past.** No
reverse inclusion or equality is asserted. -/
theorem correctedPastSigma_le_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : correctedPastSigma i F ω start s ≤
      realTimePreStoppingMeasurableSpace s :=
  (measurable_correctedPastPath_preStopping i F ω start s).comap_le

/-- Restrict the global pre-stopping law to the corrected trajectory's own
past. The age correction generally remains random under this smaller past. -/
theorem condExp_realizedNextRawInnovation_natural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {t : ℝ≥0} (ht : 0 < t) :
    let P := independentQuenchedLaw ω start
    P[realizedNextRawInnovation i F ω start t |
      correctedNaturalFiltration i F ω start t] =ᵐ[P]
    P[realizedNegAgeDriftCorrection i F ω start t |
      correctedNaturalFiltration i F ω start t] := by
  let P := independentQuenchedLaw ω start
  have hmN : correctedNaturalFiltration i F ω start t ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    (correctedNaturalFiltration i F ω start).le t
  have hmP : realTimePreStoppingMeasurableSpace t ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le t
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmP) := isFiniteMeasure_trim hmP
  let _ : SigmaFinite (P.trim hmP) := inferInstance
  have htower := condExp_condExp_of_le
    (f := realizedNextRawInnovation i F ω start t)
    (μ := P) (m₀ := inferInstance)
    (m₁ := correctedNaturalFiltration i F ω start t)
    (m₂ := realTimePreStoppingMeasurableSpace t)
    (correctedPastSigma_le_preStopping i F ω start t) hmP
  have hlaw := condExp_congr_ae
    (m := correctedNaturalFiltration i F ω start t)
    (condExp_realizedNextRawInnovation_preStopping i F ω start ht)
  simpa only [P] using htower.symm.trans hlaw

/-- **Two-real-time natural-past tower for the later raw increment.** The
inner law comes from the global pre-stopping theorem, and every occurrence of
`realizedNegAgeDriftCorrection` remains explicit. This statement does not
identify the increment with a difference of two continuous-time path values. -/
theorem twoTime_condExp_realizedNextRawInnovation_natural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    let P := independentQuenchedLaw ω start
    P[P[realizedNextRawInnovation i F ω start t |
      correctedNaturalFiltration i F ω start t] |
        correctedNaturalFiltration i F ω start s] =ᵐ[P]
    P[realizedNegAgeDriftCorrection i F ω start t |
      correctedNaturalFiltration i F ω start s] := by
  let P := independentQuenchedLaw ω start
  have hmT : correctedNaturalFiltration i F ω start t ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    (correctedNaturalFiltration i F ω start).le t
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmT) := isFiniteMeasure_trim hmT
  let _ : SigmaFinite (P.trim hmT) := inferInstance
  have hinner := condExp_congr_ae
    (m := correctedNaturalFiltration i F ω start s)
    (condExp_realizedNextRawInnovation_natural i F ω start ht)
  have htower := condExp_condExp_of_le
    (f := realizedNegAgeDriftCorrection i F ω start t)
    (μ := P) (m₀ := inferInstance)
    (m₁ := correctedNaturalFiltration i F ω start s)
    (m₂ := correctedNaturalFiltration i F ω start t)
    ((correctedNaturalFiltration i F ω start).mono hst) hmT
  simpa only [P] using hinner.trans htower

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
