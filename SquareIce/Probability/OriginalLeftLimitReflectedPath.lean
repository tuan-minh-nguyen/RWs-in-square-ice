/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardLabelledRealTimeReversal
import SquareIce.Analysis.O2BackwardReversalObstruction
import SquareIce.TorusLimit.EnvironmentCompact

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Terminal-anchored left-limit reversal on the original path

This module gives a finite-horizon realization of the manuscript convention
`η̂_s = η_(T-s)-`.  The source law is always the original augmented quenched
law.  On the good positive-count straddle stratum, sampling the genuine left
limits at the starts of the reversed holding intervals gives exactly the
already proved terminal-anchored reversed finite state path.  Its product law
is then transported from the original law, not postulated from the adjoint
interval estimate.

The natural finite reversed state-path filtration is `Filtration.piLE`.
The result is finite-dimensional: it is not an all-time path-space reversal,
a new martingale, or a J1 theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.FullPlaneWalk.O2BackwardReversalObstruction

/-- The literal left-limit reflected path, with no naive value reversal. -/
noncomputable def originalLeftLimitReflectedPath {E : Type*} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) (T s : ℝ) : E :=
  Function.leftLim (subordinatedPath c A) (T - s)

/-- On the initial holding cell, including its right endpoint, the original
left limit is the initial value. -/
theorem leftLim_subordinatedPath_of_le_first {E : Type*} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) {t : ℝ} (ht : t ≤ c.jumpTime 0) :
    Function.leftLim (subordinatedPath c A) t = A 0 := by
  apply leftLim_eq_of_tendsto
  apply (tendsto_congr' ?_).2 tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with s hs
  change A (c.count s) = A 0
  rw [(c.count_eq_zero_iff s).2 (hs.trans_le ht)]

/-- On a later half-open holding cell, including the arrival at its right
endpoint, the original left limit is the pre-arrival skeleton value. -/
theorem leftLim_subordinatedPath_of_mem_cell {E : Type*} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) {t : ℝ} {n : ℕ}
    (hlower : c.jumpTime n < t) (hupper : t ≤ c.jumpTime (n + 1)) :
    Function.leftLim (subordinatedPath c A) t = A (n + 1) := by
  apply leftLim_eq_of_tendsto
  apply (tendsto_congr' ?_).2 tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsLT hlower] with s hs
  change A (c.count s) = A (n + 1)
  rw [(c.count_eq_succ_iff s n).2 ⟨hs.1.le, hs.2.trans_le hupper⟩]

/-- At every original arrival, the reflected value is the original pre-jump
value, not the naive post-jump value. -/
theorem originalLeftLimitReflectedPath_arrival {E : Type*} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) (T : ℝ) (n : ℕ) :
    originalLeftLimitReflectedPath c A T (T - c.jumpTime n) = A n := by
  unfold originalLeftLimitReflectedPath
  rw [sub_sub_cancel]
  cases n with
  | zero => exact leftLim_subordinatedPath_of_le_first c A le_rfl
  | succ n =>
      exact leftLim_subordinatedPath_of_mem_cell c A
        (c.strictMono (Nat.lt_succ_self n)) le_rfl

/-- At a deterministic time in the interior of a holding cell, the reflected
value is the ordinary original value. -/
theorem originalLeftLimitReflectedPath_of_mem_open_cell
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) {T s : ℝ} {n : ℕ}
    (hlower : c.jumpTime n < T - s) (hupper : T - s < c.jumpTime (n + 1)) :
    originalLeftLimitReflectedPath c A T s = A (n + 1) := by
  exact leftLim_subordinatedPath_of_mem_cell c A hlower hupper.le

/-- The terminal coordinate is the original terminal value when the terminal
time is not an arrival. -/
theorem originalLeftLimitReflectedPath_zero_of_not_arrival
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) {T : ℝ}
    (hT : ∀ n, c.jumpTime n ≠ T) :
    originalLeftLimitReflectedPath c A T 0 = subordinatedPath c A T := by
  unfold originalLeftLimitReflectedPath subordinatedPath
  rw [sub_zero]
  cases hm : c.count T with
  | zero =>
      apply leftLim_subordinatedPath_of_le_first
      simpa only [hm] using (c.lt_jumpTime_count T).le
  | succ n =>
      apply leftLim_subordinatedPath_of_mem_cell c A
      · have hle : c.jumpTime n ≤ T := c.jumpTime_le_of_lt_count (by omega)
        exact lt_of_le_of_ne hle (hT n)
      · simpa only [hm] using (c.lt_jumpTime_count T).le

/-- The unreflected form of the pre-jump left-limit formula. -/
theorem leftLim_subordinatedPath_arrival {E : Type*} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) (n : ℕ) :
    Function.leftLim (subordinatedPath c A) (c.jumpTime n) = A n := by
  have h := originalLeftLimitReflectedPath_arrival c A 0 n
  simpa only [originalLeftLimitReflectedPath, sub_sub_cancel] using h

/-- Right continuity at an interior reflected arrival.  The value and every
value immediately to its right use the original left-limit state. -/
theorem continuousWithinAt_originalLeftLimitReflectedPath_arrival
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) (T : ℝ) (n : ℕ) :
    ContinuousWithinAt (originalLeftLimitReflectedPath c A T)
      (Set.Ioi (T - c.jumpTime n)) (T - c.jumpTime n) := by
  change Tendsto (originalLeftLimitReflectedPath c A T)
    (𝓝[>] (T - c.jumpTime n))
    (𝓝 (originalLeftLimitReflectedPath c A T (T - c.jumpTime n)))
  rw [originalLeftLimitReflectedPath_arrival c A T n]
  apply (tendsto_congr' ?_).2 tendsto_const_nhds
  cases n with
  | zero =>
      filter_upwards [self_mem_nhdsWithin] with s hs
      unfold originalLeftLimitReflectedPath
      apply leftLim_subordinatedPath_of_le_first
      change T - c.jumpTime 0 < s at hs
      linarith
  | succ n =>
      have hbound : T - c.jumpTime (n + 1) < T - c.jumpTime n := by
        have h := c.strictMono (Nat.lt_succ_self n)
        linarith
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hbound)] with s hs hsb
      unfold originalLeftLimitReflectedPath
      apply leftLim_subordinatedPath_of_mem_cell
      · change s < T - c.jumpTime n at hsb
        linarith
      · change T - c.jumpTime (n + 1) < s at hs
        linarith

/-- Start of a finite original holding cell. -/
def originalHoldingStart {k : ℕ} (d : Fin (k + 2) → ℝ) (i : Fin (k + 2)) : ℝ :=
  ∑ j ∈ Finset.Iio i, d j

@[simp] theorem originalHoldingStart_zero {k : ℕ} (d : Fin (k + 2) → ℝ) :
    originalHoldingStart d 0 = 0 := by
  unfold originalHoldingStart
  apply Finset.sum_eq_zero
  intro j hj
  exact (Fin.not_lt_zero j (Finset.mem_Iio.mp hj)).elim

/-- One-step recursion for the start of a holding cell. -/
theorem originalHoldingStart_succ {k : ℕ} (d : Fin (k + 2) → ℝ)
    (j : Fin (k + 1)) :
    originalHoldingStart d j.succ = originalHoldingStart d j.castSucc + d j.castSucc := by
  have hset : Finset.Iio j.succ = insert j.castSucc (Finset.Iio j.castSucc) := by
    ext l
    simp only [Finset.mem_Iio, Finset.mem_insert]
    constructor
    · intro hl
      by_cases h : l = j.castSucc
      · exact Or.inl h
      · apply Or.inr
        apply lt_of_le_of_ne _ h
        change l.1 ≤ j.1
        change l.1 < j.1 + 1 at hl
        omega
    · intro hl
      rcases hl with h | h
      · subst l
        exact Fin.castSucc_lt_succ
      · exact h.trans Fin.castSucc_lt_succ
  unfold originalHoldingStart
  rw [hset, Finset.sum_insert (by simp)]
  ring

/-- The inclusive end of a holding cell is its start plus its duration. -/
theorem sum_Iic_eq_originalHoldingStart_add {k : ℕ} (d : Fin (k + 2) → ℝ)
    (i : Fin (k + 2)) :
    (∑ j ∈ Finset.Iic i, d j) = originalHoldingStart d i + d i := by
  unfold originalHoldingStart
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
  ring

/-- Previous arrival associated with a finite state; the initial state has
previous boundary zero. -/
def originalPreviousArrival {k : ℕ} (g : RateTwoClockSpace) (i : Fin (k + 2)) : ℝ :=
  if i = 0 then 0 else arrivalTime g (i.1 - 1)

/-- The completed-prefix durations have the literal previous-arrival partial
sums, including the unfinished state at the last index. -/
theorem originalHoldingStart_clipped_rateTwoClockPrefix {k : ℕ}
    (T : ℝ) (g : RateTwoClockSpace) (i : Fin (k + 2)) :
    originalHoldingStart (clippedHoldingTimes T (rateTwoClockPrefix k g)) i =
      originalPreviousArrival g i := by
  induction i using Fin.induction with
  | zero => simp [originalPreviousArrival]
  | succ j ih =>
      rw [originalHoldingStart_succ, ih]
      have hd : clippedHoldingTimes T (rateTwoClockPrefix k g) j.castSucc = g j.1 := by
        simp [clippedHoldingTimes, rateTwoClockPrefix]
      rw [hd]
      by_cases hj : j = 0
      · subst j
        simp [originalPreviousArrival]
      · have hjs : j.succ ≠ 0 := Fin.succ_ne_zero j
        simp only [originalPreviousArrival, Fin.castSucc_eq_zero_iff, Fin.val_castSucc,
          hjs, hj, ↓reduceIte, Fin.val_succ]
        have har := arrivalTime_succ g (j.1 - 1)
        have hjpos : 0 < j.1 := by
          exact Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        have hsub : j.1 - 1 + 1 = j.1 := by omega
        rw [hsub] at har
        exact har.symm

/-- The inclusive end of a completed holding cell is its arrival time. -/
theorem sum_Iic_clipped_rateTwoClockPrefix_of_ne_last {k : ℕ}
    (T : ℝ) (g : RateTwoClockSpace) {i : Fin (k + 2)} (hi : i ≠ Fin.last (k + 1)) :
    (∑ j ∈ Finset.Iic i, clippedHoldingTimes T (rateTwoClockPrefix k g) j) =
      arrivalTime g i.1 := by
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
  rw [sum_Iic_eq_originalHoldingStart_add, originalHoldingStart_clipped_rateTwoClockPrefix]
  simp only [clippedHoldingTimes, Fin.snoc_castSucc, rateTwoClockPrefix]
  by_cases hi0 : i = 0
  · subst i
    simp [originalPreviousArrival]
  · simp only [originalPreviousArrival, Fin.castSucc_eq_zero_iff, Fin.val_castSucc,
      hi0, ↓reduceIte]
    have har := arrivalTime_succ g (i.1 - 1)
    have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
    have hsub : i.1 - 1 + 1 = i.1 := by omega
    rw [hsub] at har
    exact har.symm

/-- The inclusive end of the unfinished terminal cell is exactly `T`. -/
theorem sum_Iic_clipped_rateTwoClockPrefix_last {k : ℕ}
    (T : ℝ) (p : ClockPrefix k) :
    (∑ j ∈ Finset.Iic (Fin.last (k + 1)), clippedHoldingTimes T p j) = T := by
  have hset : Finset.Iic (Fin.last (k + 1)) = Finset.univ := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    exact Fin.le_last j
  rw [hset]
  simpa only [Finset.sum_const] using sum_clippedHoldingTimes T p

/-- Value of the literal original path's left limit on one original holding
cell.  At the right endpoint this is the pre-jump value; the last cell is
unfinished at `T`. -/
theorem leftLim_tiledSkeletonState_of_mem_originalHoldingCell {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {k : ℕ} (T : ℝ) (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (hp : rateTwoClockPrefix k g ∈ clockPrefixStraddle T)
    (i : Fin (k + 2)) {u : ℝ}
    (hu : u ∈ Set.Ioc
      (originalHoldingStart (clippedHoldingTimes T (rateTwoClockPrefix k g)) i)
      (∑ j ∈ Finset.Iic i, clippedHoldingTimes T (rateTwoClockPrefix k g) j)) :
    Function.leftLim (subordinatedPath (realizedJumpClock g)
      (tiledSkeletonState U a start C)) u = tiledSkeletonState U a start C i.1 := by
  have hnext : T < arrivalTime g (k + 1) := by
    have h := hp.2.2
    rw [sum_rateTwoClockPrefix] at h
    change T < arrivalTime g k + g (k + 1) at h
    simpa only [arrivalTime_succ] using h
  by_cases hilast : i = Fin.last (k + 1)
  · subst i
    have hstart : originalHoldingStart
        (clippedHoldingTimes T (rateTwoClockPrefix k g)) (Fin.last (k + 1)) =
        arrivalTime g k := by
      rw [originalHoldingStart_clipped_rateTwoClockPrefix]
      simp [originalPreviousArrival]
    rw [hstart, sum_Iic_clipped_rateTwoClockPrefix_last] at hu
    apply leftLim_subordinatedPath_of_mem_cell (realizedJumpClock g) _ (n := k)
    · simpa only [realizedJumpClock_of_good g hg, goodJumpClock_jumpTime] using hu.1
    · have hupper : u ≤ arrivalTime g (k + 1) := hu.2.trans hnext.le
      simpa only [realizedJumpClock_of_good g hg, goodJumpClock_jumpTime] using hupper
  · rw [sum_Iic_clipped_rateTwoClockPrefix_of_ne_last T g hilast] at hu
    by_cases hi0 : i = 0
    · subst i
      rw [originalHoldingStart_zero] at hu
      apply leftLim_subordinatedPath_of_le_first
      simpa only [realizedJumpClock_of_good g hg, goodJumpClock_jumpTime,
        Fin.val_zero] using hu.2
    · have hstart : originalHoldingStart
          (clippedHoldingTimes T (rateTwoClockPrefix k g)) i = arrivalTime g (i.1 - 1) := by
        rw [originalHoldingStart_clipped_rateTwoClockPrefix]
        simp [originalPreviousArrival, hi0]
      rw [hstart] at hu
      have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      have hsub : i.1 - 1 + 1 = i.1 := by omega
      rw [← hsub]
      apply leftLim_subordinatedPath_of_mem_cell (realizedJumpClock g) _ (n := i.1 - 1)
      · have hlow : arrivalTime g (i.1 - 1) < u := hu.1
        have hrw := hsub
        simpa only [realizedJumpClock_of_good g hg, goodJumpClock_jumpTime, hrw] using hlow
      · have hupp : u ≤ arrivalTime g (i.1 - 1 + 1) := by simpa only [hsub] using hu.2
        simpa only [realizedJumpClock_of_good g hg, goodJumpClock_jumpTime] using hupp

/-- Start of a reversed holding interval. -/
def reversedHoldingStart {k : ℕ} (T : ℝ) (p : ClockPrefix k) (i : Fin (k + 2)) : ℝ :=
  originalHoldingStart (clippedHoldingTimes T (reverseClockPrefix T p)) i

/-- The literal original left-limit path sampled at all reversed holding
starts.  This is a finite path vector, not a new whole-path law. -/
noncomputable def qfbOriginalLeftLimitSampledPath {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {k : ℕ} (T : ℝ) (g : RateTwoClockSpace) : Fin (k + 2) → Environment × GridOffset U :=
  fun i => originalLeftLimitReflectedPath (realizedJumpClock g)
    (tiledSkeletonState U a start C) T
    (reversedHoldingStart T (rateTwoClockPrefix k g) i)

/-- On the actual good straddle fibre, every sampled coordinate of the
original left-limit path is exactly the terminal-anchored reversed state
vector. -/
theorem qfbOriginalLeftLimitSampledPath_eq_reverse {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {k : ℕ} (T : ℝ) (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (hp : rateTwoClockPrefix k g ∈ clockPrefixStraddle T) :
    qfbOriginalLeftLimitSampledPath a start C T g =
      (qfbFiniteStatePath U a start C (k + 1)) ∘ Fin.rev := by
  have hdpos : ∀ j, 0 < clippedHoldingTimes T (rateTwoClockPrefix k g) j := by
    intro j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [clippedHoldingTimes, Fin.snoc_last]
      exact sub_pos.mpr hp.2.1
    · simp only [clippedHoldingTimes, Fin.snoc_castSucc]
      exact hp.1 l
  have hdrpos : ∀ j, 0 < clippedHoldingTimes T
      (reverseClockPrefix T (rateTwoClockPrefix k g)) j := by
    intro j
    rw [clippedHoldingTimes_reverse, Function.comp_apply]
    exact hdpos j.rev
  funext i
  have hstart : reversedHoldingStart T (rateTwoClockPrefix k g) i ∈
      Set.Ico (reversedHoldingStart T (rateTwoClockPrefix k g) i)
        (∑ j ∈ Finset.Iic i, clippedHoldingTimes T
          (reverseClockPrefix T (rateTwoClockPrefix k g)) j) := by
    refine ⟨le_rfl, ?_⟩
    rw [sum_Iic_eq_originalHoldingStart_add]
    have h := hdrpos i
    unfold reversedHoldingStart originalHoldingStart
    linarith
  have hmem := (mem_reversedHoldingInterval_iff T
    (reversedHoldingStart T (rateTwoClockPrefix k g) i)
    (rateTwoClockPrefix k g) i).1 hstart
  change Function.leftLim (subordinatedPath (realizedJumpClock g)
    (tiledSkeletonState U a start C))
    (T - reversedHoldingStart T (rateTwoClockPrefix k g) i) =
      tiledSkeletonState U a start C i.rev.1
  exact leftLim_tiledSkeletonState_of_mem_originalHoldingCell a start C T g hg hp i.rev hmem

/-- The good positive-count straddle stratum of the original model. -/
def qfbGoodStraddleStratum (U : Rect) (k : ℕ) (T : ℝ) :
    Set ((Environment × GridOffset U) × QuenchedSpace) :=
  {q | GoodRateTwoGaps q.2.1 ∧ rateTwoClockPrefix k q.2.1 ∈ clockPrefixStraddle T}

/-- Measurability of the good straddle stratum. -/
theorem measurableSet_qfbGoodStraddleStratum (U : Rect) (k : ℕ) (T : ℝ) :
    MeasurableSet (qfbGoodStraddleStratum U k T) := by
  apply MeasurableSet.inter
  · exact measurableSet_goodRateTwoGaps.preimage (measurable_fst.comp measurable_snd)
  · exact (measurableSet_clockPrefixStraddle T).preimage
      ((measurable_rateTwoClockPrefix k).comp (measurable_fst.comp measurable_snd))

/-- The good straddle stratum agrees almost everywhere with the original
positive-count event. -/
theorem ae_qfbGoodStraddleStratum_eq_count (D : StationaryModel) (U : Rect)
    (start : Lattice) (k : ℕ) (T : ℝ) :
    qfbGoodStraddleStratum U k T =ᵐ[tiledAugmentedQuenchedLaw D U start]
      {q | (realizedJumpClock q.2.1).count T = k + 1} := by
  have hgood : ∀ᵐ q ∂tiledAugmentedQuenchedLaw D U start,
      GoodRateTwoGaps q.2.1 :=
    (hasLaw_clock_tiledAugmentedQuenchedLaw D U start k).measurePreserving
      (measurable_fst.comp measurable_snd) |>.quasiMeasurePreserving.ae
        ClockBridge.ae_goodRateTwoGaps
  filter_upwards [hgood, ae_count_straddle_tiledAugmentedQuenchedLaw D U start k T]
    with q hg hq
  apply propext
  change (GoodRateTwoGaps q.2.1 ∧
    rateTwoClockPrefix k q.2.1 ∈ clockPrefixStraddle T ↔
      (realizedJumpClock q.2.1).count T = k + 1)
  have hq' : rateTwoClockPrefix k q.2.1 ∈ clockPrefixStraddle T ↔
      (realizedJumpClock q.2.1).count T = k + 1 := by
    exact Iff.of_eq hq
  simp only [hg, hq', true_and]

/-- The standard finite reversed mark already present in the developed
reversal law. -/
def qfbStandardReversedLabelledMark {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (T : ℝ)
    (z : QuenchedSpace) :
    ClockPrefix k × ((ℕ → Choice) × (Fin (k + 2) → Environment × GridOffset U)) :=
  (reverseClockPrefix T (rateTwoClockPrefix k z.1),
    (qfbReverseChoices (k + 1) z.2,
      (qfbFiniteStatePath U a start z.2 (k + 1)) ∘ Fin.rev))

/-- The same finite mark, but with its state path obtained from the original
left-limit reflected path. -/
noncomputable def qfbOriginalLeftLimitLabelledMark {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (T : ℝ)
    (z : QuenchedSpace) :
    ClockPrefix k × ((ℕ → Choice) × (Fin (k + 2) → Environment × GridOffset U)) :=
  (reverseClockPrefix T (rateTwoClockPrefix k z.1),
    (qfbReverseChoices (k + 1) z.2,
      qfbOriginalLeftLimitSampledPath a start z.2 T z.1))

/-- **Original-law left-limit finite path product.**  The source is the
literal original augmented quenched law on its good straddle stratum.  The
sampled path is the actual `η_(T-s)-` realization. -/
theorem originalReflectedPathLaw_terminal_leftLimit_reverseFiltration
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ) :
    Measure.map (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        qfbOriginalLeftLimitLabelledMark q.1 start k T q.2)
      ((tiledAugmentedQuenchedLaw D U start).restrict (qfbGoodStraddleStratum U k T)) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        (qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k) := by
  have hmarks : (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbOriginalLeftLimitLabelledMark q.1 start k T q.2) =ᵐ[
        (tiledAugmentedQuenchedLaw D U start).restrict (qfbGoodStraddleStratum U k T)]
      (fun q => qfbStandardReversedLabelledMark q.1 start k T q.2) := by
    filter_upwards [ae_restrict_mem (measurableSet_qfbGoodStraddleStratum U k T)] with q hq
    unfold qfbOriginalLeftLimitLabelledMark qfbStandardReversedLabelledMark
    rw [qfbOriginalLeftLimitSampledPath_eq_reverse q.1 start q.2.2 T q.2.1 hq.1 hq.2]
  calc
    _ = Measure.map (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        qfbStandardReversedLabelledMark q.1 start k T q.2)
        ((tiledAugmentedQuenchedLaw D U start).restrict (qfbGoodStraddleStratum U k T)) :=
      Measure.map_congr hmarks
    _ = Measure.map (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        qfbStandardReversedLabelledMark q.1 start k T q.2)
        ((tiledAugmentedQuenchedLaw D U start).restrict
          {q | (realizedJumpClock q.2.1).count T = k + 1}) := by
      rw [Measure.restrict_congr_set (ae_qfbGoodStraddleStratum_eq_count D U start k T)]
    _ = _ := map_reverseClockPrefix_reverseOriginalChoices_tiledAugmentedQuenchedLaw
      D U start k T

/-- The original vector of all interior pre-jump left limits, indexed by
its reversed holding interval. -/
noncomputable def qfbOriginalInteriorLeftLimitVector {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {k : ℕ} (g : RateTwoClockSpace) : Fin (k + 1) → Environment × GridOffset U :=
  fun i => Function.leftLim (subordinatedPath (realizedJumpClock g)
    (tiledSkeletonState U a start C)) ((realizedJumpClock g).jumpTime (k - i.1))

/-- Every original interior left limit is the successor coordinate of the
terminal-anchored reversed finite path. -/
theorem qfbOriginalInteriorLeftLimitVector_eq_reverse_succ {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {k : ℕ} (g : RateTwoClockSpace) :
    qfbOriginalInteriorLeftLimitVector a start C g =
      fun i => (qfbFiniteStatePath U a start C (k + 1)) i.succ.rev := by
  funext i
  unfold qfbOriginalInteriorLeftLimitVector qfbFiniteStatePath
  rw [Fin.rev_succ, Fin.val_castSucc, Fin.val_rev]
  have hindex : k + 1 - (i.1 + 1) = k - i.1 := by omega
  rw [hindex]
  exact leftLim_subordinatedPath_arrival (realizedJumpClock g) _ (k - i.1)

/-- The zero coordinate of the sampled original left-limit path is the
literal original terminal state. -/
theorem qfbOriginalLeftLimitSampledPath_zero {U : Rect}
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {k : ℕ} (T : ℝ) (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (hp : rateTwoClockPrefix k g ∈ clockPrefixStraddle T) :
    originalLeftLimitReflectedPath (realizedJumpClock g)
      (tiledSkeletonState U a start C) T 0 = tiledSkeletonState U a start C (k + 1) := by
  have h := congrFun (qfbOriginalLeftLimitSampledPath_eq_reverse a start C T g hg hp) 0
  simpa only [qfbOriginalLeftLimitSampledPath, reversedHoldingStart,
    originalHoldingStart_zero, Function.comp_apply, Fin.rev_zero,
    qfbFiniteStatePath, Fin.val_last] using h

/-- Natural finite filtration of the terminal-anchored reversed state path.
At stage `i`, precisely the coordinates `j ≤ i` are visible. -/
def qfbReversedFinitePathFiltration (U : Rect) (k : ℕ) :
    @Filtration (Fin (k + 2) → Environment × GridOffset U) (Fin (k + 2)) _
      (inferInstance : MeasurableSpace (Fin (k + 2) → Environment × GridOffset U)) :=
  Filtration.piLE

/-- Coordinate adaptation for the natural reversed finite path filtration. -/
theorem measurable_qfbReversedFinitePath_coordinate (U : Rect) {k : ℕ}
    {i j : Fin (k + 2)} (hji : j ≤ i) :
    Measurable[qfbReversedFinitePathFiltration U k i]
      (fun Z : Fin (k + 2) → Environment × GridOffset U => Z j) := by
  rw [qfbReversedFinitePathFiltration, Filtration.piLE_eq_comap_frestrictLe]
  have hm : Measurable (fun h : (l : ↥(Finset.Iic i)) → Environment × GridOffset U =>
      h ⟨j, by simpa using hji⟩) := measurable_pi_apply _
  exact hm.comp (Measurable.of_comap_le le_rfl)

/-- The original terminal state is visible at reversed time zero. -/
theorem measurable_qfbReversedFinitePath_terminal (U : Rect) (k : ℕ) :
    Measurable[qfbReversedFinitePathFiltration U k 0]
      (fun Z : Fin (k + 2) → Environment × GridOffset U => Z 0) :=
  measurable_qfbReversedFinitePath_coordinate U le_rfl

/-- The original left limit after reversed interval `i` is visible at its
reversed jump stage `i.succ`. -/
theorem measurable_qfbReversedFinitePath_interiorLeftLimit (U : Rect) {k : ℕ}
    (i : Fin (k + 1)) :
    Measurable[qfbReversedFinitePathFiltration U k i.succ]
      (fun Z : Fin (k + 2) → Environment × GridOffset U => Z i.succ) :=
  measurable_qfbReversedFinitePath_coordinate U le_rfl

/-- Earlier original left limits remain visible at every later reversed
jump stage. -/
theorem measurable_qfbReversedFinitePath_interiorLeftLimit_mono (U : Rect) {k : ℕ}
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    Measurable[qfbReversedFinitePathFiltration U k j.succ]
      (fun Z : Fin (k + 2) → Environment × GridOffset U => Z i.succ) :=
  measurable_qfbReversedFinitePath_coordinate U (Fin.succ_le_succ_iff.mpr hij)

end
end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
