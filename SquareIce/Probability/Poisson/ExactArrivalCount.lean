import Mathlib.Order.Interval.Set.Nat
import SquareIce.Probability.Trajectories.CadlagClock

/-!
# Exact dictionary between exponential arrivals and `JumpClock`

This file is pathwise.  Given a strictly positive and nonexploding realisation
of interarrival times, it identifies the explicit arrival-cardinality count
with the `Nat.find` count of the associated `JumpClock`.  The key step is an
equality of sets with a finite initial segment; no use is made of `Set.ncard`'s
value on an infinite set.

The convention is the one used for an exponential counting process: the first
arrival time is `T 0`, while `arrivalTime T 0 = 0`.  Thus `jumpTime n` is
`arrivalTime T (n + 1)`.  Arrivals at time `t` are included, and the formulas
below hold for every real `t`, including negative times and arrival endpoints.
No probability law or independent-increment assertion is made here.
-/

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.ArrivalCount

universe u

variable {Ω : Type u}

/-- The `n`-th arrival with the initial time `S 0 = 0` included. -/
noncomputable def arrivalTime (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, T i ω

/-- The explicit number of arrivals no later than real time `t`. -/
noncomputable def arrivalNCard (T : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  {n : ℕ | arrivalTime T (n + 1) ω ≤ t}.ncard

/-- The same explicit expression with a nonnegative time coordinate. -/
noncomputable def arrivalNCardNN (T : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℕ :=
  {n : ℕ | arrivalTime T (n + 1) ω ≤ (t : ℝ)}.ncard

/-- The pathwise properties needed for an ordinary nonexploding jump clock. -/
structure GoodPath (T : ℕ → Ω → ℝ) (ω : Ω) : Prop where
  interarrival_pos : ∀ i, 0 < T i ω
  unbounded : ∀ t : ℝ, ∃ n : ℕ, t < arrivalTime T (n + 1) ω

lemma arrivalTime_zero (T : ℕ → Ω → ℝ) (ω : Ω) : arrivalTime T 0 ω = 0 := by
  simp [arrivalTime]

lemma arrivalTime_one (T : ℕ → Ω → ℝ) (ω : Ω) : arrivalTime T 1 ω = T 0 ω := by
  simp [arrivalTime]

lemma arrivalTime_succ (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arrivalTime T (n + 1) ω = arrivalTime T n ω + T n ω := by
  simp [arrivalTime, Finset.sum_range_succ]

lemma arrivalTime_mono (T : ℕ → Ω → ℝ) {ω : Ω}
    (hT : ∀ i, 0 ≤ T i ω) : Monotone (fun n => arrivalTime T n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [arrivalTime_succ]
  exact le_add_of_nonneg_right (hT n)

lemma arrivalTime_strictMono (T : ℕ → Ω → ℝ) {ω : Ω}
    (hT : ∀ i, 0 < T i ω) : StrictMono (fun n => arrivalTime T n ω) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [arrivalTime_succ]
  exact lt_add_of_pos_right _ (hT n)

/-- Positivity and the usual almost-sure divergence theorem imply `GoodPath`. -/
lemma goodPath_of_pos_tendsto {T : ℕ → Ω → ℝ} {ω : Ω}
    (hpos : ∀ i, 0 < T i ω)
    (hlim : Tendsto (fun n => arrivalTime T n ω) atTop atTop) : GoodPath T ω where
  interarrival_pos := hpos
  unbounded t := by
    obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop t).exists
    exact ⟨n, hn.trans_le ((arrivalTime_mono T (fun i => (hpos i).le))
      (Nat.le_succ n))⟩

/-- Realise the shifted arrival sequence as the root's `JumpClock`. -/
noncomputable def jumpClock (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) :
    JumpClock where
  jumpTime n := arrivalTime T (n + 1) ω
  first_pos := by
    rw [arrivalTime_one]
    exact h.interarrival_pos 0
  strictMono := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact arrivalTime_strictMono T h.interarrival_pos (Nat.lt_succ_self (n + 1))
  unbounded := h.unbounded

@[simp] lemma jumpClock_jumpTime (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω)
    (n : ℕ) : (jumpClock T ω h).jumpTime n = arrivalTime T (n + 1) ω := rfl

/-- On the good fibre the set being counted is a finite initial segment. -/
lemma arrival_set_eq_Iio (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) (t : ℝ) :
    {n : ℕ | arrivalTime T (n + 1) ω ≤ t} = Set.Iio ((jumpClock T ω h).count t) := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  constructor
  · intro hn
    exact (jumpClock T ω h).lt_count_of_jumpTime_le hn
  · intro hn
    exact (jumpClock T ω h).jumpTime_le_of_lt_count hn

lemma finite_arrival_set (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) (t : ℝ) :
    {n : ℕ | arrivalTime T (n + 1) ω ≤ t}.Finite := by
  rw [arrival_set_eq_Iio T ω h t]
  exact Set.finite_Iio _

/-- The exact pointwise dictionary, with no almost-everywhere qualifier. -/
@[simp] theorem arrivalNCard_eq_jumpClock_count (T : ℕ → Ω → ℝ) (ω : Ω)
    (h : GoodPath T ω) (t : ℝ) :
    arrivalNCard T t ω = (jumpClock T ω h).count t := by
  unfold arrivalNCard
  rw [arrival_set_eq_Iio T ω h t, Set.ncard_Iio_nat]

/-- The nonnegative-time expression denotes the same natural number. -/
@[simp] theorem arrivalNCardNN_eq_arrivalNCard (T : ℕ → Ω → ℝ) (ω : Ω)
    (t : ℝ≥0) : arrivalNCardNN T t ω = arrivalNCard T (t : ℝ) ω := rfl

@[simp] theorem arrivalNCardNN_eq_jumpClock_count (T : ℕ → Ω → ℝ) (ω : Ω)
    (h : GoodPath T ω) (t : ℝ≥0) :
    arrivalNCardNN T t ω = (jumpClock T ω h).count (t : ℝ) := by
  rw [arrivalNCardNN_eq_arrivalNCard, arrivalNCard_eq_jumpClock_count]

/-- Unfolding the root count recovers its defining `Nat.find`. -/
theorem arrivalNCard_eq_natFind (T : ℕ → Ω → ℝ) (ω : Ω)
    (h : GoodPath T ω) (t : ℝ) :
    arrivalNCard T t ω = Nat.find ((jumpClock T ω h).unbounded t) := by
  exact arrivalNCard_eq_jumpClock_count T ω h t

/-- Before the first arrival, including at every negative real time, the count
is zero. -/
theorem arrivalNCard_eq_zero_iff (T : ℕ → Ω → ℝ) (ω : Ω)
    (h : GoodPath T ω) (t : ℝ) :
    arrivalNCard T t ω = 0 ↔ t < arrivalTime T 1 ω := by
  rw [arrivalNCard_eq_jumpClock_count T ω h t, (jumpClock T ω h).count_eq_zero_iff]
  rfl

/-- The on-gap formula includes the left arrival endpoint and excludes the
right one. -/
theorem arrivalNCard_eq_succ_iff (T : ℕ → Ω → ℝ) (ω : Ω)
    (h : GoodPath T ω) (t : ℝ) (n : ℕ) :
    arrivalNCard T t ω = n + 1 ↔
      arrivalTime T (n + 1) ω ≤ t ∧ t < arrivalTime T (n + 2) ω := by
  rw [arrivalNCard_eq_jumpClock_count T ω h t,
    (jumpClock T ω h).count_eq_succ_iff]
  rfl

/-- In particular a jump is already counted at its own endpoint. -/
@[simp] theorem arrivalNCard_arrivalTime (T : ℕ → Ω → ℝ) (ω : Ω)
    (h : GoodPath T ω) (n : ℕ) :
    arrivalNCard T (arrivalTime T (n + 1) ω) ω = n + 1 := by
  rw [arrivalNCard_eq_succ_iff T ω h]
  exact ⟨le_rfl, arrivalTime_strictMono T h.interarrival_pos (Nat.lt_succ_self (n + 1))⟩

@[simp] theorem jumpClock_count_jumpTime (T : ℕ → Ω → ℝ) (ω : Ω)
    (h : GoodPath T ω) (n : ℕ) :
    (jumpClock T ω h).count ((jumpClock T ω h).jumpTime n) = n + 1 :=
  (jumpClock T ω h).count_jumpTime n

theorem arrivalNCard_eq_zero_of_neg (T : ℕ → Ω → ℝ) (ω : Ω)
    (h : GoodPath T ω) {t : ℝ} (ht : t < 0) : arrivalNCard T t ω = 0 := by
  rw [arrivalNCard_eq_zero_iff T ω h]
  exact ht.trans ((jumpClock T ω h).first_pos)

lemma monotone_arrivalNCard (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) :
    Monotone (fun t => arrivalNCard T t ω) := by
  have hcount : (fun t => arrivalNCard T t ω) = (jumpClock T ω h).count :=
    funext (arrivalNCard_eq_jumpClock_count T ω h)
  rw [hcount]
  exact (jumpClock T ω h).monotone_count

lemma measurable_arrivalNCard (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) :
    Measurable (fun t => arrivalNCard T t ω) := by
  have hcount : (fun t => arrivalNCard T t ω) = (jumpClock T ω h).count :=
    funext (arrivalNCard_eq_jumpClock_count T ω h)
  rw [hcount]
  exact (jumpClock T ω h).measurable_count

/-- The explicit count therefore gives exactly the root's cadlag subordinated
path. -/
theorem isCadlagPath_arrivalNCard_subordinate {E : Type*} [TopologicalSpace E]
    (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) (A : ℕ → E) :
    JumpClock.IsCadlagPath (fun t => A (arrivalNCard T t ω)) := by
  have hpath : (fun t => A (arrivalNCard T t ω)) =
      (fun t => A ((jumpClock T ω h).count t)) := by
    funext t
    rw [arrivalNCard_eq_jumpClock_count T ω h]
  rw [hpath]
  exact (jumpClock T ω h).isCadlagPath_subordinate A

/-- At time zero there are no arrivals: the first interarrival is strictly
positive, rather than merely nonnegative. -/
@[simp] theorem arrivalNCard_zero (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) :
    arrivalNCard T 0 ω = 0 := by
  rw [arrivalNCard_eq_zero_iff T ω h]
  exact (jumpClock T ω h).first_pos

@[simp] theorem arrivalNCardNN_zero (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) :
    arrivalNCardNN T 0 ω = 0 := by
  rw [arrivalNCardNN_eq_arrivalNCard]
  exact arrivalNCard_zero T ω h

/-- The atlas gap characterization for every natural count `k`.  Unlike the
real-time formula, the nonnegative time coordinate supplies the lower endpoint
`0 ≤ t` automatically when `k = 0`. -/
theorem arrivalNCardNN_of_gap (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω)
    (t : ℝ≥0) (k : ℕ)
    (hk : arrivalTime T k ω ≤ (t : ℝ) ∧ (t : ℝ) < arrivalTime T (k + 1) ω) :
    arrivalNCardNN T t ω = k := by
  cases k with
  | zero =>
      rw [arrivalNCardNN_eq_arrivalNCard, arrivalNCard_eq_zero_iff T ω h]
      exact hk.2
  | succ n =>
      rw [arrivalNCardNN_eq_arrivalNCard, arrivalNCard_eq_succ_iff T ω h]
      exact hk

/-- The occupation formula can also be written directly using the explicit
arrival count. -/
theorem integral_arrivalNCard_subordinate {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℕ → Ω → ℝ) (ω : Ω) (h : GoodPath T ω) (A : ℕ → E) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, A (arrivalNCard T s ω)) =
      (∑ k ∈ Finset.range (arrivalNCard T t ω),
        (jumpClock T ω h).holdingTime k • A k) +
        (t - (jumpClock T ω h).holdingStart (arrivalNCard T t ω)) •
          A (arrivalNCard T t ω) := by
  simp_rw [arrivalNCard_eq_jumpClock_count T ω h]
  exact (jumpClock T ω h).integral_subordinate A t

end SquareIce.FullPlaneWalk.ArrivalCount
