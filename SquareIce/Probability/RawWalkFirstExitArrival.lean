import SquareIce.Probability.RawWalkFirstExit

/-!
# The raw first spatial exit at its canonical clock arrival

On a good canonical clock, arrival `n` advances the actual continuous path to
skeleton index `n + 1`.  A finite raw first exit at a positive radius therefore
has a unique predecessor arrival index.  At that arrival the actual path has
reached the original threshold but lies in the ball enlarged by one, while all
strictly earlier arrivals remain in the original ball.

The second theorem characterizes the same index by the realized-count exit
events at the arrival times.  The `Real.toNNReal` coercion is explicit.  These
are pathwise arrival-event identities on `GoodRateTwoGaps`; they do not construct
a stopping time for the corrected natural filtration, prove almost-sure finite
hitting, or supply a Brownian escape estimate.
-/

open Function MeasureTheory Set
open scoped NNReal

namespace SquareIce.FullPlaneWalk

open InfiniteVolume

noncomputable section

private lemma rawFirstExit_ne_zero_of_pos_aux
    {a : ℝ} (ha : 0 < a) {start : Lattice} {C : ℕ → Choice} {k : ℕ}
    (hk : rawFirstExit a start C = (k : WithTop ℕ)) : k ≠ 0 := by
  intro hk0
  subst k
  have hout := ((rawFirstExit_eq_coe_iff a start C 0).1 hk).1
  have hzero : ‖SquareIce.euclideanEmbed (displacement start C 0)‖ = 0 := by
    simp [displacement_zero, SquareIce.euclideanEmbed_zero]
  rw [hzero] at hout
  linarith

/-- The realized count at canonical arrival `n` is exactly `n + 1`.  The
nonnegative time coercion is justified by strict positivity of every gap. -/
private lemma realizedCount_toNNReal_arrival_aux
    (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g) (n : ℕ) :
    ClockBridge.realizedCount g (Real.toNNReal (arrivalTime g n)) = n + 1 := by
  have ht : 0 ≤ arrivalTime g n := by
    exact Finset.sum_nonneg fun i _ => (hg.positive i).le
  rw [ContinuousNaturalFiltration.realizedCount_eq_of_good g hg,
    ClockBridge.canonical_count_eq_goodJumpClock_count g hg]
  change (goodJumpClock g hg).count
    ((Real.toNNReal (arrivalTime g n) : ℝ≥0) : ℝ) = n + 1
  rw [Real.coe_toNNReal _ ht]
  exact JumpClock.count_jumpTime (goodJumpClock g hg) n

/-- A finite positive-radius raw first exit occurs at a genuine canonical
arrival.  If its skeleton index is `k`, the unique arrival index `n` satisfies
`k = n + 1`.  At that arrival the actual continuous path has reached radius
`a` and lies strictly inside radius `a + 1`; every strictly earlier arrival is
strictly inside radius `a`.  No almost-sure existence of such a `k` is assumed. -/
theorem quenchedContinuousPath_firstExit_arrival
    {a : ℝ} (ha : 0 < a) {start : Lattice} {g : RateTwoClockSpace}
    (hg : GoodRateTwoGaps g) {C : ℕ → Choice} {k : ℕ}
    (hk : rawFirstExit a start C = (k : WithTop ℕ)) :
    ∃ n : ℕ, k = n + 1 ∧
      a ≤ dist (SquareIce.euclideanEmbed
          (quenchedContinuousPath start (g, C) (arrivalTime g n)))
        (SquareIce.euclideanEmbed start) ∧
      SquareIce.euclideanEmbed
          (quenchedContinuousPath start (g, C) (arrivalTime g n)) ∈
        Metric.ball (SquareIce.euclideanEmbed start) (a + 1) ∧
      ∀ j < n, dist (SquareIce.euclideanEmbed
          (quenchedContinuousPath start (g, C) (arrivalTime g j)))
        (SquareIce.euclideanEmbed start) < a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (rawFirstExit_ne_zero_of_pos_aux ha hk)
  refine ⟨n, rfl, ?_, ?_, ?_⟩
  · rw [quenchedContinuousPath_at_arrival start g hg C n]
    exact le_dist_walkState_start_rawFirstExit hk
  · rw [quenchedContinuousPath_at_arrival start g hg C n]
    exact rawFirstExit_walkState_mem_enlargedBall ha hk
  · intro j hj
    rw [quenchedContinuousPath_at_arrival start g hg C j]
    exact dist_walkState_start_lt_of_lt_rawFirstExit hk (Nat.succ_lt_succ hj)

/-- On a good canonical clock, the realized raw-exit event occurs for the first
time along the arrival sequence at arrival `n` exactly when the raw first-exit
index is `n + 1`.  The left side contains both the event at arrival `n` and
non-occurrence at every strictly earlier arrival.  This is an exact
arrival-index event identity, not a real-time optional-stopping assertion. -/
theorem realizedRawExitEvent_arrival_iff_rawFirstExit
    {a : ℝ} (ha : 0 < a) {start : Lattice} {g : RateTwoClockSpace}
    (hg : GoodRateTwoGaps g) (C : ℕ → Choice) (n : ℕ) :
    ((g, C) ∈ realizedRawExitEvent a start (Real.toNNReal (arrivalTime g n)) ∧
      ∀ j < n, (g, C) ∉ realizedRawExitEvent a start
        (Real.toNNReal (arrivalTime g j))) ↔
      rawFirstExit a start C = ((n + 1 : ℕ) : WithTop ℕ) := by
  constructor
  · rintro ⟨hnow, hprior⟩
    obtain ⟨k, hk, hkn⟩ := hnow
    rw [realizedCount_toNNReal_arrival_aux g hg n] at hkn
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (rawFirstExit_ne_zero_of_pos_aux ha hk)
    by_cases hln : l < n
    · exfalso
      apply hprior l hln
      refine ⟨l + 1, hk, ?_⟩
      rw [realizedCount_toNNReal_arrival_aux g hg l]
    · have hln' : l = n := by omega
      subst l
      simpa [Nat.succ_eq_add_one] using hk
  · intro hk
    constructor
    · refine ⟨n + 1, hk, ?_⟩
      rw [realizedCount_toNNReal_arrival_aux g hg n]
    · intro j hj hevent
      rw [mem_realizedRawExitEvent_iff] at hevent
      obtain ⟨m, hm, hout⟩ := hevent
      rw [realizedCount_toNNReal_arrival_aux g hg j] at hm
      have hmn : m < n + 1 := by omega
      have hin := ((rawFirstExit_eq_coe_iff a start C (n + 1)).1 hk).2 m hmn
      exact (not_lt_of_ge hout) hin

end
end SquareIce.FullPlaneWalk
