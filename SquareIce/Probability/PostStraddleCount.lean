import SquareIce.Probability.ClockBridge
import SquareIce.Probability.ExponentialRestart

/-!
# Exact post-straddle restart counts

This is a pathwise index calculation.  If `S k ≤ s < S (k+1)`, the residual
clock has first gap `S (k+1) - s` and subsequent gaps `T (k+i+1)`.  Its count
exactly records the arrivals after `s`; no memorylessness or independence is
assumed or proved here.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace SquareIce.FullPlaneWalk.PostStraddleCount

open SquareIce.FullPlaneWalk.ArrivalCount

/-- The residual gaps after a fixed straddling index.  The first gap is the
overshoot, not the original interarrival time `T k`. -/
noncomputable def postStraddleGap {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ)
    (k i : ℕ) (ω : Ω) : ℝ :=
  match i with
  | 0 => ArrivalCount.arrivalTime T (k + 1) ω - s
  | i + 1 => T (k + i + 1) ω

@[simp] theorem postStraddleGap_zero {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ)
    (k : ℕ) (ω : Ω) :
    postStraddleGap T s k 0 ω = ArrivalCount.arrivalTime T (k + 1) ω - s := rfl

@[simp] theorem postStraddleGap_succ {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ)
    (k i : ℕ) (ω : Ω) :
    postStraddleGap T s k (i + 1) ω = T (k + i + 1) ω := rfl

/-- The first residual gap is exactly the existing restart overshoot. -/
@[simp] theorem postStraddleGap_zero_eq_overshoot {Ω : Type*} (T : ℕ → Ω → ℝ)
    (s : ℝ) (k : ℕ) (ω : Ω) :
    postStraddleGap T s k 0 ω = SquareIce.PoissonRestart.overshoot T s k ω := rfl

/-- Every positive residual arrival is the corresponding original arrival
with the deterministic time origin subtracted. -/
theorem arrivalTime_postStraddleGap_succ {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ)
    (k n : ℕ) (ω : Ω) :
    ArrivalCount.arrivalTime (postStraddleGap T s k) (n + 1) ω =
      ArrivalCount.arrivalTime T (k + n + 1) ω - s := by
  induction n with
  | zero => simp only [Nat.zero_add, ArrivalCount.arrivalTime_one, postStraddleGap_zero, Nat.add_zero]
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega,
        ArrivalCount.arrivalTime_succ (postStraddleGap T s k) (n + 1) ω, ih,
        show k + (n + 1) + 1 = (k + n + 1) + 1 by omega,
        ArrivalCount.arrivalTime_succ T (k + n + 1) ω]
      simp only [postStraddleGap_succ]
      ring

/-- A good original path and the strict upper straddle inequality make the
whole residual path good.  In particular it is nonexploding. -/
theorem goodPath_postStraddleGap {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ)
    (ω : Ω) (hT : GoodPath T ω)
    (hs : s < ArrivalCount.arrivalTime T (k + 1) ω) : GoodPath (postStraddleGap T s k) ω where
  interarrival_pos i := by
    cases i with
    | zero => exact sub_pos.mpr hs
    | succ i => exact hT.interarrival_pos (k + i + 1)
  unbounded t := by
    obtain ⟨n, hn⟩ := hT.unbounded (t + s)
    refine ⟨n + 1, ?_⟩
    rw [arrivalTime_postStraddleGap_succ]
    have hmono := ArrivalCount.arrivalTime_mono T (fun i ↦ (hT.interarrival_pos i).le)
      (show n + 1 ≤ k + (n + 1) + 1 by omega)
    linarith

/-- On the `k`-th straddling event, the original count at `t` is the `k`
arrivals through `s` plus the residual count over `t-s`. -/
theorem arrivalNCardNN_add_postStraddleGap {Ω : Type*} (T : ℕ → Ω → ℝ)
    (ω : Ω) (hT : GoodPath T ω) (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ)
    (hstr : ω ∈ SquareIce.PoissonRestart.straddleEvent T (s : ℝ) k) :
    arrivalNCardNN T t ω =
      k + arrivalNCardNN (postStraddleGap T (s : ℝ) k) (t - s) ω := by
  have hstr' : ArrivalCount.arrivalTime T k ω ≤ (s : ℝ) ∧
      (s : ℝ) < ArrivalCount.arrivalTime T (k + 1) ω := hstr
  have hU := goodPath_postStraddleGap T (s : ℝ) k ω hT hstr'.2
  have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hlower : ArrivalCount.arrivalTime T k ω ≤ (t : ℝ) := hstr'.1.trans hst'
  have hcoe : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := by
    rw [NNReal.coe_sub hst]
  generalize hm : arrivalNCardNN (postStraddleGap T (s : ℝ) k) (t - s) ω = m
  cases m with
  | zero =>
      have hz : arrivalNCard (postStraddleGap T (s : ℝ) k)
          (((t - s : ℝ≥0) : ℝ)) ω = 0 := by
        rw [← ArrivalCount.arrivalNCardNN_eq_arrivalNCard]
        exact hm
      have ht : ((t - s : ℝ≥0) : ℝ) <
          ArrivalCount.arrivalTime (postStraddleGap T (s : ℝ) k) 1 ω :=
        (ArrivalCount.arrivalNCard_eq_zero_iff _ _ hU _).mp hz
      rw [ArrivalCount.arrivalTime_one, postStraddleGap_zero, hcoe] at ht
      have ht' : (t : ℝ) < ArrivalCount.arrivalTime T (k + 1) ω := by linarith
      rw [ArrivalCount.arrivalNCardNN_of_gap T ω hT t k ⟨hlower, ht'⟩]
      simp
  | succ m =>
      have hsucc : arrivalNCard (postStraddleGap T (s : ℝ) k)
          (((t - s : ℝ≥0) : ℝ)) ω = m + 1 := by
        rw [← ArrivalCount.arrivalNCardNN_eq_arrivalNCard]
        exact hm
      have hgap := (ArrivalCount.arrivalNCard_eq_succ_iff _ _ hU _ m).mp hsucc
      rw [arrivalTime_postStraddleGap_succ, hcoe,
        show m + 1 + 1 = (m + 1) + 1 by omega,
        arrivalTime_postStraddleGap_succ] at hgap
      change ArrivalCount.arrivalTime T (k + (m + 1)) ω - (s : ℝ) ≤
          (t : ℝ) - (s : ℝ) ∧
        (t : ℝ) - (s : ℝ) < ArrivalCount.arrivalTime T (k + (m + 1) + 1) ω - (s : ℝ) at hgap
      have hgap' : ArrivalCount.arrivalTime T (k + (m + 1)) ω ≤ (t : ℝ) ∧
          (t : ℝ) < ArrivalCount.arrivalTime T (k + (m + 1) + 1) ω := by
        constructor <;> linarith [hgap.1, hgap.2]
      exact ArrivalCount.arrivalNCardNN_of_gap T ω hT t (k + (m + 1)) hgap'

/-- Nat subtraction of the two original counts is exactly the residual
count, with no truncated or approximate increment. -/
theorem arrivalNCardNN_sub_eq_postStraddleGap {Ω : Type*} (T : ℕ → Ω → ℝ)
    (ω : Ω) (hT : GoodPath T ω) (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ)
    (hstr : ω ∈ SquareIce.PoissonRestart.straddleEvent T (s : ℝ) k) :
    arrivalNCardNN T t ω - arrivalNCardNN T s ω =
      arrivalNCardNN (postStraddleGap T (s : ℝ) k) (t - s) ω := by
  have hs : arrivalNCardNN T s ω = k := ArrivalCount.arrivalNCardNN_of_gap T ω hT s k hstr
  rw [arrivalNCardNN_add_postStraddleGap T ω hT s t hst k hstr, hs,
    Nat.add_sub_cancel_left]

/-- On a good fibre the actual count at `s` is the unique straddling index.
This includes `s = 0`, where the selected index is zero. -/
theorem straddleEvent_arrivalNCardNN {Ω : Type*} (T : ℕ → Ω → ℝ)
    (ω : Ω) (hT : GoodPath T ω) (s : ℝ≥0) :
    ω ∈ SquareIce.PoissonRestart.straddleEvent T (s : ℝ)
      (arrivalNCardNN T s ω) := by
  change ArrivalCount.arrivalTime T (arrivalNCardNN T s ω) ω ≤ (s : ℝ) ∧
    (s : ℝ) < ArrivalCount.arrivalTime T (arrivalNCardNN T s ω + 1) ω
  generalize hm : arrivalNCardNN T s ω = k
  cases k with
  | zero =>
      have hz : arrivalNCard T (s : ℝ) ω = 0 := by
        rw [← ArrivalCount.arrivalNCardNN_eq_arrivalNCard]
        exact hm
      constructor
      · simp [ArrivalCount.arrivalTime_zero, s.coe_nonneg]
      · simpa only [Nat.zero_add] using
          (ArrivalCount.arrivalNCard_eq_zero_iff T ω hT (s : ℝ)).mp hz
  | succ k =>
      have hsucc : arrivalNCard T (s : ℝ) ω = k + 1 := by
        rw [← ArrivalCount.arrivalNCardNN_eq_arrivalNCard]
        exact hm
      exact ArrivalCount.arrivalNCard_eq_succ_iff T ω hT (s : ℝ) k |>.mp hsucc

/-- The residual dictionary at the canonical, realization-dependent straddle
index.  No separate selection hypothesis is needed. -/
theorem arrivalNCardNN_sub_eq_postStraddleGap_at_count {Ω : Type*}
    (T : ℕ → Ω → ℝ) (ω : Ω) (hT : GoodPath T ω) (s t : ℝ≥0) (hst : s ≤ t) :
    arrivalNCardNN T t ω - arrivalNCardNN T s ω =
      arrivalNCardNN (postStraddleGap T (s : ℝ) (arrivalNCardNN T s ω)) (t - s) ω := by
  exact arrivalNCardNN_sub_eq_postStraddleGap T ω hT s t hst _ 
    (straddleEvent_arrivalNCardNN T ω hT s)

/-- Restarting at time zero and index zero returns the original gaps exactly. -/
theorem postStraddleGap_zero_time {Ω : Type*} (T : ℕ → Ω → ℝ) :
    postStraddleGap T 0 0 = T := by
  funext i ω
  cases i with
  | zero => simp [ArrivalCount.arrivalTime_one]
  | succ i => simp

open SquareIce.FixedTimePoisson

/-- The canonical residual dictionary with `k = N(s)` chosen internally. -/
theorem count_sub_eq_postStraddleGap_at_count {Ω : Type*} (T : ℕ → Ω → ℝ)
    (ω : Ω) (hT : GoodPath T ω) (s t : ℝ≥0) (hst : s ≤ t) :
    count T t ω - count T s ω =
      count (postStraddleGap T (s : ℝ) (count T s ω)) (t - s) ω := by
  exact arrivalNCardNN_sub_eq_postStraddleGap_at_count T ω hT s t hst

/-- At `s = 0` the residual dictionary reduces to the original count. -/
@[simp] theorem count_sub_zero_eq_postStraddleGap_at_count {Ω : Type*}
    (T : ℕ → Ω → ℝ) (ω : Ω) (hT : GoodPath T ω) (t : ℝ≥0) :
    count T t ω - count T 0 ω =
      count (postStraddleGap T 0 (count T 0 ω)) t ω := by
  have hzero : count T 0 ω = 0 := ArrivalCount.arrivalNCardNN_zero T ω hT
  rw [hzero, postStraddleGap_zero_time, Nat.sub_zero]

/-- The same identity for the central `Set.ncard` count. -/
theorem count_sub_eq_postStraddleGap {Ω : Type*} (T : ℕ → Ω → ℝ)
    (ω : Ω) (hT : GoodPath T ω) (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ)
    (hstr : ω ∈ SquareIce.PoissonRestart.straddleEvent T (s : ℝ) k) :
    count T t ω - count T s ω = count (postStraddleGap T (s : ℝ) k) (t - s) ω :=
  arrivalNCardNN_sub_eq_postStraddleGap T ω hT s t hst k hstr

/-- Canonical rate-two specialization on the existing good fibre. -/
theorem canonical_count_sub_eq_postStraddleGap
    (g : SquareIce.FullPlaneWalk.RateTwoClockSpace)
    (hg : SquareIce.FullPlaneWalk.GoodRateTwoGaps g) (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (hstr : g ∈ SquareIce.PoissonRestart.straddleEvent canonicalGap (s : ℝ) k) :
    count canonicalGap t g - count canonicalGap s g =
      count (postStraddleGap canonicalGap (s : ℝ) k) (t - s) g := by
  exact count_sub_eq_postStraddleGap canonicalGap g
    (SquareIce.FullPlaneWalk.ClockBridge.goodPathOfGoodRateTwoGaps g hg) s t hst k hstr

/-- Canonical rate-two residual dictionary at the internally selected index. -/
theorem canonical_count_sub_eq_postStraddleGap_at_count
    (g : SquareIce.FullPlaneWalk.RateTwoClockSpace)
    (hg : SquareIce.FullPlaneWalk.GoodRateTwoGaps g) (s t : ℝ≥0) (hst : s ≤ t) :
    count canonicalGap t g - count canonicalGap s g =
      count (postStraddleGap canonicalGap (s : ℝ) (count canonicalGap s g)) (t - s) g := by
  exact count_sub_eq_postStraddleGap_at_count canonicalGap g
    (SquareIce.FullPlaneWalk.ClockBridge.goodPathOfGoodRateTwoGaps g hg) s t hst

/-- The two existing names for the canonical infinite-product clock law are
definitionally identical; this introduces no second independence theorem. -/
theorem rateTwoGapLaw_eq_canonicalGapMeasure :
    SquareIce.FullPlaneWalk.rateTwoGapLaw = canonicalGapMeasure := rfl

/-- Almost sure canonical residual dictionary under the actual product law.
Only goodness is obtained almost surely; the algebraic identity itself is
pointwise on every good fibre. -/
theorem ae_canonical_count_sub_eq_postStraddleGap_at_count (s t : ℝ≥0)
    (hst : s ≤ t) :
    ∀ᵐ g ∂SquareIce.FullPlaneWalk.rateTwoGapLaw,
      count canonicalGap t g - count canonicalGap s g =
        count (postStraddleGap canonicalGap (s : ℝ) (count canonicalGap s g)) (t - s) g := by
  filter_upwards [SquareIce.FullPlaneWalk.ClockBridge.ae_goodRateTwoGaps] with g hg
  exact canonical_count_sub_eq_postStraddleGap_at_count g hg s t hst

end SquareIce.FullPlaneWalk.PostStraddleCount
