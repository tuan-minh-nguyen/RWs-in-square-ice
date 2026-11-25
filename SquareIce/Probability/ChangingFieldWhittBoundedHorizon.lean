/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittJumpCondition
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Bounded-horizon strengthening of the Whitt path-jump tails

Wave 88 gives the all-positive-real-horizon path tails one fixed horizon at a
time. Since the realized-arrival clock is monotone, its integer majorant also
controls a horizon which varies with the array index. On the same common AE
event we consequently obtain shifted square-tail summability for every bounded
positive horizon sequence, and uniform convergence to zero on every interval
`(0,q]`. Positive acceleration and continuous compensators remain explicit;
the exact arrival dictionary retains terminal arrivals.

This is a pathwise jump-localization estimate only. It is not an Aldous bound,
path tightness, bracket convergence, corrector removal or an FCLT.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittBoundedHorizon

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
open SquareIce.FullPlaneWalk.ChangingFieldWhittJumpCondition

noncomputable section

private lemma continuousMaxSquaredCoordinateJump_mono
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis)
    {s t : ℝ} (hst : s ≤ t) :
    continuousMaxSquaredCoordinateJump u clock ω start C s i ≤
      continuousMaxSquaredCoordinateJump u clock ω start C t i := by
  unfold continuousMaxSquaredCoordinateJump
  norm_cast
  apply Finset.sup_le
  intro k hk
  exact Finset.le_sup
    (f := fun k => ‖planarCoordinate i (continuousCorrectedVectorJump u ω start C k)‖₊ ^ 2)
    (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (clock.monotone_count hst)))

private lemma realPathMaxJump_mono
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis)
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    realPathMaxJump (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) s ≤
      realPathMaxJump (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) t := by
  rw [realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
      u hH hT a ω start z i hs,
    realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
      u hH hT a ω start z i ht]
  apply Real.sqrt_le_sqrt
  unfold canonicalNormalizedContinuousMaxSquaredCoordinateJump
  exact div_le_div_of_nonneg_right
    (continuousMaxSquaredCoordinateJump_mono u (realizedJumpClock z.1)
      ω start z.2 i (mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hT.le)) (sq_nonneg a)

private lemma realPathMaxJump_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis)
    {s : ℝ≥0} (hs : 0 < s) :
    0 ≤ realPathMaxJump (normalizedAcceleratedCorrectedRealPath u H T a ω start z i) s := by
  rw [realPathMaxJump_normalizedAcceleratedCorrectedRealPath_eq_sqrt
    u hH hT a ω start z i hs]
  exact Real.sqrt_nonneg _

/-- **Bounded varying-horizon jump tails.** On Wave 88's single common AE
environment/path event, let `s n` be any positive accelerated horizon bounded
by the integer `q`. The diagonal squared path-jump sequence and all its shifts
are summable, and both the path maximum and its square tend to zero along `s n`.
The horizon is allowed to depend on every array index; no fixed-grid or fixed-
horizon specialization is hidden in the statement. -/
theorem ae_quenchedRealPathMaxJump_bounded_varying_horizons_of_annealed
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n)) (start : Lattice)
    (hsum : ∀ q : ℕ, Summable (fun n => annealedNormalizedMaxSquaredJump
      D (U n) start (T n * (q : ℝ)) (a n))) :
    ∀ᵐ ω ∂D.π, ∀ᵐ z ∂independentQuenchedLaw ω start,
      ∀ (i : Axis) (q : ℕ) (s : ℕ → ℝ≥0),
        (∀ n, 0 < s n) → (∀ n, s n ≤ (q : ℝ≥0)) →
        (∀ j : ℕ, Summable (fun n =>
          (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
            (U (n + j)) (H (n + j)) (T (n + j)) (a (n + j)) ω start z i)
            (s (n + j))) ^ 2)) ∧
        Tendsto (fun n => realPathMaxJump (normalizedAcceleratedCorrectedRealPath
          (U n) (H n) (T n) (a n) ω start z i) (s n)) atTop (𝓝 0) ∧
        Tendsto (fun n => (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
          (U n) (H n) (T n) (a n) ω start z i) (s n)) ^ 2) atTop (𝓝 0) := by
  filter_upwards [ae_quenchedRealPathMaxJump_all_horizons_of_annealed
    D U B H T a hu hB hbound hT hH start hsum] with ω hω
  filter_upwards [hω] with z hz
  intro i q s hs hsq
  have hq : (0 : ℝ≥0) < (q : ℝ≥0) := (hs 0).trans_le (hsq 0)
  have hmajor := hz i (q : ℝ≥0) hq
  have hmono (n : ℕ) :
      realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (s n) ≤
      realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (q : ℝ≥0) :=
    realPathMaxJump_mono (U n) (hH n) (hT n) (a n) ω start z i
      (hs n) hq (hsq n)
  have hnonneg (n : ℕ) : 0 ≤ realPathMaxJump
      (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (s n) :=
    realPathMaxJump_nonneg (U n) (hH n) (hT n) (a n) ω start z i (hs n)
  have hsqmono (n : ℕ) :
      (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (s n)) ^ 2 ≤
      (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (q : ℝ≥0)) ^ 2 :=
    pow_le_pow_left₀ (hnonneg n) (hmono n) 2
  refine ⟨fun j => ?_, squeeze_zero hnonneg (fun n => hmono n) hmajor.2.1,
    squeeze_zero (fun n => sq_nonneg _) (fun n => hsqmono n) hmajor.2.2⟩
  apply (hmajor.1 j).of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  exact hsqmono (n + j)

/-- **Uniform jump localization on every bounded positive horizon interval.**
On the same common AE event, both the literal strict-left path maximum and its
square converge uniformly to zero on `Set.Ioc 0 q` for every positive integer
`q`. The right endpoint, and hence a terminal arrival at that endpoint, is
included. -/
theorem ae_quenchedRealPathMaxJump_uniform_bounded_horizons_of_annealed
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n)) (start : Lattice)
    (hsum : ∀ q : ℕ, Summable (fun n => annealedNormalizedMaxSquaredJump
      D (U n) start (T n * (q : ℝ)) (a n))) :
    ∀ᵐ ω ∂D.π, ∀ᵐ z ∂independentQuenchedLaw ω start,
      ∀ (i : Axis) (q : ℕ), 0 < q →
        TendstoUniformlyOn
          (fun n s => realPathMaxJump (normalizedAcceleratedCorrectedRealPath
            (U n) (H n) (T n) (a n) ω start z i) s)
          (fun _ => 0) atTop (Set.Ioc 0 (q : ℝ≥0)) ∧
        TendstoUniformlyOn
          (fun n s => (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
            (U n) (H n) (T n) (a n) ω start z i) s) ^ 2)
          (fun _ => 0) atTop (Set.Ioc 0 (q : ℝ≥0)) := by
  filter_upwards [ae_quenchedRealPathMaxJump_all_horizons_of_annealed
    D U B H T a hu hB hbound hT hH start hsum] with ω hω
  filter_upwards [hω] with z hz
  intro i q hq
  have hqnn : (0 : ℝ≥0) < (q : ℝ≥0) := by exact_mod_cast hq
  have hmajor := hz i (q : ℝ≥0) hqnn
  have hmono (n : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 (q : ℝ≥0)) :
      realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s ≤
      realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (q : ℝ≥0) :=
    realPathMaxJump_mono (U n) (hH n) (hT n) (a n) ω start z i hs.1 hqnn hs.2
  have hnonneg (n : ℕ) {s : ℝ≥0} (hs : 0 < s) : 0 ≤ realPathMaxJump
      (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) s :=
    realPathMaxJump_nonneg (U n) (hH n) (hT n) (a n) ω start z i hs
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hmajor.2.1 ε hε
    filter_upwards [eventually_atTop.2 ⟨N, hN⟩] with n hn
    intro s hs
    have hnq : realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (q : ℝ≥0) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (hnonneg n hqnn)] using hn
    have hlt := (hmono n hs).trans_lt hnq
    simpa [Real.dist_eq, abs_of_nonneg (hnonneg n hs.1)] using hlt
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hmajor.2.2 ε hε
    filter_upwards [eventually_atTop.2 ⟨N, hN⟩] with n hn
    intro s hs
    have hnq : (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) (q : ℝ≥0)) ^ 2 < ε := by
      have hn' := hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hn'
      exact hn'
    have hle := pow_le_pow_left₀ (hnonneg n hs.1) (hmono n hs) 2
    have hlt := hle.trans_lt hnq
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact hlt

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittBoundedHorizon
