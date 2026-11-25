/-
Native finite-window and left-limit arrival dictionary.  The finite-window
mechanism was reviewed in Christian Garry's `LevyStochCalc/Poisson/JumpTimes.lean`
at commit 59d2f3a8da3b6bb807e595b26721177099622dc3 (Apache-2.0,
Lean 4.32.0).  The direct `Fin` enumeration and all square-ice path results are
natively re-elaborated here; no foreign source or compiled artifact is imported.
-/

import SquareIce.Probability.WhittCorrectedContinuousJump
import SquareIce.Probability.RealTimeCountDeconditioning
import Mathlib.Topology.Order.LeftRightLim

/-!
# Arrival enumeration and the corrected-path jump dictionary

For every nonexplosive jump clock, the arrivals in `(s,t]` are enumerated by
`Fin (count t - count s)` with their natural order.  The realized exponential
clock uses the same enumeration on every sample, including its disclosed
fallback.  On a good fibre its values are the literal partial-sum arrivals.

For the corrected vector path with a continuous compensator, the entire set of
left discontinuities is exactly the image of the arrivals whose algebraic
corrected jump is nonzero.  Consequently the event of a discontinuity in a
fixed measurable interval is measurable on the realized clock space.  This is
pathwise/measurable geometry, not a new stopping-time, independence, strong-
measurability or QIP theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder
open ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open RealTimeCountDeconditioning
open WhittCorrectedContinuousJump

noncomputable section

namespace JumpClock

/-- The strictly increasing enumeration of arrivals in `(s,t]`, with an
arrival at `s` excluded and an arrival at `t` included. -/
def arrivalIocEnum (c : JumpClock) (s t : ℝ) :
    Fin (c.count t - c.count s) → ℝ :=
  fun i => c.jumpTime (c.count s + i.1)

/-- The explicit finite-window arrival enumeration is strictly monotone. -/
theorem strictMono_arrivalIocEnum (c : JumpClock) (s t : ℝ) :
    StrictMono (c.arrivalIocEnum s t) := by
  intro i j hij
  apply c.strictMono
  exact Nat.add_lt_add_left hij _

/-- The range of the explicit enumeration is exactly the arrival set in the
half-open window.  No ordered-window hypothesis or finite-set choice is used. -/
theorem range_arrivalIocEnum (c : JumpClock) (s t : ℝ) :
    Set.range (c.arrivalIocEnum s t) =
      {u : ℝ | ∃ k : ℕ, c.jumpTime k = u ∧ u ∈ Set.Ioc s t} := by
  ext u
  constructor
  · rintro ⟨i, rfl⟩
    have hi : c.count s + i.1 < c.count t := by
      have := i.2
      omega
    refine ⟨c.count s + i.1, rfl, ?_, c.jumpTime_le_of_lt_count hi⟩
    exact lt_of_not_ge fun h =>
      (Nat.not_lt_of_ge (Nat.le_add_right (c.count s) i.1))
        (c.lt_count_of_jumpTime_le h)
  · rintro ⟨k, rfl, hks, hkt⟩
    have hkt' : k < c.count t := c.lt_count_of_jumpTime_le hkt
    have hks' : c.count s ≤ k := by
      by_contra! hk
      exact (not_lt_of_ge (c.jumpTime_le_of_lt_count hk)) hks
    let i : Fin (c.count t - c.count s) := ⟨k - c.count s, by omega⟩
    refine ⟨i, ?_⟩
    change c.jumpTime (c.count s + (k - c.count s)) = c.jumpTime k
    congr 1
    omega

end JumpClock

namespace CorrectedArrivalJumpDictionary

/-- On the good fibre the range of the explicit finite-window enumeration is
exactly the set of literal partial-sum arrivals in the window. -/
theorem range_arrivalIocEnum_goodRateTwoGaps
    (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g) (s t : ℝ) :
    Set.range ((goodJumpClock g hg).arrivalIocEnum s t) =
      {u : ℝ | ∃ k : ℕ, arrivalTime g k = u ∧ u ∈ Set.Ioc s t} := by
  simpa only [goodJumpClock_jumpTime] using
    (goodJumpClock g hg).range_arrivalIocEnum s t

/-- Every realized clock arrival is globally measurable, with the regular
clock retained on the bad fibre. -/
theorem measurable_realizedJumpTime (k : ℕ) :
    Measurable (fun g : RateTwoClockSpace => (realizedJumpClock g).jumpTime k) := by
  classical
  have heq : (fun g : RateTwoClockSpace => (realizedJumpClock g).jumpTime k) =
      fun g => if GoodRateTwoGaps g then arrivalTime g k else (k : ℝ) + 1 := by
    funext g
    by_cases hg : GoodRateTwoGaps g
    · rw [if_pos hg, realizedJumpClock_of_good g hg]
      rfl
    · simp [realizedJumpClock, hg, JumpClock.regularClock]
  rw [heq]
  apply Measurable.ite measurableSet_goodRateTwoGaps
  · unfold arrivalTime
    fun_prop
  · fun_prop

/-- Having a realized arrival in a fixed half-open interval is measurable. -/
theorem measurableSet_exists_realizedJumpTime_mem_Ioc (s t : ℝ) :
    MeasurableSet {g : RateTwoClockSpace |
      ∃ k : ℕ, (realizedJumpClock g).jumpTime k ∈ Set.Ioc s t} := by
  rw [show {g : RateTwoClockSpace |
      ∃ k : ℕ, (realizedJumpClock g).jumpTime k ∈ Set.Ioc s t} =
      ⋃ k : ℕ, {g | (realizedJumpClock g).jumpTime k ∈ Set.Ioc s t} by
    ext g
    simp]
  exact MeasurableSet.iUnion fun k =>
    measurableSet_Ioc.preimage (measurable_realizedJumpTime k)

/-- The genuine `Function.leftLim` at an arrival is the previously defined
pre-jump corrected state; the continuous compensator is evaluated at the same
arrival time. -/
@[simp] theorem leftLim_continuousCorrectedVectorPath_jumpTime
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    Function.leftLim (continuousCorrectedVectorPath u H clock ω start C)
      (clock.jumpTime k) = continuousCorrectedVectorLeftLimit u H clock ω start C k := by
  exact leftLim_eq_of_tendsto
    (tendsto_continuousCorrectedVectorPath_nhdsLT_jumpTime u hH clock ω start C k)

/-- Away from every arrival the left limit is the value of the corrected path. -/
theorem leftLim_continuousCorrectedVectorPath_of_ne_jumpTime
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) {t : ℝ}
    (ht : ∀ k, t ≠ clock.jumpTime k) :
    Function.leftLim (continuousCorrectedVectorPath u H clock ω start C) t =
      continuousCorrectedVectorPath u H clock ω start C t := by
  exact (continuousAt_continuousCorrectedVectorPath_of_ne_jumpTime
    u hH clock ω start C ht).continuousWithinAt.leftLim_eq

/-- The entire left-discontinuity set is the arrival image weighted by the
actual nonzero corrected jumps.  Repeated corrected states therefore disappear
from the discontinuity set even though their clock arrivals remain present. -/
theorem setOf_leftLim_ne_continuousCorrectedVectorPath
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) :
    {t : ℝ | Function.leftLim (continuousCorrectedVectorPath u H clock ω start C) t ≠
        continuousCorrectedVectorPath u H clock ω start C t} =
      clock.jumpTime '' {k | continuousCorrectedVectorJump u ω start C k ≠ 0} := by
  ext t
  constructor
  · intro ht
    have hnot : ¬ ∀ k, t ≠ clock.jumpTime k := by
      intro h
      exact ht (leftLim_continuousCorrectedVectorPath_of_ne_jumpTime
        u hH clock ω start C h)
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    subst t
    refine ⟨k, ?_, rfl⟩
    intro hk0
    apply ht
    have hjump := continuousCorrectedVectorPath_sub_leftLimit u H clock ω start C k
    rw [leftLim_continuousCorrectedVectorPath_jumpTime u hH clock ω start C k]
    exact (sub_eq_zero.mp (hjump.trans hk0)).symm
  · rintro ⟨k, hk, rfl⟩
    change Function.leftLim (continuousCorrectedVectorPath u H clock ω start C)
      (clock.jumpTime k) ≠ continuousCorrectedVectorPath u H clock ω start C (clock.jumpTime k)
    rw [leftLim_continuousCorrectedVectorPath_jumpTime u hH clock ω start C k]
    intro heq
    have hjump := continuousCorrectedVectorPath_sub_leftLimit u H clock ω start C k
    rw [heq, sub_self] at hjump
    exact hk hjump.symm

/-- The event that the literal corrected vector path has a left discontinuity
in a fixed half-open interval is measurable on the clock space.  The proof uses
the countable arrival dictionary rather than quantifying measurably over an
uncountable time set. -/
theorem measurableSet_exists_leftDiscontinuity_mem_Ioc
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (s t : ℝ) :
    MeasurableSet {g : RateTwoClockSpace | ∃ r ∈ Set.Ioc s t,
      Function.leftLim
        (continuousCorrectedVectorPath u H (realizedJumpClock g) ω start C) r ≠
      continuousCorrectedVectorPath u H (realizedJumpClock g) ω start C r} := by
  let J : Set ℕ := {k | continuousCorrectedVectorJump u ω start C k ≠ 0}
  have hset : {g : RateTwoClockSpace | ∃ r ∈ Set.Ioc s t,
      Function.leftLim
        (continuousCorrectedVectorPath u H (realizedJumpClock g) ω start C) r ≠
      continuousCorrectedVectorPath u H (realizedJumpClock g) ω start C r} =
      ⋃ k : J, {g : RateTwoClockSpace |
        (realizedJumpClock g).jumpTime k.1 ∈ Set.Ioc s t} := by
    ext g
    constructor
    · rintro ⟨r, hr, hdisc⟩
      have hmem : r ∈ (realizedJumpClock g).jumpTime '' J := by
        rw [← setOf_leftLim_ne_continuousCorrectedVectorPath u hH
          (realizedJumpClock g) ω start C]
        exact hdisc
      obtain ⟨k, hk, hkr⟩ := hmem
      refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
      change (realizedJumpClock g).jumpTime k ∈ Set.Ioc s t
      rw [hkr]
      exact hr
    · intro hg
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hg
      refine ⟨(realizedJumpClock g).jumpTime k.1, hk, ?_⟩
      have hmem : (realizedJumpClock g).jumpTime k.1 ∈
          (realizedJumpClock g).jumpTime '' J := ⟨k.1, k.2, rfl⟩
      rw [← setOf_leftLim_ne_continuousCorrectedVectorPath u hH
        (realizedJumpClock g) ω start C] at hmem
      exact hmem
  rw [hset]
  exact MeasurableSet.iUnion fun k =>
    measurableSet_Ioc.preimage (measurable_realizedJumpTime k.1)

/-- On a good exponential-clock fibre the discontinuity event is exactly the
existence of a nonzero corrected jump at a literal partial-sum arrival in the
window.  No identification is asserted on the fallback fibre. -/
theorem exists_leftDiscontinuity_mem_Ioc_iff_goodRateTwoGaps
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (s t : ℝ) :
    (∃ r ∈ Set.Ioc s t,
      Function.leftLim
        (continuousCorrectedVectorPath u H (realizedJumpClock g) ω start C) r ≠
      continuousCorrectedVectorPath u H (realizedJumpClock g) ω start C r) ↔
    ∃ k : ℕ, arrivalTime g k ∈ Set.Ioc s t ∧
      continuousCorrectedVectorJump u ω start C k ≠ 0 := by
  rw [realizedJumpClock_of_good g hg]
  constructor
  · rintro ⟨r, hr, hdisc⟩
    have hmem : r ∈ (goodJumpClock g hg).jumpTime ''
        {k | continuousCorrectedVectorJump u ω start C k ≠ 0} := by
      rw [← setOf_leftLim_ne_continuousCorrectedVectorPath u hH
        (goodJumpClock g hg) ω start C]
      exact hdisc
    obtain ⟨k, hk, hkr⟩ := hmem
    refine ⟨k, ?_, hk⟩
    change (goodJumpClock g hg).jumpTime k ∈ Set.Ioc s t
    rw [hkr]
    exact hr
  · rintro ⟨k, hk, hjump⟩
    refine ⟨arrivalTime g k, hk, ?_⟩
    have hmem : arrivalTime g k ∈ (goodJumpClock g hg).jumpTime ''
        {k | continuousCorrectedVectorJump u ω start C k ≠ 0} := ⟨k, hjump, rfl⟩
    rw [← setOf_leftLim_ne_continuousCorrectedVectorPath u hH
      (goodJumpClock g hg) ω start C] at hmem
    exact hmem

end CorrectedArrivalJumpDictionary

end
end SquareIce.FullPlaneWalk
