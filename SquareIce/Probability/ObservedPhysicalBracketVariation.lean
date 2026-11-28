/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedPhysicalCadlag

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# Exact variation and holding identities for the physical observed bracket

The physical next-choice real-time bracket is a nonnegative arrival sum.  On a
positive, nonexploding clock fibre it is therefore monotone and has locally
bounded variation, with interval variation equal to the literal bracket
increment.  The same arrival-clock occupation theorem gives an exact integral
with a separate unfinished holding term.  A one-arrival compensated-square
identity retains the previous-process mixed term.

These are pathwise regularity and algebra results on the actual observed
clock/choice carrier.  They do not identify this test process with the full
corrected walk, construct a continuous-time predictable covariation, or prove
a real-time product-compensator martingale, normalized convergence, tightness,
or FCLT.  No optional stopping is used.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.BracketVariation

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence
open SquareIce.FullPlaneWalk.ArrivalCount

/-- The first coordinate of the native normalized real-time profile. -/
def normalizedObservedNextChoiceRealTimeProcess (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ)
    (z : ObservedFullSegment) : ℝ :=
  (normalizedObservedNextChoiceRealTimeProfile scale ω F t z).1

/-- The second coordinate of the native normalized real-time profile. -/
def normalizedObservedNextChoiceRealTimeBracket (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ)
    (z : ObservedFullSegment) : ℝ :=
  (normalizedObservedNextChoiceRealTimeProfile scale ω F t z).2

/-- Square minus bracket on the common arrival-indexed physical carrier. -/
def normalizedObservedNextChoiceFullCompensatedSquare (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℕ)
    (z : ObservedFullSegment) : ℝ :=
  (scale * observedNextChoiceFullProcess ω F t z) ^ 2 -
    scale ^ 2 * observedNextChoiceFullBracket ω F t z

/-- The common compensated square subordinated to the literal arrival count. -/
def normalizedObservedNextChoiceRealTimeCompensatedSquare (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ)
    (z : ObservedFullSegment) : ℝ :=
  normalizedObservedNextChoiceFullCompensatedSquare scale ω F
    (observedFullArrivalCount t z) z

lemma normalizedObservedNextChoiceRealTimeCompensatedSquare_eq (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ) (z : ObservedFullSegment) :
    normalizedObservedNextChoiceRealTimeCompensatedSquare scale ω F t z =
      normalizedObservedNextChoiceRealTimeProcess scale ω F t z ^ 2 -
        normalizedObservedNextChoiceRealTimeBracket scale ω F t z := by
  rfl

/-- Every native physical bracket increment is nonnegative pathwise. -/
lemma observedNextChoiceFullBracketIncrement_nonneg (ω : Environment)
    (F : BoundedObservable) (i : ℕ) (z : ObservedFullSegment) :
    0 ≤ observedNextChoiceFullBracketIncrement ω F i z := by
  unfold observedNextChoiceFullBracketIncrement
  positivity

/-- Arrival-indexed brackets retain all their nonnegative past increments. -/
lemma monotone_observedNextChoiceFullBracket (ω : Environment)
    (F : BoundedObservable) (z : ObservedFullSegment) :
    Monotone (fun t => observedNextChoiceFullBracket ω F t z) := by
  intro m n hmn
  unfold observedNextChoiceFullBracket
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    (fun i _hi _hm => observedNextChoiceFullBracketIncrement_nonneg ω F i z)

/-- Exact bracket increment between two arrival indices, with no tail omitted. -/
lemma observedNextChoiceFullBracket_sub (ω : Environment)
    (F : BoundedObservable) (z : ObservedFullSegment) {m n : ℕ} (hmn : m ≤ n) :
    observedNextChoiceFullBracket ω F n z - observedNextChoiceFullBracket ω F m z =
      ∑ i ∈ Finset.Ico m n, observedNextChoiceFullBracketIncrement ω F i z := by
  exact (Finset.sum_Ico_eq_sub
    (fun i => observedNextChoiceFullBracketIncrement ω F i z) hmn).symm

/-- One compensated-square arrival retains the mixed previous-process term and
its unscaled physical residual and bracket increment. -/
lemma normalizedObservedNextChoiceFullCompensatedSquare_succ (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℕ) (z : ObservedFullSegment) :
    normalizedObservedNextChoiceFullCompensatedSquare scale ω F (t + 1) z =
      normalizedObservedNextChoiceFullCompensatedSquare scale ω F t z +
        2 * (scale * observedNextChoiceFullProcess ω F t z) *
          (scale * observedNextChoiceFullInnovation ω F t z) +
        (scale * observedNextChoiceFullInnovation ω F t z) ^ 2 -
        scale ^ 2 * observedNextChoiceFullBracketIncrement ω F t z := by
  unfold normalizedObservedNextChoiceFullCompensatedSquare
  rw [observedNextChoiceFullProcess_succ, observedNextChoiceFullBracket_succ]
  ring

/-- Telescoping the arrival identity over an arbitrary index interval.  The
sum keeps every previous-process mixed lag, every residual square and every
physical bracket increment; no cross-arrival factorization is used. -/
lemma normalizedObservedNextChoiceFullCompensatedSquare_sub (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    {m n : ℕ} (hmn : m ≤ n) :
    normalizedObservedNextChoiceFullCompensatedSquare scale ω F n z -
        normalizedObservedNextChoiceFullCompensatedSquare scale ω F m z =
      ∑ i ∈ Finset.Ico m n,
        (2 * (scale * observedNextChoiceFullProcess ω F i z) *
          (scale * observedNextChoiceFullInnovation ω F i z) +
        (scale * observedNextChoiceFullInnovation ω F i z) ^ 2 -
        scale ^ 2 * observedNextChoiceFullBracketIncrement ω F i z) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ← ih,
      normalizedObservedNextChoiceFullCompensatedSquare_succ]
    ring

@[simp] lemma normalizedObservedNextChoiceFullCompensatedSquare_zero (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment) :
    normalizedObservedNextChoiceFullCompensatedSquare scale ω F 0 z = 0 := by
  simp [normalizedObservedNextChoiceFullCompensatedSquare]

/-- Fixed deterministic real-time process measurability in the whole native
observation.  Joint time/path strong measurability is not asserted. -/
lemma measurable_normalizedObservedNextChoiceRealTimeProcess (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ) :
    Measurable (normalizedObservedNextChoiceRealTimeProcess scale ω F t) := by
  exact (measurable_normalizedObservedNextChoiceRealTimeProfile scale ω F t).fst

/-- Fixed deterministic real-time bracket measurability in the whole native
observation. -/
lemma measurable_normalizedObservedNextChoiceRealTimeBracket (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ) :
    Measurable (normalizedObservedNextChoiceRealTimeBracket scale ω F t) := by
  exact (measurable_normalizedObservedNextChoiceRealTimeProfile scale ω F t).snd

/-- Fixed-time compensated-square measurability follows from the same common
observation, not from a new independent spatial law. -/
lemma measurable_normalizedObservedNextChoiceRealTimeCompensatedSquare (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (t : ℝ) :
    Measurable (normalizedObservedNextChoiceRealTimeCompensatedSquare scale ω F t) := by
  rw [show normalizedObservedNextChoiceRealTimeCompensatedSquare scale ω F t =
      fun z => normalizedObservedNextChoiceRealTimeProcess scale ω F t z ^ 2 -
        normalizedObservedNextChoiceRealTimeBracket scale ω F t z from by
    funext z
    exact normalizedObservedNextChoiceRealTimeCompensatedSquare_eq scale ω F t z]
  exact ((measurable_normalizedObservedNextChoiceRealTimeProcess scale ω F t).pow_const 2).sub
    (measurable_normalizedObservedNextChoiceRealTimeBracket scale ω F t)

/-- The real-time process is càdlàg on every positive nonexploding fibre. -/
lemma isCadlagPath_normalizedObservedNextChoiceRealTimeProcess (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) :
    JumpClock.IsCadlagPath
      (fun t => normalizedObservedNextChoiceRealTimeProcess scale ω F t z) := by
  exact ArrivalCount.isCadlagPath_arrivalNCard_subordinate observedFullGap z hz
    (fun n => scale * observedNextChoiceFullProcess ω F n z)

/-- The real-time bracket is càdlàg on every positive nonexploding fibre. -/
lemma isCadlagPath_normalizedObservedNextChoiceRealTimeBracket (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) :
    JumpClock.IsCadlagPath
      (fun t => normalizedObservedNextChoiceRealTimeBracket scale ω F t z) := by
  exact ArrivalCount.isCadlagPath_arrivalNCard_subordinate observedFullGap z hz
    (fun n => scale ^ 2 * observedNextChoiceFullBracket ω F n z)

/-- The common compensated square is càdlàg on the same good fibre. -/
lemma isCadlagPath_normalizedObservedNextChoiceRealTimeCompensatedSquare (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) :
    JumpClock.IsCadlagPath
      (fun t => normalizedObservedNextChoiceRealTimeCompensatedSquare scale ω F t z) := by
  exact ArrivalCount.isCadlagPath_arrivalNCard_subordinate observedFullGap z hz
    (normalizedObservedNextChoiceFullCompensatedSquare scale ω F · z)

/-- Literal real-time bracket monotonicity on a good clock fibre. -/
lemma monotone_normalizedObservedNextChoiceRealTimeBracket (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) :
    Monotone (fun t => normalizedObservedNextChoiceRealTimeBracket scale ω F t z) := by
  intro s t hst
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg scale)
  apply monotone_observedNextChoiceFullBracket
  exact ArrivalCount.monotone_arrivalNCard observedFullGap z hz hst

/-- On a good fibre the real-time bracket has locally bounded variation on the
whole real line.  This is path regularity only, not predictability. -/
lemma locallyBoundedVariationOn_normalizedObservedNextChoiceRealTimeBracket
    (scale : ℝ) (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) :
    LocallyBoundedVariationOn
      (fun t => normalizedObservedNextChoiceRealTimeBracket scale ω F t z) Set.univ := by
  have hm : MonotoneOn
      (fun t => normalizedObservedNextChoiceRealTimeBracket scale ω F t z) Set.univ :=
    (monotone_normalizedObservedNextChoiceRealTimeBracket scale ω F z hz).monotoneOn Set.univ
  exact hm.locallyBoundedVariationOn

/-- Exact interval variation of the literal physical next-choice bracket. -/
lemma eVariationOn_normalizedObservedNextChoiceRealTimeBracket (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) (s t : ℝ) :
    eVariationOn (fun r => normalizedObservedNextChoiceRealTimeBracket scale ω F r z)
        (Set.univ ∩ Set.Icc s t) =
      ENNReal.ofReal (normalizedObservedNextChoiceRealTimeBracket scale ω F t z -
        normalizedObservedNextChoiceRealTimeBracket scale ω F s z) := by
  have hm : MonotoneOn
      (fun t => normalizedObservedNextChoiceRealTimeBracket scale ω F t z) Set.univ :=
    (monotone_normalizedObservedNextChoiceRealTimeBracket scale ω F z hz).monotoneOn Set.univ
  exact hm.eVariationOn_eq (Set.mem_univ s) (Set.mem_univ t)

/-- The bracket increase over any real-time interval is exactly the sum on the
completed-arrival index interval.  The upper and lower counts are literal. -/
lemma normalizedObservedNextChoiceRealTimeBracket_sub (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) {s t : ℝ} (hst : s ≤ t) :
    normalizedObservedNextChoiceRealTimeBracket scale ω F t z -
        normalizedObservedNextChoiceRealTimeBracket scale ω F s z =
      scale ^ 2 * ∑ i ∈ Finset.Ico (observedFullArrivalCount s z)
        (observedFullArrivalCount t z), observedNextChoiceFullBracketIncrement ω F i z := by
  have hcount : observedFullArrivalCount s z ≤ observedFullArrivalCount t z :=
    ArrivalCount.monotone_arrivalNCard observedFullGap z hz hst
  change scale ^ 2 * observedNextChoiceFullBracket ω F (observedFullArrivalCount t z) z -
      scale ^ 2 * observedNextChoiceFullBracket ω F (observedFullArrivalCount s z) z = _
  rw [← mul_sub]
  exact congrArg (scale ^ 2 * ·) (observedNextChoiceFullBracket_sub ω F z hcount)

/-- **Arbitrary real-time compensated-square increment.**  It is exactly the
sum over the completed-arrival interval of the mixed previous-process terms,
residual squares and physical bracket increments.  In particular, a changing
arrival count does not silently turn this pathwise identity into a real-time
martingale assertion, and no unfinished arrival is inserted. -/
lemma normalizedObservedNextChoiceRealTimeCompensatedSquare_sub (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) {s t : ℝ} (hst : s ≤ t) :
    normalizedObservedNextChoiceRealTimeCompensatedSquare scale ω F t z -
        normalizedObservedNextChoiceRealTimeCompensatedSquare scale ω F s z =
      ∑ i ∈ Finset.Ico (observedFullArrivalCount s z) (observedFullArrivalCount t z),
        (2 * (scale * observedNextChoiceFullProcess ω F i z) *
          (scale * observedNextChoiceFullInnovation ω F i z) +
        (scale * observedNextChoiceFullInnovation ω F i z) ^ 2 -
        scale ^ 2 * observedNextChoiceFullBracketIncrement ω F i z) := by
  apply normalizedObservedNextChoiceFullCompensatedSquare_sub
  exact ArrivalCount.monotone_arrivalNCard observedFullGap z hz hst

/-- Exact occupied-bracket integral.  The final summand is the unfinished
current holding interval, and it multiplies the current cumulative bracket;
completed holding intervals are not collapsed into it. -/
lemma intervalIntegral_normalizedObservedNextChoiceRealTimeBracket (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, normalizedObservedNextChoiceRealTimeBracket scale ω F s z) =
      (∑ k ∈ Finset.range (observedFullArrivalCount t z),
        (ArrivalCount.jumpClock observedFullGap z hz).holdingTime k *
          (scale ^ 2 * observedNextChoiceFullBracket ω F k z)) +
      (t - (ArrivalCount.jumpClock observedFullGap z hz).holdingStart
        (observedFullArrivalCount t z)) *
        (scale ^ 2 * observedNextChoiceFullBracket ω F
          (observedFullArrivalCount t z) z) := by
  simpa only [normalizedObservedNextChoiceRealTimeBracket,
    normalizedObservedNextChoiceRealTimeProfile, observedFullArrivalCount,
    normalizedObservedNextChoiceFullProfile, smul_eq_mul] using
    (ArrivalCount.integral_arrivalNCard_subordinate observedFullGap z hz
      (fun n => scale ^ 2 * observedNextChoiceFullBracket ω F n z) t)

/-- At an actual arrival endpoint the real-time compensated square is exactly
the common full compensated square, including its clock and spatial history. -/
lemma normalizedObservedNextChoiceRealTimeCompensatedSquare_arrivalTime (scale : ℝ)
    (ω : Environment) (F : BoundedObservable) (z : ObservedFullSegment)
    (hz : ArrivalCount.GoodPath observedFullGap z) (n : ℕ) :
    normalizedObservedNextChoiceRealTimeCompensatedSquare scale ω F
        (observedFullArrivalTime (n + 1) z) z =
      normalizedObservedNextChoiceFullCompensatedSquare scale ω F (n + 1) z := by
  unfold normalizedObservedNextChoiceRealTimeCompensatedSquare
  rw [observedFullArrivalCount_arrivalTime z hz n]

/-- One common AE event gives local bounded variation of every fixed physical
test bracket on the actual history-dependent observed kernel. -/
lemma ae_locallyBoundedVariationOn_normalizedObservedNextChoiceRealTimeBracket
    (scale : ℝ) (ω : Environment) (start : Lattice) (a : ℕ)
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((i : ↥(Finset.Iic a)) → Choice))
    (F : BoundedObservable) :
    ∀ᵐ z ∂observedFullKernel ω start a p,
      LocallyBoundedVariationOn
        (fun t => normalizedObservedNextChoiceRealTimeBracket scale ω F t z) Set.univ := by
  filter_upwards [ae_goodPath_observedFullKernel ω start a p] with z hz
  exact locallyBoundedVariationOn_normalizedObservedNextChoiceRealTimeBracket
    scale ω F z hz

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.BracketVariation
