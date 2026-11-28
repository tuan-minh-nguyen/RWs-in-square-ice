/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentPredictableFinite
import SquareIce.Probability.ObservedFiniteSegmentPredictableTwoPeriodClient

set_option pp.fullNames true
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# A three-arrival spatial client of the finite predictable process

The first new coefficient is the realized east indicator for `w₀ → w₁`; the
second is the completed residual `g₁` clamped to `[0,1]`, multiplied by the
realized east indicator for `w₁ → w₂`. Thus three residual periods see one
initial current state and two genuinely new spatial choices. On two east
choices and `g₁ = 1/2`, the inverse-three normalized terminal bracket is
`3/16`. The law remains the actual history-conditioned observed finite kernel.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite.Client

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod.Client
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
open SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnit
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient

/-- Evaluate a realized lattice state in a completed observed prefix. -/
def prefixState {n t : ℕ} (k : ℕ) (hk : k ≤ n) (hkt : k ≤ t)
    (p : ObservedPrefix n t) : Lattice :=
  p.2 ⟨⟨k, Finset.mem_Iic.mpr hk⟩, hkt⟩

/-- Evaluate a completed residual clock in an observed prefix. -/
def prefixClock {n t : ℕ} (k : ℕ) (hk : k ≤ n) (hkt : k < t)
    (p : ObservedPrefix n t) : ℝ :=
  p.1 ⟨⟨k, Finset.mem_Iic.mpr hk⟩, hkt⟩

lemma measurable_prefixState {n t : ℕ} (k : ℕ) (hk : k ≤ n) (hkt : k ≤ t) :
    Measurable (prefixState (n := n) (t := t) k hk hkt) := by
  exact (measurable_pi_apply (⟨⟨k, Finset.mem_Iic.mpr hk⟩, hkt⟩ :
    ObservedStatePrefix n t)).comp measurable_snd

lemma measurable_prefixClock {n t : ℕ} (k : ℕ) (hk : k ≤ n) (hkt : k < t) :
    Measurable (prefixClock (n := n) (t := t) k hk hkt) := by
  exact (measurable_pi_apply (⟨⟨k, Finset.mem_Iic.mpr hk⟩, hkt⟩ :
    ObservedClockPrefix n t)).comp measurable_fst

/-- Indicator of a realized east transition between two successive states. -/
def realizedEast (q : Lattice × Lattice) : ℝ := eastCurrentObservable q.1 q.2

lemma realizedEast_apply (q : Lattice × Lattice) :
    realizedEast q = if q.2 - q.1 = spatialJump eastChoice then 1 else 0 := by
  classical
  rw [realizedEast, eastCurrentObservable_apply]
  by_cases hq : q.2 - q.1 = spatialJump eastChoice
  · simp only [eastCurrentEvent, Set.mem_ofPred_eq, hq, if_pos]
  · simp only [eastCurrentEvent, Set.mem_ofPred_eq, hq]

lemma realizedEast_of_east {x y : Lattice} (h : y - x = spatialJump eastChoice) :
    realizedEast (x, y) = 1 := by
  rw [realizedEast_apply, h, if_pos rfl]

lemma measurable_realizedEast : Measurable realizedEast := measurable_of_countable _

lemma realizedEast_bound (q : Lattice × Lattice) : ‖realizedEast q‖ ≤ 1 := by
  rw [realizedEast_apply]
  split_ifs <;> norm_num

lemma realizedEast_sq (q : Lattice × Lattice) : (realizedEast q) ^ 2 = realizedEast q := by
  rw [realizedEast_apply]
  split_ifs <;> norm_num

/-- Coefficient one: the actual spatial choice producing `w₁` is already
visible at the beginning of residual period one. -/
def firstSpatialCoefficient (p : ObservedPrefix 2 1) : ℝ :=
  realizedEast (prefixState 0 (by norm_num) (by norm_num) p,
    prefixState 1 (by norm_num) (by norm_num) p)

/-- Coefficient two: completed `g₁` and the actual choice producing `w₂`, but
not the choice after residual period two. -/
def secondSpatialCoefficient (p : ObservedPrefix 2 2) : ℝ :=
  clampResidual (prefixClock 1 (by norm_num) (by norm_num) p) *
    realizedEast (prefixState 1 (by norm_num) (by norm_num) p,
      prefixState 2 (by norm_num) (by norm_num) p)

lemma measurable_firstSpatialCoefficient : Measurable firstSpatialCoefficient := by
  exact measurable_realizedEast.comp
    ((measurable_prefixState 0 (by norm_num) (by norm_num)).prodMk
      (measurable_prefixState 1 (by norm_num) (by norm_num)))

lemma measurable_secondSpatialCoefficient : Measurable secondSpatialCoefficient := by
  exact (measurable_clampResidual.comp (measurable_prefixClock 1
    (by norm_num) (by norm_num))).mul (measurable_realizedEast.comp
      ((measurable_prefixState 1 (by norm_num) (by norm_num)).prodMk
        (measurable_prefixState 2 (by norm_num) (by norm_num))))

lemma firstSpatialCoefficient_bound (p : ObservedPrefix 2 1) :
    ‖firstSpatialCoefficient p‖ ≤ 1 := realizedEast_bound _

lemma secondSpatialCoefficient_bound (p : ObservedPrefix 2 2) :
    ‖secondSpatialCoefficient p‖ ≤ 1 := by
  unfold secondSpatialCoefficient
  rw [norm_mul, Real.norm_of_nonneg (clampResidual_nonneg' _)]
  calc
    clampResidual (prefixClock 1 (by norm_num) (by norm_num) p) *
        ‖realizedEast (prefixState 1 (by norm_num) (by norm_num) p,
          prefixState 2 (by norm_num) (by norm_num) p)‖ ≤ 1 * 1 :=
      mul_le_mul (clampResidual_le_one _) (realizedEast_bound _)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Transport along an equality of prefix cutoff times, with the motive kept
explicit for dependent prefix types. -/
def castPrefix {n s t : ℕ} (h : s = t) (p : ObservedPrefix n s) :
    ObservedPrefix n t := Eq.mp (congrArg (ObservedPrefix n) h) p

/-- A genuine three-arrival coefficient family. The zero coefficient is one;
the next two use the actual successive spatial transitions. -/
def threeArrivalCoefficient (i : ↥(Finset.Iic 2)) : ObservedPrefix 2 i.1 → ℝ :=
  if h0 : i.1 = 0 then fun _ => 1
  else if h1 : i.1 = 1 then fun p => firstSpatialCoefficient (castPrefix h1 p)
  else fun p => secondSpatialCoefficient (castPrefix
    (show i.1 = 2 from by have hi := Finset.mem_Iic.mp i.2; omega) p)

lemma measurable_threeArrivalCoefficient (i : ↥(Finset.Iic 2)) :
    Measurable (threeArrivalCoefficient i) := by
  fin_cases i
  · change Measurable (fun _ : ObservedPrefix 2 0 => (1 : ℝ))
    exact measurable_const
  · change Measurable (fun p : ObservedPrefix 2 1 => firstSpatialCoefficient p)
    exact measurable_firstSpatialCoefficient
  · change Measurable (fun p : ObservedPrefix 2 2 => secondSpatialCoefficient p)
    exact measurable_secondSpatialCoefficient

lemma threeArrivalCoefficient_bound (i : ↥(Finset.Iic 2))
    (p : ObservedPrefix 2 i.1) : ‖threeArrivalCoefficient i p‖ ≤ 1 := by
  fin_cases i
  · norm_num [threeArrivalCoefficient]
  · simpa [threeArrivalCoefficient, castPrefix] using firstSpatialCoefficient_bound (p := p)
  · simpa [threeArrivalCoefficient, castPrefix] using secondSpatialCoefficient_bound (p := p)

/-- Square-root-of-three normalization for the three residual periods. -/
def threeArrivalScale : ℝ := (Real.sqrt 3)⁻¹

lemma threeArrivalScale_sq : threeArrivalScale ^ 2 = 1 / 3 := by
  unfold threeArrivalScale
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Actual-kernel martingale with the nonconstant three-arrival client. -/
theorem diagonal_martingale_threeArrivalProcess (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    Martingale (observedFiniteProcess threeArrivalCoefficient) (observedFiniteFiltration 2)
      (observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 2 p) := by
  exact martingale_observedFiniteProcess_observedFiniteKernel
    exitVisibilityDiagonalEnvironment start 0 2 p threeArrivalCoefficient
    measurable_threeArrivalCoefficient (fun _ => 1) threeArrivalCoefficient_bound

/-- Actual-kernel normalized process with the nonconstant three-arrival client. -/
theorem diagonal_martingale_normalizedThreeArrivalProcess (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    Martingale (normalizedObservedFiniteProcess threeArrivalScale threeArrivalCoefficient)
      (observedFiniteFiltration 2)
      (observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 2 p) := by
  exact martingale_normalizedObservedFiniteProcess_observedFiniteKernel
    exitVisibilityDiagonalEnvironment start 0 2 p threeArrivalScale threeArrivalCoefficient
    measurable_threeArrivalCoefficient (fun _ => 1) threeArrivalCoefficient_bound

/-- Actual-kernel compensated square with the explicit three-arrival bracket. -/
theorem diagonal_martingale_normalizedThreeArrivalCompensatedSquare (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    Martingale (normalizedObservedFiniteCompensatedSquare threeArrivalScale
      threeArrivalCoefficient) (observedFiniteFiltration 2)
      (observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 2 p) := by
  exact martingale_normalizedObservedFiniteCompensatedSquare_observedFiniteKernel
    exitVisibilityDiagonalEnvironment start 0 2 p threeArrivalScale threeArrivalCoefficient
    measurable_threeArrivalCoefficient (fun _ => 1) threeArrivalCoefficient_bound

@[simp] lemma threeArrivalCoefficient_at_zero (p : ObservedPrefix 2 0) :
    threeArrivalCoefficient ⟨0, by simp⟩ p = 1 := by
  simp [threeArrivalCoefficient]

@[simp] lemma threeArrivalCoefficient_at_one (p : ObservedPrefix 2 1) :
    threeArrivalCoefficient ⟨1, by simp⟩ p = firstSpatialCoefficient p := by
  simp [threeArrivalCoefficient, castPrefix]

@[simp] lemma threeArrivalCoefficient_at_two (p : ObservedPrefix 2 2) :
    threeArrivalCoefficient ⟨2, by simp⟩ p = secondSpatialCoefficient p := by
  simp [threeArrivalCoefficient, castPrefix]

lemma firstSpatialCoefficient_observedPrefix
    (z : ResidualGapSegment 2 × ObservedWalkSegment 2) :
    firstSpatialCoefficient (observedPrefix 1 z) =
      realizedEast (z.2 ⟨0, by simp⟩, z.2 ⟨1, by simp⟩) := by
  rfl

lemma secondSpatialCoefficient_observedPrefix
    (z : ResidualGapSegment 2 × ObservedWalkSegment 2) :
    secondSpatialCoefficient (observedPrefix 2 z) =
      clampResidual (z.1 ⟨1, by simp⟩) *
        realizedEast (z.2 ⟨1, by simp⟩, z.2 ⟨2, by simp⟩) := by
  rfl

/-- A realized transition in the actual finite real-time projection is the
corresponding literal next-choice jump, with the `2time` skeleton offset
unchanged. -/
lemma observedRealTimeFuture_increment (s : ℝ) (start : Lattice) (a n : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i j : ↥(Finset.Iic n))
    (hij : j.1 = i.1 + 1) :
    (observedRealTimeFuture s start a n z).2 j -
      (observedRealTimeFuture s start a n z).2 i =
        spatialJump (z.2 (a + 1 + i.1)) := by
  change walkState start z.2 (a + 1 + j.1) - walkState start z.2 (a + 1 + i.1) = _
  rw [hij, show a + 1 + (i.1 + 1) = (a + 1 + i.1) + 1 by omega, walkState_succ]
  abel

lemma firstSpatialCoefficient_realTimeFuture_of_east (s : ℝ) (start : Lattice) (a : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (he : z.2 (a + 1) = eastChoice) :
    firstSpatialCoefficient (observedPrefix 1 (observedRealTimeFuture s start a 2 z)) = 1 := by
  rw [firstSpatialCoefficient_observedPrefix]
  apply realizedEast_of_east
  have h := observedRealTimeFuture_increment s start a 2 z
    ⟨0, by simp⟩ ⟨1, by simp⟩ rfl
  simp only [add_zero] at h
  rw [he] at h
  exact h

lemma secondSpatialCoefficient_realTimeFuture_of_east (s : ℝ) (start : Lattice) (a : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (he : z.2 (a + 2) = eastChoice)
    (hg : (observedRealTimeFuture s start a 2 z).1 ⟨1, by simp⟩ = 1 / 2) :
    secondSpatialCoefficient (observedPrefix 2 (observedRealTimeFuture s start a 2 z)) =
      1 / 2 := by
  rw [secondSpatialCoefficient_observedPrefix, hg, clampResidual_half]
  have h := observedRealTimeFuture_increment s start a 2 z
    ⟨1, by simp⟩ ⟨2, by simp⟩ rfl
  have he' : z.2 (a + 1 + (1 : ℕ)) = eastChoice := by simpa using he
  rw [realizedEast_of_east (by simpa [he'] using h)]
  norm_num

/-- Explicit terminal normalized bracket when the three coefficients have the
client's evaluated values `1`, `1`, and `1/2`. -/
lemma normalizedThreeArrivalBracket_terminal_of_values
    (z : ResidualGapSegment 2 × ObservedWalkSegment 2)
    (h0 : threeArrivalCoefficient ⟨0, by simp⟩ (observedPrefix 0 z) = 1)
    (h1 : threeArrivalCoefficient ⟨1, by simp⟩ (observedPrefix 1 z) = 1)
    (h2 : threeArrivalCoefficient ⟨2, by simp⟩ (observedPrefix 2 z) = 1 / 2) :
    normalizedObservedFiniteBracket threeArrivalScale threeArrivalCoefficient 3 z = 3 / 16 := by
  change threeArrivalScale ^ 2 * observedFiniteBracket threeArrivalCoefficient 3 z = _
  rw [show observedFiniteBracket threeArrivalCoefficient 3 z =
      observedFiniteBracketIncrementAt threeArrivalCoefficient 0 z +
      observedFiniteBracketIncrementAt threeArrivalCoefficient 1 z +
      observedFiniteBracketIncrementAt threeArrivalCoefficient 2 z from by
    norm_num [observedFiniteBracket, Finset.sum_range_succ]]
  rw [observedFiniteBracketIncrementAt_of_lt threeArrivalCoefficient (by norm_num : 0 < 3),
    observedFiniteBracketIncrementAt_of_lt threeArrivalCoefficient (by norm_num : 1 < 3),
    observedFiniteBracketIncrementAt_of_lt threeArrivalCoefficient (by norm_num : 2 < 3)]
  simp only [observedFiniteBracketIncrement]
  change threeArrivalScale ^ 2 *
    ((1 / 4 : ℝ) * (threeArrivalCoefficient ⟨0, by simp⟩ (observedPrefix 0 z)) ^ 2 +
      (1 / 4 : ℝ) * (threeArrivalCoefficient ⟨1, by simp⟩ (observedPrefix 1 z)) ^ 2 +
      (1 / 4 : ℝ) * (threeArrivalCoefficient ⟨2, by simp⟩ (observedPrefix 2 z)) ^ 2) = _
  rw [h0, h1, h2, threeArrivalScale_sq]
  norm_num

/-- **Nonzero three-arrival actual-data bracket.** The two new east choices
produce `w₁` and `w₂`, while the completed residual `g₁` is one half. -/
theorem diagonal_normalizedThreeArrivalBracket_east (s : ℝ) (start : Lattice) (a : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (he1 : z.2 (a + 1) = eastChoice) (he2 : z.2 (a + 2) = eastChoice)
    (hg : (observedRealTimeFuture s start a 2 z).1 ⟨1, by simp⟩ = 1 / 2) :
    normalizedObservedFiniteBracket threeArrivalScale threeArrivalCoefficient 3
      (observedRealTimeFuture s start a 2 z) = 3 / 16 := by
  apply normalizedThreeArrivalBracket_terminal_of_values
  · exact threeArrivalCoefficient_at_zero _
  · rw [threeArrivalCoefficient_at_one]
    exact firstSpatialCoefficient_realTimeFuture_of_east s start a z he1
  · rw [threeArrivalCoefficient_at_two]
    exact secondSpatialCoefficient_realTimeFuture_of_east s start a z he2 hg

/-- The computed three-arrival physical bracket is strictly nonzero on the
same actual east-choice/gap data. -/
theorem diagonal_normalizedThreeArrivalBracket_east_pos (s : ℝ) (start : Lattice) (a : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (he1 : z.2 (a + 1) = eastChoice) (he2 : z.2 (a + 2) = eastChoice)
    (hg : (observedRealTimeFuture s start a 2 z).1 ⟨1, by simp⟩ = 1 / 2) :
    0 < normalizedObservedFiniteBracket threeArrivalScale threeArrivalCoefficient 3
      (observedRealTimeFuture s start a 2 z) := by
  rw [diagonal_normalizedThreeArrivalBracket_east s start a z he1 he2 hg]
  norm_num

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite.Client
