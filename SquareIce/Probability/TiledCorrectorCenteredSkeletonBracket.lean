import SquareIce.Probability.TiledCorrectorTimeBracket

/-!
# Centered skeleton bracket and its raw continuous-time counterpart

The continuous-time corrected jump process has the raw outgoing second moment
`tiledPredictableBracketDensity`.  The discrete compensated skeleton instead
has increment `J - E[J]`; its one-step predictable second moment is therefore
`E[J²] - E[J]²`.  This file proves that conversion with the literal square-ice
outgoing weights, sums it over the actual augmented skeleton path, and keeps
the continuous-time and discrete-skeleton normalizations separate.

The finite-horizon identity is quenched and pathwise.  A separate stationary
one-step identity inserts the accepted four-cell residual/error decomposition.
No continuous-time càdlàg path, optional subordination, centered `d_r`
occupation estimate, `qgood`, `qbrsum`, or diffusive limit is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.FullPlaneWalk

noncomputable section

local instance centeredSkeletonOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Algebraic variance identity for a probability weight on a finite type. -/
theorem weighted_sum_centered_sq_eq {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (J : ι → ℝ) (hw : ∑ c, w c = 1) :
    (∑ c, w c * (J c - ∑ d, w d * J d) ^ 2) =
      (∑ c, w c * J c ^ 2) - (∑ c, w c * J c) ^ 2 := by
  let m : ℝ := ∑ c, w c * J c
  have hexpand : (∑ c, w c * (J c - m) ^ 2) =
      ∑ c, (w c * J c ^ 2 - 2 * m * (w c * J c) + m ^ 2 * w c) := by
    apply Finset.sum_congr rfl
    intro c _hc
    ring
  change (∑ c, w c * (J c - m) ^ 2) = (∑ c, w c * J c ^ 2) - m ^ 2
  rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hw]
  ring

/-- The outgoing conditional mean of the actual tiled corrected jump. -/
def tiledCorrectedChoiceMean (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  ∑ c : Choice, (currentRate a.1 x c / 2) * tiledCorrectedChoiceJump G U ν hν P a x c

/-- Centering the jump gives the increment of the discrete compensated skeleton. -/
def tiledCenteredChoiceJump (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) (c : Choice) : ℝ :=
  tiledCorrectedChoiceJump G U ν hν P a x c - tiledCorrectedChoiceMean G U ν hν P a x

/-- One-step predictable second moment of the compensated discrete skeleton. -/
def tiledCenteredChoiceSecondMoment (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  ∑ c : Choice, (currentRate a.1 x c / 2) *
    (tiledCenteredChoiceJump G U ν hν P a x c) ^ 2

/-- The outgoing weights have sum one, without an ellipticity premise. -/
theorem tiledCorrectedChoiceMean_centered
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    ∑ c : Choice, (currentRate a.1 x c / 2) *
      tiledCenteredChoiceJump G U ν hν P a x c = 0 := by
  let w : Choice → ℝ := fun c => currentRate a.1 x c / 2
  let J : Choice → ℝ := tiledCorrectedChoiceJump G U ν hν P a x
  let m : ℝ := ∑ c, w c * J c
  have hw : ∑ c, w c = 1 := currentRate_half_sum a.1 x
  change (∑ c, w c * (J c - m)) = 0
  calc
    _ = ∑ c, (w c * J c - m * w c) := by
      apply Finset.sum_congr rfl
      intro c _hc
      ring
    _ = (∑ c, w c * J c) - m * ∑ c, w c := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 0 := by rw [hw]; ring

/-- **Exact skeleton variance conversion.**  The raw second moment is the
centered second moment plus the square of its outgoing conditional mean. -/
theorem tiledCenteredChoiceSecondMoment_eq_raw_sub_mean_sq
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledCenteredChoiceSecondMoment G U ν hν P a x =
      tiledCorrectedChoiceSecondMoment G U ν hν P a x -
        (tiledCorrectedChoiceMean G U ν hν P a x) ^ 2 := by
  exact weighted_sum_centered_sq_eq
    (fun c : Choice => currentRate a.1 x c / 2)
    (tiledCorrectedChoiceJump G U ν hν P a x) (currentRate_half_sum a.1 x)

/-- The centered second moment is nonnegative for the literal two active choices. -/
theorem tiledCenteredChoiceSecondMoment_nonneg
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    0 ≤ tiledCenteredChoiceSecondMoment G U ν hν P a x := by
  unfold tiledCenteredChoiceSecondMoment
  apply Finset.sum_nonneg
  intro c _hc
  exact mul_nonneg (div_nonneg (currentRate_nonneg a.1 x c) (by norm_num)) (sq_nonneg _)

/-- Centering can only decrease the raw second moment. -/
theorem tiledCenteredChoiceSecondMoment_le_raw
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledCenteredChoiceSecondMoment G U ν hν P a x ≤
      tiledCorrectedChoiceSecondMoment G U ν hν P a x := by
  rw [tiledCenteredChoiceSecondMoment_eq_raw_sub_mean_sq]
  exact sub_le_self _ (sq_nonneg _)

/-- Rate-two density obtained by subordinating the *centered* discrete
skeleton.  It is deliberately not identified with a constructed continuous-time
path bracket. -/
def tiledCenteredSkeletonBracketDensity (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  2 * tiledCenteredChoiceSecondMoment G U ν hν P a x

/-- The rate-two centered density differs from the raw continuous-time bracket
by twice the squared one-skeleton-step compensator. -/
theorem tiledCenteredSkeletonBracketDensity_eq_raw_sub_two_mean_sq
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledCenteredSkeletonBracketDensity G U ν hν P a x =
      tiledPredictableBracketDensity G U ν hν P a x -
        2 * (tiledCorrectedChoiceMean G U ν hν P a x) ^ 2 := by
  rw [tiledCenteredSkeletonBracketDensity, tiledCenteredChoiceSecondMoment_eq_raw_sub_mean_sq,
    mul_sub, two_mul_tiledCorrectedChoiceSecondMoment]

/-- Nonnegativity of the centered skeleton density. -/
theorem tiledCenteredSkeletonBracketDensity_nonneg
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    0 ≤ tiledCenteredSkeletonBracketDensity G U ν hν P a x := by
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (tiledCenteredChoiceSecondMoment_nonneg G U ν hν P a x)

/-- The centered density is bounded above by the raw bracket density. -/
theorem tiledCenteredSkeletonBracketDensity_le_raw
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledCenteredSkeletonBracketDensity G U ν hν P a x ≤
      tiledPredictableBracketDensity G U ν hν P a x := by
  rw [tiledCenteredSkeletonBracketDensity, ← two_mul_tiledCorrectedChoiceSecondMoment]
  exact mul_le_mul_of_nonneg_left (tiledCenteredChoiceSecondMoment_le_raw G U ν hν P a x)
    (by norm_num : (0 : ℝ) ≤ 2)


section FiniteSkeletonHorizon

/-- Raw rate-two bracket occupation along the actual augmented outgoing path.
This is a skeleton sum, not a Lebesgue occupation integral. -/
def tiledRawSkeletonBracketOccupation (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, tiledPredictableBracketDensity G U ν hν P
    (tiledSkeletonState U a start C k) 0

/-- Centered predictable bracket occupation of the compensated skeleton. -/
def tiledCenteredSkeletonBracketOccupation (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, tiledCenteredSkeletonBracketDensity G U ν hν P
    (tiledSkeletonState U a start C k) 0

/-- The exactly retained finite-horizon square of the one-step compensators. -/
def tiledSkeletonCompensationDefect (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, 2 * (tiledCorrectedChoiceMean G U ν hν P
    (tiledSkeletonState U a start C k) 0) ^ 2

/-- Symmetric part of the raw bracket along the same realized path. -/
def tiledSymmetricSkeletonOccupation (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, tiledSymmetricBracketDensity G U ν hν P
    (tiledSkeletonState U a start C k) 0

/-- Occupation of the genuine arrow-weighted squared-field current divergence. -/
def tiledDivergenceSkeletonOccupation (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, currentDivergenceData
    (fun i => tiledArrowWeightedSquare G U ν hν P i (tiledSkeletonState U a start C k)) 0

@[simp] theorem tiledRawSkeletonBracketOccupation_zero
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) :
    tiledRawSkeletonBracketOccupation G U ν hν P a start C 0 = 0 := by
  simp [tiledRawSkeletonBracketOccupation]

@[simp] theorem tiledCenteredSkeletonBracketOccupation_zero
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) :
    tiledCenteredSkeletonBracketOccupation G U ν hν P a start C 0 = 0 := by
  simp [tiledCenteredSkeletonBracketOccupation]

@[simp] theorem tiledSkeletonCompensationDefect_zero
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) :
    tiledSkeletonCompensationDefect G U ν hν P a start C 0 = 0 := by
  simp [tiledSkeletonCompensationDefect]

/-- **Quenched finite-horizon raw/centered conversion.**  Every term uses the
state `jointTranslate U (walkState start C k) a` of the constructed path. -/
theorem tiledCenteredSkeletonBracketOccupation_eq_raw_sub_defect
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    tiledCenteredSkeletonBracketOccupation G U ν hν P a start C N =
      tiledRawSkeletonBracketOccupation G U ν hν P a start C N -
        tiledSkeletonCompensationDefect G U ν hν P a start C N := by
  unfold tiledCenteredSkeletonBracketOccupation tiledRawSkeletonBracketOccupation
    tiledSkeletonCompensationDefect
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  exact tiledCenteredSkeletonBracketDensity_eq_raw_sub_two_mean_sq G U ν hν P
    (tiledSkeletonState U a start C k) 0

/-- The raw finite-horizon occupation has the source's symmetric-minus-half-
divergence decomposition, with no stationary cancellation of the divergence. -/
theorem tiledRawSkeletonBracketOccupation_eq_symmetric_sub_divergence
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    tiledRawSkeletonBracketOccupation G U ν hν P a start C N =
      tiledSymmetricSkeletonOccupation G U ν hν P a start C N -
        (1 / 2 : ℝ) * tiledDivergenceSkeletonOccupation G U ν hν P a start C N := by
  have hpoint (b : Environment × GridOffset U) :
      tiledPredictableBracketDensity G U ν hν P b 0 =
        tiledSymmetricBracketDensity G U ν hν P b 0 -
          (1 / 2 : ℝ) * currentDivergenceData
            (fun i => tiledArrowWeightedSquare G U ν hν P i b) 0 := by
    rw [show (fun i => tiledArrowWeightedSquare G U ν hν P i b) =
      (fun i y => (arrow i b.1 y : ℝ) *
        (tiledMinimizingValue G U ν hν P i b y) ^ 2) from rfl]
    simpa only [tiledSymmetricBracketDensity] using
      tiledPredictableBracketDensity_eq_symmetric_sub_divergence G U ν hν P b 0
  unfold tiledRawSkeletonBracketOccupation tiledSymmetricSkeletonOccupation
    tiledDivergenceSkeletonOccupation
  calc
    _ = ∑ k ∈ Finset.range N,
        (tiledSymmetricBracketDensity G U ν hν P (tiledSkeletonState U a start C k) 0 -
          (1 / 2 : ℝ) * currentDivergenceData
            (fun i => tiledArrowWeightedSquare G U ν hν P i
              (tiledSkeletonState U a start C k)) 0) := by
      apply Finset.sum_congr rfl
      intro k _hk
      exact hpoint _
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- All three finite-horizon terms in one identity: symmetric energy, current
divergence, and the exact discrete compensator-square defect. -/
theorem tiledCenteredSkeletonBracketOccupation_decomposition
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    tiledCenteredSkeletonBracketOccupation G U ν hν P a start C N =
      tiledSymmetricSkeletonOccupation G U ν hν P a start C N -
        (1 / 2 : ℝ) * tiledDivergenceSkeletonOccupation G U ν hν P a start C N -
        tiledSkeletonCompensationDefect G U ν hν P a start C N := by
  rw [tiledCenteredSkeletonBracketOccupation_eq_raw_sub_defect,
    tiledRawSkeletonBracketOccupation_eq_symmetric_sub_divergence]

/-- Nonnegativity of the raw compensator-square defect. -/
theorem tiledSkeletonCompensationDefect_nonneg
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    0 ≤ tiledSkeletonCompensationDefect G U ν hν P a start C N := by
  unfold tiledSkeletonCompensationDefect
  apply Finset.sum_nonneg
  intro k _hk
  positivity

/-- Consequently the centered finite-horizon bracket is at most the raw one. -/
theorem tiledCenteredSkeletonBracketOccupation_le_raw
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    tiledCenteredSkeletonBracketOccupation G U ν hν P a start C N ≤
      tiledRawSkeletonBracketOccupation G U ν hν P a start C N := by
  rw [tiledCenteredSkeletonBracketOccupation_eq_raw_sub_defect]
  exact sub_le_self _ (tiledSkeletonCompensationDefect_nonneg G U ν hν P a start C N)


end FiniteSkeletonHorizon

section StationaryOneStep

/-- Measurability of one outgoing rate evaluated on an augmented environment. -/
lemma measurable_centeredSkeleton_choiceRate (U : Rect) (x : Lattice) (c : Choice) :
    Measurable (fun a : Environment × GridOffset U => currentRate a.1 x c / 2) := by
  rcases c with ⟨i, b⟩
  cases b
  · exact ((measurable_currentBackwardRate x i).comp measurable_fst).div_const 2
  · exact ((measurable_currentForwardRate x i).comp measurable_fst).div_const 2

/-- Each forward/backward corrected jump is measurable in the augmented state. -/
lemma measurable_tiledCorrectedChoiceJump (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) (c : Choice) :
    Measurable (fun a => tiledCorrectedChoiceJump G U ν hν P a x c) := by
  rcases c with ⟨i, b⟩
  cases b
  · simp_rw [tiledCorrectedChoiceJump_backward G U ν hν P]
    exact (measurable_tiledMinimizingValue_apply G U ν hν P i (x - step i)).neg
  · simp_rw [tiledCorrectedChoiceJump_forward G U ν hν P]
    exact measurable_tiledMinimizingValue_apply G U ν hν P i x

/-- The literal conditional mean is measurable, with no representative chosen. -/
lemma measurable_tiledCorrectedChoiceMean (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Measurable (fun a => tiledCorrectedChoiceMean G U ν hν P a x) := by
  unfold tiledCorrectedChoiceMean
  apply Finset.measurable_sum
  intro c _hc
  exact (measurable_centeredSkeleton_choiceRate U x c).mul
    (measurable_tiledCorrectedChoiceJump G U ν hν P x c)

/-- The centered skeleton bracket is an actual measurable augmented observable. -/
lemma measurable_tiledCenteredSkeletonBracketDensity (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Measurable (fun a => tiledCenteredSkeletonBracketDensity G U ν hν P a x) := by
  unfold tiledCenteredSkeletonBracketDensity tiledCenteredChoiceSecondMoment
    tiledCenteredChoiceJump
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro c _hc
  exact (measurable_centeredSkeleton_choiceRate U x c).mul
    (((measurable_tiledCorrectedChoiceJump G U ν hν P x c).sub
      (measurable_tiledCorrectedChoiceMean G U ν hν P x)).pow_const 2)

/-- A mass-independent bound inherited from the raw bracket, using `0≤centered≤raw`. -/
lemma exists_tiledCenteredSkeletonBracketDensity_bound (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ B : ℝ, ∀ a, ‖tiledCenteredSkeletonBracketDensity G U ν hν P a 0‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_tiledPredictableBracketDensity_bound G U ν hν P
  refine ⟨B, fun a => ?_⟩
  rw [Real.norm_of_nonneg (tiledCenteredSkeletonBracketDensity_nonneg G U ν hν P a 0)]
  calc
    _ ≤ tiledPredictableBracketDensity G U ν hν P a 0 :=
      tiledCenteredSkeletonBracketDensity_le_raw G U ν hν P a 0
    _ = ‖tiledPredictableBracketDensity G U ν hν P a 0‖ :=
      (Real.norm_of_nonneg (tiledPredictableBracketDensity_nonneg G U ν hν P a 0)).symm
    _ ≤ B := hB a

/-- The raw bracket is integrable under every stationary joint probability law. -/
lemma integrable_tiledPredictableBracketDensity_centeredSkeleton (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (fun a => tiledPredictableBracketDensity G U ν hν P a 0) (jointLaw D U) := by
  obtain ⟨B, hB⟩ := exists_tiledPredictableBracketDensity_bound G U ν hν P
  exact Integrable.of_bound
    (measurable_tiledPredictableBracketDensity G U ν hν P).aestronglyMeasurable B
    (ae_of_all _ hB)

/-- The centered skeleton bracket is likewise integrable without a cell-moment premise. -/
lemma integrable_tiledCenteredSkeletonBracketDensity (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (fun a => tiledCenteredSkeletonBracketDensity G U ν hν P a 0)
      (jointLaw D U) := by
  obtain ⟨B, hB⟩ := exists_tiledCenteredSkeletonBracketDensity_bound G U ν hν P
  exact Integrable.of_bound
    (measurable_tiledCenteredSkeletonBracketDensity G U ν hν P 0).aestronglyMeasurable B
    (ae_of_all _ hB)

/-- Integrability of the actual one-step compensation-square term, not a new
finite-horizon or fixed-time path-measure assumption. -/
lemma integrable_tiledCenteredSkeletonCompensation (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (fun a => 2 * (tiledCorrectedChoiceMean G U ν hν P a 0) ^ 2)
      (jointLaw D U) := by
  have heq : (fun a : Environment × GridOffset U =>
      2 * (tiledCorrectedChoiceMean G U ν hν P a 0) ^ 2) =
      (fun a => tiledPredictableBracketDensity G U ν hν P a 0 -
        tiledCenteredSkeletonBracketDensity G U ν hν P a 0) := by
    funext a
    rw [tiledCenteredSkeletonBracketDensity_eq_raw_sub_two_mean_sq]
    ring
  rw [heq]
  exact (integrable_tiledPredictableBracketDensity_centeredSkeleton D G U ν hν P).sub
    (integrable_tiledCenteredSkeletonBracketDensity D G U ν hν P)

/-- **Stationary one-step centered bracket with residual and compensation defect.**
The accepted four-cell theorem supplies the raw residual/error decomposition;
the final integral is kept explicitly rather than assumed small or zero. -/
theorem integral_tiledCenteredSkeletonBracketDensity_eq_residual_add_error_sub_defect
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, tiledCenteredSkeletonBracketDensity G U ν hν P a 0 ∂jointLaw D U) =
      (∫ a, ‖localResidual U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
          ∂jointLaw D U) +
        2 * ∫ a, cellBracketError
          (localGradient U ν hν (fieldCellFaceData G U a 0) P)
          (localResidual U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U -
        ∫ a, 2 * (tiledCorrectedChoiceMean G U ν hν P a 0) ^ 2 ∂jointLaw D U := by
  calc
    _ = ∫ a, (tiledPredictableBracketDensity G U ν hν P a 0 -
        2 * (tiledCorrectedChoiceMean G U ν hν P a 0) ^ 2) ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a =>
        tiledCenteredSkeletonBracketDensity_eq_raw_sub_two_mean_sq G U ν hν P a 0)
    _ = (∫ a, tiledPredictableBracketDensity G U ν hν P a 0 ∂jointLaw D U) -
        ∫ a, 2 * (tiledCorrectedChoiceMean G U ν hν P a 0) ^ 2 ∂jointLaw D U :=
      integral_sub (integrable_tiledPredictableBracketDensity_centeredSkeleton D G U ν hν P)
        (integrable_tiledCenteredSkeletonCompensation D G U ν hν P)
    _ = _ := by
      rw [integral_tiledPredictableBracketDensity_eq_residual_add_error]

end StationaryOneStep

end

end SquareIce.InfiniteVolume.StationaryCellTrial
