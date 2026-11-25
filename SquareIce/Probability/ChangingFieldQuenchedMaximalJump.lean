/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldMaximalJumpBudget

/-!
# Quenched pathwise transfer of changing-field maximal-jump budgets

The annealed expected maximal normalized squared jumps are summable under the
sharp changing-cell hypotheses of `ChangingFieldMaximalJumpBudget`. Tonelli is
used twice. First, the quenched expectations are summable on one common
full-probability environment event. Second, on each such environment the
actual maximal normalized squared jumps are summable on one common event for
that environment's canonical quenched path law.

Every corrector, cell, coefficient field, datum, dyadic time and physical
spatial normalization remains index-dependent. The conclusion also retains
all shifted tails simultaneously. It does not discharge the sharp cell,
scale or radius hypotheses, and it is not a tightness, bracket, response or
QIP theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk.ChangingFieldMaximalJump

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open RealizedTrajectory RealizedTrajectory.Canonical
open CorrectedMaximalSquaredJump
open QuenchedChangingField
open QuenchedJ1

noncomputable section

/-- **General two-stage Tonelli transfer for changing correctors.**  The
corrector and its certified bound, clock horizon and normalization may all vary
with `n`.  Summability of the actual annealed expected maximal normalized
squared jumps yields all shifted quenched-expectation tails on one environment
event, and all shifted pathwise tails together with pathwise convergence to
zero on one event for that environment's own quenched law. -/
theorem ae_quenchedMaxSquaredJump_summable_and_tendsto_of_annealed
    (D : StationaryModel) (V : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hV : ∀ n, Measurable (V n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖V n ω‖ ≤ B n) (start : Lattice) (t a : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ t n)
    (hsum : Summable (fun n => annealedNormalizedMaxSquaredJump
      D (V n) start (t n) (a n))) :
    ∀ᵐ ω ∂D.π,
      (∀ j : ℕ, Summable (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
        (V (n + j)) ω start (t (n + j)) (a (n + j)) z
        ∂independentQuenchedLaw ω start)) ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start,
        (∀ j : ℕ, Summable (fun n => canonicalNormalizedMaxSquaredJump
          (V (n + j)) ω start (t (n + j)) (a (n + j)) z)) ∧
        Tendsto (fun n => canonicalNormalizedMaxSquaredJump
          (V n) ω start (t n) (a n) z) atTop (𝓝 0)) := by
  let J : ℕ → Environment → (RateTwoClockSpace × (ℕ → Choice)) → ℝ := fun n ω z =>
    canonicalNormalizedMaxSquaredJump (V n) ω start (t n) (a n) z
  have hJint (n : ℕ) (ω : Environment) :
      Integrable (J n ω) (independentQuenchedLaw ω start) := by
    exact (integral_canonicalNormalizedMaxSquaredJump_le_sqrt
      (hV n) ω start (t n) (a n) (hT n)
      (integrable_correctorFourthJumpEnergy_of_bounded
        (hV n) (hB n) (hbound n) ω start (t n))).1
  have houter : ∀ᵐ ω ∂D.π, Summable (fun n => ∫ z, J n ω z
      ∂independentQuenchedLaw ω start) := by
    apply ae_summable_of_summable_integral_of_nonneg
    · intro n
      exact (integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
        D (hV n) (hB n) (hbound n) start (t n) (a n) (hT n)).1
    · intro n ω
      exact integral_nonneg fun z => canonicalNormalizedMaxSquaredJump_nonneg
        (V n) ω start (t n) (a n) z
    · exact hsum
  filter_upwards [houter] with ω hω
  refine ⟨fun j => (summable_nat_add_iff j).2 hω, ?_⟩
  have hpath : ∀ᵐ z ∂independentQuenchedLaw ω start, Summable (fun n => J n ω z) := by
    apply ae_summable_of_summable_integral_of_nonneg
    · intro n
      exact hJint n ω
    · intro n z
      exact canonicalNormalizedMaxSquaredJump_nonneg (V n) ω start (t n) (a n) z
    · exact hω
  filter_upwards [hpath] with z hz
  exact ⟨fun j => (summable_nat_add_iff j).2 hz, hz.tendsto_atTop_zero⟩

/-- The literal quenched expectation of the maximal normalized squared jump at
one changing-field index. The corrector, clock horizon and physical scale are
exactly those in the annealed Wave 85 statistic. -/
noncomputable def dyadicChangingFieldQuenchedMaxSquaredJumpExpectation
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (ω : Environment) (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) : ℝ :=
  ∫ z, canonicalNormalizedMaxSquaredJump
    (tiledTrialVector D (G n) (U n) (ν n) (hν n)
      (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
    ω start ((2 : ℝ) ^ n * m) (qpaperNormalization ((2 : ℝ) ^ n) (s n)) z
    ∂independentQuenchedLaw ω start

lemma dyadicChangingFieldQuenchedMaxSquaredJumpExpectation_nonneg
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (ω : Environment) (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    0 ≤ dyadicChangingFieldQuenchedMaxSquaredJumpExpectation
      D G U ν hν qP qQ ω start s m n := by
  exact integral_nonneg fun z => canonicalNormalizedMaxSquaredJump_nonneg
    _ _ _ _ _ z

/-- Environment integration exactly recovers the Wave 85 annealed maximal
squared-jump statistic. -/
theorem integral_dyadicChangingFieldQuenchedMaxSquaredJumpExpectation
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    (∫ ω, dyadicChangingFieldQuenchedMaxSquaredJumpExpectation
      D G U ν hν qP qQ ω start s m n ∂D.π) =
    dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m n := by
  rfl

/-- **Two-stage annealed-to-quenched maximal-jump transfer.** Summability of
the actual annealed expected maximal normalized squared jumps gives one common
almost-every environment event on which every shifted quenched-expectation tail
is summable. For each environment on that event, one common quenched-path
event makes every shifted tail of the actual maximal normalized squared jumps
summable and makes the unshifted sequence tend to zero.

This is a pathwise consequence of changing-field moments, not a conclusion for
a fixed corrector or a pathwise tail inferred from a single fixed-field moment.
-/
theorem ae_dyadicChangingFieldQuenchedMaxSquaredJump_of_annealed
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hsum : Summable (dyadicChangingFieldAnnealedMaxSquaredJumpError
      D G U ν hν qP qQ start s m)) :
    ∀ᵐ ω ∂D.π,
      (∀ j : ℕ, Summable (fun n =>
        dyadicChangingFieldQuenchedMaxSquaredJumpExpectation
          D G U ν hν qP qQ ω start s m (n + j))) ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start,
        (∀ j : ℕ, Summable (fun n => canonicalNormalizedMaxSquaredJump
          (tiledTrialVector D (G (n + j)) (U (n + j)) (ν (n + j)) (hν (n + j))
            (coordinateDatum 0 (qP (n + j))) (coordinateDatum 1 (qQ (n + j))))
          ω start ((2 : ℝ) ^ (n + j) * m)
          (qpaperNormalization ((2 : ℝ) ^ (n + j)) (s (n + j))) z)) ∧
        Tendsto (fun n => canonicalNormalizedMaxSquaredJump
          (tiledTrialVector D (G n) (U n) (ν n) (hν n)
            (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
          ω start ((2 : ℝ) ^ n * m)
          (qpaperNormalization ((2 : ℝ) ^ n) (s n)) z) atTop (𝓝 0)) := by
  let _ : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  let V : ℕ → Environment → WithLp 2 (ℝ × ℝ) := fun n =>
    tiledTrialVector D (G n) (U n) (ν n) (hν n)
      (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n))
  let B : ℕ → ℝ := fun n => tiledTrialVectorBand (G n) (U n) (ν n) (hν n)
    (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n))
  let J : ℕ → Environment → (RateTwoClockSpace × (ℕ → Choice)) → ℝ := fun n ω z =>
    canonicalNormalizedMaxSquaredJump (V n) ω start ((2 : ℝ) ^ n * m)
      (qpaperNormalization ((2 : ℝ) ^ n) (s n)) z
  have hV : ∀ n, Measurable (V n) := fun n =>
    measurable_tiledTrialVector D (G n) (U n) (ν n) (hν n) _ _
  have hB : ∀ n, 0 ≤ B n := fun n =>
    tiledTrialVectorBand_nonneg D (G n) (U n) (ν n) (hν n) _ _
      (Classical.choice inferInstance)
  have hbound : ∀ n ω, ‖V n ω‖ ≤ B n := fun n ω =>
    norm_tiledTrialVector_le_tiledTrialVectorBand
      D (G n) (U n) (ν n) (hν n) _ _ ω
  have hJint (n : ℕ) (ω : Environment) :
      Integrable (J n ω) (independentQuenchedLaw ω start) := by
    exact (integral_canonicalNormalizedMaxSquaredJump_le_sqrt
      (hV n) ω start ((2 : ℝ) ^ n * m)
      (qpaperNormalization ((2 : ℝ) ^ n) (s n))
      (mul_nonneg (pow_nonneg (by norm_num) n) hm)
      (integrable_correctorFourthJumpEnergy_of_bounded
        (hV n) (hB n) (hbound n) ω start ((2 : ℝ) ^ n * m))).1
  have houter : ∀ᵐ ω ∂D.π,
      Summable (dyadicChangingFieldQuenchedMaxSquaredJumpExpectation
        D G U ν hν qP qQ ω start s m) := by
    apply ae_summable_of_summable_integral_of_nonneg
    · intro n
      exact (integrable_and_dyadicChangingFieldAnnealedMaxSquaredJumpError_le_sqrt
        D G U ν hν qP qQ start s hm n).1
    · intro n ω
      exact dyadicChangingFieldQuenchedMaxSquaredJumpExpectation_nonneg
        D G U ν hν qP qQ ω start s m n
    · simpa only [integral_dyadicChangingFieldQuenchedMaxSquaredJumpExpectation] using hsum
  filter_upwards [houter] with ω hω
  refine ⟨fun j => (summable_nat_add_iff j).2 hω, ?_⟩
  have hpath : ∀ᵐ z ∂independentQuenchedLaw ω start, Summable (fun n => J n ω z) := by
    apply ae_summable_of_summable_integral_of_nonneg
    · intro n
      exact hJint n ω
    · intro n z
      exact canonicalNormalizedMaxSquaredJump_nonneg (V n) ω start _ _ z
    · change Summable (dyadicChangingFieldQuenchedMaxSquaredJumpExpectation
        D G U ν hν qP qQ ω start s m)
      exact hω
  filter_upwards [hpath] with z hz
  refine ⟨fun j => ?_, hz.tendsto_atTop_zero⟩
  exact (summable_nat_add_iff j).2 hz

/-- The same quenched summability and pathwise-vanishing conclusion under the
exact sharp coordinate cell-moment, scale-comparison, radius and amplitude
hypotheses of the Wave 85 Basel budget. No statistical premise is discharged. -/
theorem ae_dyadicChangingFieldQuenchedMaxSquaredJump_of_cellMoments
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (N sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (r : ℕ) (hr : 2 ≤ r) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (2 * r + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    ∀ᵐ ω ∂D.π,
      (∀ j : ℕ, Summable (fun n =>
        dyadicChangingFieldQuenchedMaxSquaredJumpExpectation
          D G U ν hν qP qQ ω start s m (n + j))) ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start,
        (∀ j : ℕ, Summable (fun n => canonicalNormalizedMaxSquaredJump
          (tiledTrialVector D (G (n + j)) (U (n + j)) (ν (n + j)) (hν (n + j))
            (coordinateDatum 0 (qP (n + j))) (coordinateDatum 1 (qQ (n + j))))
          ω start ((2 : ℝ) ^ (n + j) * m)
          (qpaperNormalization ((2 : ℝ) ^ (n + j)) (s (n + j))) z)) ∧
        Tendsto (fun n => canonicalNormalizedMaxSquaredJump
          (tiledTrialVector D (G n) (U n) (ν n) (hν n)
            (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
          ω start ((2 : ℝ) ^ n * m)
          (qpaperNormalization ((2 : ℝ) ^ n) (s n)) z) atTop (𝓝 0)) := by
  apply ae_dyadicChangingFieldQuenchedMaxSquaredJump_of_annealed
    D G U ν hν qP qQ start s hm
  exact (summable_and_tsum_dyadicChangingFieldAnnealedMaxSquaredJumpError_le_pi_sq
    D G U ν hν qP qQ start N sCell s r hr hK hm hCradius hradiusC
    hsCell hs hsharpP hsharpQ hcompare hradius hqsize).1

end

end SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
