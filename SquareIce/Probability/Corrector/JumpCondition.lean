/-
Dyadic large-jump control for the literal tiled square-ice corrector.

This module consumes the bounded-observable estimate at the actual
`environmentMarginalTrialValue`, with no radial stop or replacement by a
cylinder observable.  For a fixed tiled cell and datum pair, both series in
`CanonicalJumpCondition` are proved from the geometric series `∑ 2⁻ⁿ`.
The conclusion is on the original canonical clock/skeleton trajectory and at
the literal paper normalization.  It is a fixed-corrector jump condition, not
an estimate for a growing-cell corrector family, a tightness theorem, or
corrector removal.
-/
import SquareIce.Probability.Stopping.CanonicalJumpCondition

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open RealizedTrajectory
open RealizedTrajectory.Canonical
open SquareIce.FixedTimePoisson

/-- The explicit uniform norm band already furnished by the two literal
finite-range tiled potentials.  This is a bound on the actual potentials,
not a radial truncation of them. -/
noncomputable def tiledTrialVectorBand
    (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2) : ℝ :=
  tiledPotentialJointBound G U ν hν P + tiledPotentialJointBound G U ν hν Q

lemma tiledTrialVectorBand_nonneg
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2) (ω : Environment) :
    0 ≤ tiledTrialVectorBand G U ν hν P Q := by
  have hP := norm_environmentMarginalTrialValue_le D G U ν hν P ω
  have hQ := norm_environmentMarginalTrialValue_le D G U ν hν Q ω
  exact add_nonneg ((norm_nonneg _).trans hP) ((norm_nonneg _).trans hQ)

lemma norm_tiledTrialVector_le_tiledTrialVectorBand
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2) (ω : Environment) :
    ‖tiledTrialVector D G U ν hν P Q ω‖ ≤
      tiledTrialVectorBand G U ν hν P Q := by
  exact norm_tiledTrialVector_le D G U ν hν P Q ω

/-- The fixed scale term in the dyadic paper normalization is literally a
constant multiple of the geometric series.  No positivity hypothesis on `s`
is needed for summability. -/
lemma summable_one_div_two_pow_mul_sq (s : ℝ) :
    Summable (fun n : ℕ => 1 / ((2 : ℝ) ^ n * s ^ 2)) := by
  apply (summable_geometric_two.mul_left (1 / s ^ 2)).congr
  intro n
  simp [one_div, inv_pow, mul_inv_rev, mul_comm]

/-- Any fixed numerator gives a summable dyadic paper-normalized series. -/
lemma summable_const_div_two_pow_mul_sq (C s : ℝ) :
    Summable (fun n : ℕ => C / ((2 : ℝ) ^ n * s ^ 2)) := by
  apply ((summable_one_div_two_pow_mul_sq s).mul_left C).congr
  intro n
  ring

/-- The fixed-band term is the preceding geometric series with numerator
`B ^ 4`. -/
lemma summable_const_fourth_div_two_pow_mul_sq (B s : ℝ) :
    Summable (fun n : ℕ => B ^ 4 / ((2 : ℝ) ^ n * s ^ 2)) :=
  summable_const_div_two_pow_mul_sq (B ^ 4) s

/-- The sum of a fixed-numerator dyadic series has an explicit closed form. -/
lemma tsum_const_div_two_pow_mul_sq (C : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (∑' n : ℕ, C / ((2 : ℝ) ^ n * s ^ 2)) = 2 * C / s ^ 2 := by
  have hterm : (fun n : ℕ => C / ((2 : ℝ) ^ n * s ^ 2)) =
      fun n : ℕ => (C / s ^ 2) * ((1 : ℝ) / 2) ^ n := by
    funext n
    field_simp [hs]
    symm
    calc
      C * 2 ^ n * (1 / 2 : ℝ) ^ n =
          C * (((1 : ℝ) / 2) ^ n * 2 ^ n) := by ring
      _ = C := by rw [← mul_pow]; norm_num
  rw [hterm, tsum_mul_left, tsum_geometric_two]
  ring

/-- The actual quenched corrected fourth-jump moment at dyadic time horizon
`2^n * m`, divided by the fourth power of the paper normalization. -/
noncomputable def tiledTrialDyadicFourthJumpMoment
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) (s m : ℝ) (n : ℕ) : ℝ :=
  fullPlaneQuenchedCorrectedFourthJumpMoment
      (tiledTrialVector D G U ν hν P Q) ω start ((2 : ℝ) ^ n * m) /
    qpaperNormalization ((2 : ℝ) ^ n) s ^ 4

lemma tiledTrialDyadicFourthJumpMoment_nonneg
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) (s m : ℝ) (n : ℕ) :
    0 ≤ tiledTrialDyadicFourthJumpMoment D G U ν hν P Q ω start s m n := by
  exact div_nonneg (integral_nonneg fun q =>
    correctedFourthJumpEnergy_nonneg (tiledTrialVector D G U ν hν P Q) ω start q)
    (by positivity)

/-- Explicit dyadic moment budget for the literal fixed tiled corrector.
The two terms are respectively the original unit jumps and the actual
corrector jumps; neither corrector nor rectangle moments are identified with
any other fourth moment. -/
theorem tiledTrialDyadicFourthJumpMoment_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) {s m : ℝ} (hs : 0 < s) (hm : 0 ≤ m)
    (n : ℕ) :
    tiledTrialDyadicFourthJumpMoment D G U ν hν P Q ω start s m n ≤
      (16 * m + 256 * m * tiledTrialVectorBand G U ν hν P Q ^ 4) /
        ((2 : ℝ) ^ n * s ^ 2) := by
  have hT : 0 ≤ (2 : ℝ) ^ n := (pow_pos (by norm_num : (0 : ℝ) < 2) n).le
  unfold tiledTrialDyadicFourthJumpMoment
  calc
    fullPlaneQuenchedCorrectedFourthJumpMoment
        (tiledTrialVector D G U ν hν P Q) ω start ((2 : ℝ) ^ n * m) /
        qpaperNormalization ((2 : ℝ) ^ n) s ^ 4 ≤
      (16 * TorusWalk.timeCut ((2 : ℝ) ^ n * m) +
        256 * tiledTrialVectorBand G U ν hν P Q ^ 4 *
          TorusWalk.timeCut ((2 : ℝ) ^ n * m)) /
        qpaperNormalization ((2 : ℝ) ^ n) s ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [tiledTrialVectorBand] using
        fullPlaneQuenchedTiledTrialCorrectedFourthJumpMoment_le
          D G U ν hν P Q ω start ((2 : ℝ) ^ n * m)
    _ = (16 * m + 256 * m * tiledTrialVectorBand G U ν hν P Q ^ 4) /
        ((2 : ℝ) ^ n * s ^ 2) := by
      rw [TorusWalk.timeCut_of_nonneg (mul_nonneg hT hm),
        qpaperNormalization_pow_four hT hs.le]
      field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n), ne_of_gt hs]

lemma summable_tiledTrialDyadicFourthJumpMoment
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) {s m : ℝ} (hs : 0 < s) (hm : 0 ≤ m) :
    Summable (tiledTrialDyadicFourthJumpMoment D G U ν hν P Q ω start s m) := by
  apply (summable_const_div_two_pow_mul_sq
    (16 * m + 256 * m * tiledTrialVectorBand G U ν hν P Q ^ 4) s).of_nonneg_of_le
  · intro n
    exact tiledTrialDyadicFourthJumpMoment_nonneg D G U ν hν P Q ω start s m n
  · intro n
    exact tiledTrialDyadicFourthJumpMoment_le D G U ν hν P Q ω start hs hm n

/-- The total dyadic quenched fourth-jump budget has the explicit upper bound
`2 * (16*m + 256*m*B^4) / s^2`. -/
theorem tsum_tiledTrialDyadicFourthJumpMoment_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) {s m : ℝ} (hs : 0 < s) (hm : 0 ≤ m) :
    (∑' n, tiledTrialDyadicFourthJumpMoment D G U ν hν P Q ω start s m n) ≤
      2 * (16 * m + 256 * m * tiledTrialVectorBand G U ν hν P Q ^ 4) / s ^ 2 := by
  calc
    (∑' n, tiledTrialDyadicFourthJumpMoment D G U ν hν P Q ω start s m n) ≤
        ∑' n : ℕ, (16 * m + 256 * m * tiledTrialVectorBand G U ν hν P Q ^ 4) /
          ((2 : ℝ) ^ n * s ^ 2) :=
      (summable_tiledTrialDyadicFourthJumpMoment D G U ν hν P Q ω start hs hm).tsum_le_tsum
        (fun n => tiledTrialDyadicFourthJumpMoment_le D G U ν hν P Q ω start hs hm n)
        (summable_const_div_two_pow_mul_sq _ s)
    _ = 2 * (16 * m + 256 * m * tiledTrialVectorBand G U ν hν P Q ^ 4) / s ^ 2 :=
      tsum_const_div_two_pow_mul_sq _ hs.ne'

/-- **Dyadic jump condition for the actual fixed tiled corrector.**
The corrected skeleton uses the literal real parts of the offset-marginal
zero-boundary tiled potentials.  There is no abstract bounded-family or
series parameter left in this statement: both series are proved above. -/
theorem ae_eventually_normalized_tiledTrialCorrectedSkeletonJump_dyadic
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) (s : ℝ) (hs : 0 < s) {m : ℝ}
    (hm : 0 ≤ m) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range (realCount z.1 ((2 : ℝ) ^ n * m)),
        ‖correctedSkeletonJump (tiledTrialVector D G U ν hν P Q)
            ω start z.2 k‖ / qpaperNormalization ((2 : ℝ) ^ n) s < ε := by
  let B := tiledTrialVectorBand G U ν hν P Q
  have hB : 0 ≤ B := tiledTrialVectorBand_nonneg D G U ν hν P Q ω
  have hbound : ∀ η, ‖tiledTrialVector D G U ν hν P Q η‖ ≤ B := fun η =>
    norm_tiledTrialVector_le_tiledTrialVectorBand D G U ν hν P Q η
  exact ae_eventually_normalized_correctedSkeletonJump_qpaper_dyadic_of_bounded
    (fun _ => tiledTrialVector D G U ν hν P Q) (fun _ => B)
    (fun _ => measurable_tiledTrialVector D G U ν hν P Q)
    (fun _ => hB) (fun _ => hbound) ω start (fun _ => s) hm (fun _ => hs)
    (by simpa using summable_one_div_two_pow_mul_sq s)
    (by simpa using summable_const_fourth_div_two_pow_mul_sq B s)

end
end SquareIce.FullPlaneWalk
