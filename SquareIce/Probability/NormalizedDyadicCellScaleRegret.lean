/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.NormalizedDyadicCellScaleSeries

/-!
# Adjacent-scale regret for actual normalized dyadic cell minimizers

Wave 71 bounds the fourth energy of the literal minimizing gradient on each
normalized dyadic band. This module compares successive bands after dividing
each fourth energy by the fourth power of its own canonical source amplitude.
The resulting scalar random variables lie in the explicit interval
`[0, 50 * Rect.area U]`.

The adjacent-scale regret is the absolute difference of these two normalized
fourth energies. Its genuine second moment under the actual independent
environment/grid-offset law is therefore finite and bounded by
`(50 * Rect.area U)^2`. With the explicit weight `2^(-n)`, all shifted regret
series are summable, with the tail bound
`2 * (50 * Rect.area U)^2 * 2^(-N)`.

This is an adjacent-scale fourth-energy variation bound, not minimizer
transport between cells and not an unweighted paper-normalized cell-moment
series. The weights cause the tail estimate; no vanishing of an individual
regret, changing-cell rate, Moser estimate, qrate, qhtail, tightness, QIP, or
MainMomentStatement is asserted. The almost-sure component-finiteness premise
used to construct the literal dyadic bands remains unchanged.
-/

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance scaleRegretNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance scaleRegretNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance scaleRegretOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance scaleRegretJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure (jointLaw D U) := by
  unfold jointLaw
  infer_instance

private noncomputable def canonicalDyadicFourthEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) : ℝ :=
  Rect.fourthEnergy U (localGradient U 1 one_pos
    (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n) U a 0)
    (FullPlaneWalk.coordinateDatum i
      (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ))))

/-- Fourth energy of the actual `n`-th dyadic-cell minimizer, normalized by
its own canonical source amplitude `A_n^4`. -/
noncomputable def dyadicAmplitudeNormalizedFourthEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) : ℝ :=
  canonicalDyadicFourthEnergy D hfinite U i n a /
    (dyadicCellAmplitude D hfinite n) ^ 4

/-- Absolute adjacent-scale variation of the amplitude-normalized fourth
energy, evaluated on the same environment and grid offset. -/
noncomputable def dyadicScaleRegret
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) : ℝ :=
  |dyadicAmplitudeNormalizedFourthEnergy D hfinite U i n a -
    dyadicAmplitudeNormalizedFourthEnergy D hfinite U i (n + 1) a|

/-- The exact second moment of the adjacent-scale regret under the literal
independent stationary-environment/uniform-grid-offset law. -/
noncomputable def dyadicScaleRegretSecondMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) : ℝ :=
  ∫ a : Environment × GridOffset U,
    (dyadicScaleRegret D hfinite U i n a) ^ 2 ∂jointLaw D U

/-- The explicit geometric weight used for the regret scale series. -/
def dyadicScaleRegretWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private lemma canonicalDyadicFourthEnergy_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) :
    0 ≤ canonicalDyadicFourthEnergy D hfinite U i n a := by
  exact Rect.fourthEnergy_nonneg _ _

private lemma canonicalDyadicFourthEnergy_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) :
    canonicalDyadicFourthEnergy D hfinite U i n a ≤
      50 * Rect.area U * (dyadicCellAmplitude D hfinite n) ^ 4 := by
  exact fourthEnergy_dyadicNormalizedCellData_canonicalAmplitude
    D hfinite n U a i

private lemma dyadicCellAmplitude_pow_four_pos
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    0 < (dyadicCellAmplitude D hfinite n) ^ 4 := by
  have hA : 0 < dyadicCellAmplitude D hfinite n :=
    zero_lt_one.trans_le (one_le_dyadicCellAmplitude D hfinite n)
  positivity

/-- The normalized fourth energy is nonnegative. -/
theorem dyadicAmplitudeNormalizedFourthEnergy_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) :
    0 ≤ dyadicAmplitudeNormalizedFourthEnergy D hfinite U i n a := by
  exact div_nonneg (canonicalDyadicFourthEnergy_nonneg D hfinite U i n a)
    (dyadicCellAmplitude_pow_four_pos D hfinite n).le

/-- The native fixed-cell fourth-energy estimate gives the uniform normalized
bound `50 * |U|`, with no statistical amplitude-growth hypothesis. -/
theorem dyadicAmplitudeNormalizedFourthEnergy_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) :
    dyadicAmplitudeNormalizedFourthEnergy D hfinite U i n a ≤
      50 * Rect.area U := by
  unfold dyadicAmplitudeNormalizedFourthEnergy
  rw [div_le_iff₀ (dyadicCellAmplitude_pow_four_pos D hfinite n)]
  exact canonicalDyadicFourthEnergy_le D hfinite U i n a

private lemma measurable_dyadicAmplitudeNormalizedFourthEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    Measurable (fun a : Environment × GridOffset U =>
      dyadicAmplitudeNormalizedFourthEnergy D hfinite U i n a) := by
  exact (measurable_fourthEnergy_boundedCovariantCellData_at_one
    (dyadicNormalizedFaceField D hfinite n) U
      (FullPlaneWalk.coordinateDatum i
        (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ)))).div_const _

private lemma measurable_dyadicScaleRegret
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    Measurable (fun a : Environment × GridOffset U =>
      dyadicScaleRegret D hfinite U i n a) := by
  exact ((measurable_dyadicAmplitudeNormalizedFourthEnergy D hfinite U i n).sub
    (measurable_dyadicAmplitudeNormalizedFourthEnergy D hfinite U i (n + 1))).abs

/-- Both normalized energies lie in one nonnegative interval, so their
adjacent-scale absolute difference has the same explicit upper bound. -/
theorem dyadicScaleRegret_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) :
    dyadicScaleRegret D hfinite U i n a ≤ 50 * Rect.area U := by
  have h0 := dyadicAmplitudeNormalizedFourthEnergy_nonneg D hfinite U i n a
  have h1 := dyadicAmplitudeNormalizedFourthEnergy_nonneg D hfinite U i (n + 1) a
  have h0top := dyadicAmplitudeNormalizedFourthEnergy_le D hfinite U i n a
  have h1top := dyadicAmplitudeNormalizedFourthEnergy_le D hfinite U i (n + 1) a
  unfold dyadicScaleRegret
  rw [abs_le]
  constructor <;> linarith

private lemma integrable_dyadicScaleRegret_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    Integrable (fun a : Environment × GridOffset U =>
      (dyadicScaleRegret D hfinite U i n a) ^ 2) (jointLaw D U) := by
  apply Integrable.of_bound
    ((measurable_dyadicScaleRegret D hfinite U i n).pow_const 2).aestronglyMeasurable
    ((50 * Rect.area U) ^ 2)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (dyadicScaleRegret_le D hfinite U i n a) 2

/-- The actual adjacent-scale regret has a finite second moment bounded by
`(50 * |U|)^2`. -/
theorem dyadicScaleRegretSecondMoment_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    dyadicScaleRegretSecondMoment D hfinite U i n ≤
      (50 * Rect.area U) ^ 2 := by
  unfold dyadicScaleRegretSecondMoment
  calc
    (∫ a : Environment × GridOffset U,
      (dyadicScaleRegret D hfinite U i n a) ^ 2 ∂jointLaw D U) ≤
        ∫ _ : Environment × GridOffset U, (50 * Rect.area U) ^ 2 ∂jointLaw D U := by
      apply integral_mono (integrable_dyadicScaleRegret_sq D hfinite U i n)
        (integrable_const _)
      intro a
      exact pow_le_pow_left₀ (abs_nonneg _)
        (dyadicScaleRegret_le D hfinite U i n a) 2
    _ = (50 * Rect.area U) ^ 2 := by simp

private lemma dyadicScaleRegretSecondMoment_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    0 ≤ dyadicScaleRegretSecondMoment D hfinite U i n := by
  exact integral_nonneg fun a => sq_nonneg _

private lemma weighted_dyadicScaleRegretSecondMoment_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    dyadicScaleRegretWeight n * dyadicScaleRegretSecondMoment D hfinite U i n ≤
      (50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight n := by
  have h := mul_le_mul_of_nonneg_left
    (dyadicScaleRegretSecondMoment_le D hfinite U i n)
    (show 0 ≤ dyadicScaleRegretWeight n by unfold dyadicScaleRegretWeight; positivity)
  nlinarith

/-- The weighted second moments of adjacent-scale regret form a summable
series. The normalized cell data and the weight are both explicit. -/
theorem summable_weighted_dyadicScaleRegretSecondMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) :
    Summable (fun n => dyadicScaleRegretWeight n *
      dyadicScaleRegretSecondMoment D hfinite U i n) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg
      (show 0 ≤ dyadicScaleRegretWeight n by unfold dyadicScaleRegretWeight; positivity)
      (dyadicScaleRegretSecondMoment_nonneg D hfinite U i n))
    (fun n => weighted_dyadicScaleRegretSecondMoment_le D hfinite U i n)
  exact summable_geometric_two.mul_left ((50 * Rect.area U) ^ 2)

/-- The complete weighted adjacent-scale regret budget is at most
`2 * (50 * |U|)^2`. -/
theorem tsum_weighted_dyadicScaleRegretSecondMoment_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) :
    (∑' n, dyadicScaleRegretWeight n *
      dyadicScaleRegretSecondMoment D hfinite U i n) ≤
        2 * (50 * Rect.area U) ^ 2 := by
  have hs := summable_weighted_dyadicScaleRegretSecondMoment D hfinite U i
  have hg : Summable (fun n : ℕ =>
      (50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight n) :=
    summable_geometric_two.mul_left _
  have h := hs.tsum_le_tsum
    (fun n => weighted_dyadicScaleRegretSecondMoment_le D hfinite U i n) hg
  calc
    (∑' n, dyadicScaleRegretWeight n *
      dyadicScaleRegretSecondMoment D hfinite U i n) ≤
        ∑' n, (50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight n := h
    _ = (50 * Rect.area U) ^ 2 * 2 := by
      rw [tsum_mul_left]
      change (50 * Rect.area U) ^ 2 * (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = _
      rw [tsum_geometric_two]
    _ = 2 * (50 * Rect.area U) ^ 2 := by ring

private lemma weighted_dyadicScaleRegretSecondMoment_shift_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (N k : ℕ) :
    dyadicScaleRegretWeight (N + k) *
      dyadicScaleRegretSecondMoment D hfinite U i (N + k) ≤
        ((50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N) *
          dyadicScaleRegretWeight k := by
  calc
    dyadicScaleRegretWeight (N + k) *
        dyadicScaleRegretSecondMoment D hfinite U i (N + k) ≤
      (50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight (N + k) :=
        weighted_dyadicScaleRegretSecondMoment_le D hfinite U i (N + k)
    _ = ((50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N) *
        dyadicScaleRegretWeight k := by
      simp only [dyadicScaleRegretWeight, pow_add]
      ring

private lemma summable_weighted_dyadicScaleRegretSecondMoment_shift
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (N : ℕ) :
    Summable (fun k => dyadicScaleRegretWeight (N + k) *
      dyadicScaleRegretSecondMoment D hfinite U i (N + k)) := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg
      (show 0 ≤ dyadicScaleRegretWeight (N + k) by
        unfold dyadicScaleRegretWeight; positivity)
      (dyadicScaleRegretSecondMoment_nonneg D hfinite U i (N + k)))
    (fun k => weighted_dyadicScaleRegretSecondMoment_shift_le D hfinite U i N k)
  exact summable_geometric_two.mul_left
    ((50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N)

/-- **Shifted scale-regret tail.** After any finite initial window `N`, the
weighted second-moment series beginning at `N` has the exact geometric decay
bound `2 * (50 * |U|)^2 * 2^(-N)`. -/
theorem tsum_weighted_dyadicScaleRegretSecondMoment_tail_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (N : ℕ) :
    (∑' k, dyadicScaleRegretWeight (N + k) *
      dyadicScaleRegretSecondMoment D hfinite U i (N + k)) ≤
        2 * (50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N := by
  have hs := summable_weighted_dyadicScaleRegretSecondMoment_shift D hfinite U i N
  have hg : Summable (fun k : ℕ =>
      ((50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N) *
        dyadicScaleRegretWeight k) := summable_geometric_two.mul_left _
  have h := hs.tsum_le_tsum
    (fun k => weighted_dyadicScaleRegretSecondMoment_shift_le D hfinite U i N k) hg
  calc
    (∑' k, dyadicScaleRegretWeight (N + k) *
      dyadicScaleRegretSecondMoment D hfinite U i (N + k)) ≤
        ∑' k, ((50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N) *
          dyadicScaleRegretWeight k := h
    _ = ((50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N) * 2 := by
      rw [tsum_mul_left]
      change ((50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N) *
        (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = _
      rw [tsum_geometric_two]
    _ = 2 * (50 * Rect.area U) ^ 2 * dyadicScaleRegretWeight N := by ring

end

end SquareIce.ComponentBandBridge.ComponentNormalized
