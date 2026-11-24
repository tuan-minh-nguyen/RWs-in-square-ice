import SquareIce.Probability.NormalizedDyadicChangingCellIntegration

/-!
# A weighted scale series for actual normalized dyadic cell moments

Wave 70 bounds the integrated fourth energy of the actual minimizing gradient
on each normalized dyadic band. This module makes the geometric size of the
canonical amplitude explicit and assembles those fixed-cell estimates into a
weighted summable series. The literal band at index `n` has scale `2^n / 2`;
its candidate-count bound gives `dyadicCellAmplitude ≤ 18 * 2^(3*n)`.

Consequently the weighted moments with weight `2^(-13*n)` are dominated by a
geometric series, without assuming a radius tail, a cell-moment series, or any
scale-smallness estimate. The unweighted moments generally have the opposite
geometric majorant. This is not the paper's `qrate`, `qhtail`, Moser
iteration, tightness, `qip`, or `MainMomentStatement`.
-/

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The exact Wave 70 integrated fourth moment at the canonical amplitude of
the literal `n`-th normalized dyadic band. -/
noncomputable def dyadicIntegratedFourthMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) : ℝ :=
  ∫ a : Environment × GridOffset U,
    Rect.fourthEnergy U (localGradient U 1 one_pos
      (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n) U a 0)
      (FullPlaneWalk.coordinateDatum i
        (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ))))
    ∂jointLaw D U

/-- The explicit weight used to beat the rigorous `2^(12*n)` fourth-power
amplitude estimate, leaving one geometric factor for summability. -/
def dyadicFourthMomentWeight (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (13 * n)

private lemma ceil_two_mul_dyadicBand_scale_sub_one_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    ⌈2 * (AEActualBandData.dyadicBand D hfinite n).scale - 1⌉₊ ≤ 2 ^ n := by
  rw [AEActualBandData.dyadicBand_scale, two_mul_dyadicScale, Nat.ceil_le]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact sub_le_self _ zero_le_one

private lemma dyadicBand_sameScaleValueBound_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound ≤
      9 * (2 : ℝ) ^ (3 * n) := by
  have hcNat := ceil_two_mul_dyadicBand_scale_sub_one_le D hfinite n
  rw [AEActualBandData.dyadicBand_scale] at hcNat
  have hc : ((⌈2 * dyadicScale n - 1⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hcNat
  have hc0 : (0 : ℝ) ≤ ((⌈2 * dyadicScale n - 1⌉₊ : ℕ) : ℝ) := by
    positivity
  have hfactor :
      ((2 * ⌈2 * dyadicScale n - 1⌉₊ + 1 : ℕ) : ℝ) ^ 2 ≤
        (3 * (2 : ℝ) ^ n) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hp3 : (2 : ℝ) ^ (3 * n) = ((2 : ℝ) ^ n) ^ 3 := by
    rw [← pow_mul]
    congr 1
    omega
  unfold AEActualBandData.sameScaleValueBound
  rw [AEActualBandData.dyadicBand_scale, abs_of_pos (dyadicScale_pos n)]
  calc
    (((2 * ⌈2 * dyadicScale n - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) * (2 * dyadicScale n) ≤
        (3 * (2 : ℝ) ^ n) ^ 2 * (2 * dyadicScale n) := by
      apply mul_le_mul_of_nonneg_right _
        (mul_nonneg (by norm_num) (dyadicScale_pos n).le)
      simpa only [Nat.cast_pow] using hfactor
    _ = 9 * ((2 : ℝ) ^ n) ^ 3 := by rw [two_mul_dyadicScale]; ring
    _ = 9 * (2 : ℝ) ^ (3 * n) := by rw [← hp3]

/-- A completely explicit amplitude bound for the actual normalized dyadic
bands. No statistical tail or normalized-height smallness is assumed. -/
theorem dyadicCellAmplitude_le_eighteen_two_pow_three_mul
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    dyadicCellAmplitude D hfinite n ≤ 18 * (2 : ℝ) ^ (3 * n) := by
  apply max_le
  · have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * n) := one_le_pow₀ (by norm_num)
    nlinarith
  · have h := dyadicBand_sameScaleValueBound_le D hfinite n
    nlinarith

/-- Nonnegativity of the literal integrated cell moment. -/
theorem dyadicIntegratedFourthMoment_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    0 ≤ dyadicIntegratedFourthMoment D hfinite U i n := by
  exact integral_nonneg fun _ => Rect.fourthEnergy_nonneg _ _

/-- The Wave 70 estimate after inserting the explicit dyadic amplitude bound. -/
theorem dyadicIntegratedFourthMoment_le_geometric
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    dyadicIntegratedFourthMoment D hfinite U i n ≤
      (50 * Rect.area U * 18 ^ 4) * (2 : ℝ) ^ (12 * n) := by
  have hA0 : 0 ≤ dyadicCellAmplitude D hfinite n :=
    zero_le_one.trans (one_le_dyadicCellAmplitude D hfinite n)
  have hA := dyadicCellAmplitude_le_eighteen_two_pow_three_mul D hfinite n
  have hpow : ((2 : ℝ) ^ (3 * n)) ^ 4 = (2 : ℝ) ^ (12 * n) := by
    rw [← pow_mul]
    congr 1
    omega
  calc
    dyadicIntegratedFourthMoment D hfinite U i n ≤
        50 * Rect.area U * (dyadicCellAmplitude D hfinite n) ^ 4 := by
      exact integral_fourthEnergy_dyadicNormalizedCellData_canonicalAmplitude
        D hfinite n U i
    _ ≤ 50 * Rect.area U * (18 * (2 : ℝ) ^ (3 * n)) ^ 4 := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (by norm_num) (Rect.area_pos U).le)
      exact pow_le_pow_left₀ hA0 hA 4
    _ = (50 * Rect.area U * 18 ^ 4) * ((2 : ℝ) ^ (3 * n)) ^ 4 := by ring
    _ = (50 * Rect.area U * 18 ^ 4) * (2 : ℝ) ^ (12 * n) := by rw [hpow]

private lemma weighted_dyadicIntegratedFourthMoment_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) (n : ℕ) :
    dyadicFourthMomentWeight n * dyadicIntegratedFourthMoment D hfinite U i n ≤
      (50 * Rect.area U * 18 ^ 4) * ((1 : ℝ) / 2) ^ n := by
  calc
    dyadicFourthMomentWeight n * dyadicIntegratedFourthMoment D hfinite U i n ≤
        dyadicFourthMomentWeight n *
          ((50 * Rect.area U * 18 ^ 4) * (2 : ℝ) ^ (12 * n)) := by
      exact mul_le_mul_of_nonneg_left
        (dyadicIntegratedFourthMoment_le_geometric D hfinite U i n)
        (by unfold dyadicFourthMomentWeight; positivity)
    _ = (50 * Rect.area U * 18 ^ 4) * ((1 : ℝ) / 2) ^ n := by
      unfold dyadicFourthMomentWeight
      rw [show 13 * n = 12 * n + n by omega, pow_add]
      have h12 : (2 : ℝ) ^ (12 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hn : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      have hhalf : ((1 : ℝ) / 2) ^ n = 1 / (2 : ℝ) ^ n := by
        simp [one_div, inv_pow]
      rw [hhalf]
      field_simp [h12, hn]

/-- A summable integrated scale series sourced directly from the literal
normalized dyadic amplitudes and the actual changing-cell minimizers. -/
theorem summable_weighted_dyadicIntegratedFourthMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) :
    Summable (fun n => dyadicFourthMomentWeight n *
      dyadicIntegratedFourthMoment D hfinite U i n) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by unfold dyadicFourthMomentWeight; positivity)
      (dyadicIntegratedFourthMoment_nonneg D hfinite U i n))
    (fun n => weighted_dyadicIntegratedFourthMoment_le D hfinite U i n)
  exact summable_geometric_two.mul_left (50 * Rect.area U * 18 ^ 4)

/-- The entire weighted scale-moment series has the explicit finite bound
`100 * |U| * 18^4`. -/
theorem tsum_weighted_dyadicIntegratedFourthMoment_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (i : Axis) :
    (∑' n, dyadicFourthMomentWeight n *
      dyadicIntegratedFourthMoment D hfinite U i n) ≤
        (50 * Rect.area U * 18 ^ 4) * 2 := by
  have hs := summable_weighted_dyadicIntegratedFourthMoment D hfinite U i
  have hg : Summable (fun n : ℕ =>
      (50 * Rect.area U * 18 ^ 4) * ((1 : ℝ) / 2) ^ n) :=
    summable_geometric_two.mul_left _
  have h := hs.tsum_le_tsum
    (fun n => weighted_dyadicIntegratedFourthMoment_le D hfinite U i n) hg
  simpa only [tsum_mul_left, tsum_geometric_two] using h

end

end SquareIce.ComponentBandBridge.ComponentNormalized
