import Mathlib.Analysis.PSeries
import SquareIce.Probability.JumpMoments.ChangingFieldStatistics

/-!
# Paper scale inputs for the changing-field fourth-jump reduction

The changing-field theorem leaves two scalar inputs explicit:
comparison of the cell and physical amplitudes, and summability of
`N² * sCell⁶ / 2ⁿ`.  This module derives those inputs from the scale relations
actually used in the paper.

The comparison is a consequence of `T * sCell / a_T² → 1`; no identification
of the cell radius with `√T` is needed.  For summability, write `A = k + 3`.
The paper's freely enlargeable radius exponent gives
`N_n² / 2ⁿ ≤ C * sCell_n^(-2A)`, while `c * (n+1) ≤ sCell_n²`.  The scalar
fourth-jump term is then bounded by a constant multiple of `(n+1)^(-k)`, which
is summable for `k ≥ 2` (that is, `A ≥ 5`).

No cutoff field, cell fourth moment, Moser estimate, DKKLM/DCHLRR input, or
square-ice invariance principle is constructed here.  In particular, the
uniform face bound used by the bounded-family corollary remains a separate,
generally stronger input; the general changing-field theorem only needs the
sharp scalar cell moments.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

noncomputable section

/-- The literal numerator/denominator ratio in `(qtnorm)`, with `sCell n`
playing the role of `bar s_n` and `sbar` the physical normalization amplitude. -/
noncomputable def paperDyadicNormalizationRatio
    (sCell : ℕ → ℝ) (sbar : ℝ → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * sCell n / physicalDyadicSpatialScale sbar n ^ 2

/-- At positive physical amplitude, the faithful ratio is exactly the ratio
of the cell amplitude to `sbar (sqrt (2^n))`. -/
theorem paperDyadicNormalizationRatio_eq
    (sCell : ℕ → ℝ) (sbar : ℝ → ℝ)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n))) (n : ℕ) :
    paperDyadicNormalizationRatio sCell sbar n =
      sCell n / sbar (Real.sqrt ((2 : ℝ) ^ n)) := by
  unfold paperDyadicNormalizationRatio
  rw [physicalDyadicSpatialScale_eq,
    qpaperNormalization_sq (by positivity : 0 ≤ (2 : ℝ) ^ n) (hsbar n).le]
  have hT : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hs : sbar (Real.sqrt ((2 : ℝ) ^ n)) ≠ 0 := (hsbar n).ne'
  field_simp

/-- The paper relation `T * bar s / a_T² → 1` supplies a single constant for
all dyadic indices in the source-to-physical amplitude comparison. -/
theorem exists_paper_amplitude_scale_comparison
    (sCell : ℕ → ℝ) (sbar : ℝ → ℝ)
    (hsCell : ∀ n, 0 ≤ sCell n)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hqtnorm : Tendsto (paperDyadicNormalizationRatio sCell sbar) atTop (𝓝 1)) :
    ∃ Cscale : ℝ, ∀ n, sCell n ^ 2 ≤
      Cscale * sbar (Real.sqrt ((2 : ℝ) ^ n)) ^ 2 := by
  have hquotient : Tendsto
      (fun n => sCell n / sbar (Real.sqrt ((2 : ℝ) ^ n))) atTop (𝓝 1) := by
    apply hqtnorm.congr'
    filter_upwards [] with n
    exact paperDyadicNormalizationRatio_eq sCell sbar hsbar n
  obtain ⟨C, hC⟩ := hquotient.bddAbove_range
  refine ⟨C ^ 2, fun n => ?_⟩
  have hratio : sCell n / sbar (Real.sqrt ((2 : ℝ) ^ n)) ≤ C :=
    hC ⟨n, rfl⟩
  have hmul : sCell n ≤ C * sbar (Real.sqrt ((2 : ℝ) ^ n)) := by
    exact (div_le_iff₀ (hsbar n)).mp hratio
  calc
    sCell n ^ 2 ≤ (C * sbar (Real.sqrt ((2 : ℝ) ^ n))) ^ 2 :=
      pow_le_pow_left₀ (hsCell n) hmul 2
    _ = C ^ 2 * sbar (Real.sqrt ((2 : ℝ) ^ n)) ^ 2 := by ring

/-- Shifted `p`-series with ordinary natural-number exponents. -/
lemma summable_one_div_nat_add_one_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ k) := by
  have h := Real.summable_one_div_nat_pow (p := k) |>.mpr (by exact_mod_cast hk)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ k) 1).2 h
  simpa [Nat.cast_add, Nat.cast_one, add_comm] using hshift

/-- The radius and amplitude estimates control each dyadic summand,
for any even power of the cell amplitude. -/
theorem paperQjumpScaleTerm_le_pseries (N sCell : ℕ → ℝ) (C radiusC : ℝ) (k p : ℕ)
    (hC : 0 ≤ C) (hradiusC : 0 < radiusC) (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, N n ^ 2 / (2 : ℝ) ^ n ≤ C * (sCell n ^ (2 * (k + p)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (n : ℕ) :
    N n ^ 2 * sCell n ^ (2 * p) / (2 : ℝ) ^ n ≤
      (C / radiusC ^ k) / ((n : ℝ) + 1) ^ k := by
  have hpow : radiusC ^ k * ((n : ℝ) + 1) ^ k ≤ sCell n ^ (2 * k) := by
    rw [← mul_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hqsize n) k
  have hden : 0 < radiusC ^ k * ((n : ℝ) + 1) ^ k := by positivity
  have hinv : (sCell n ^ (2 * k))⁻¹ ≤ (radiusC ^ k * ((n : ℝ) + 1) ^ k)⁻¹ := by
    simpa only [← one_div] using one_div_le_one_div_of_le hden hpow
  calc
    _ = (N n ^ 2 / (2 : ℝ) ^ n) * sCell n ^ (2 * p) := by rw [div_mul_eq_mul_div]
    _ ≤ (C * (sCell n ^ (2 * (k + p)))⁻¹) * sCell n ^ (2 * p) :=
      mul_le_mul_of_nonneg_right (hradius n) (pow_pos (hsCell n) _).le
    _ = C * (sCell n ^ (2 * k))⁻¹ := by
      rw [Nat.mul_add, pow_add, mul_inv, ← mul_assoc,
        inv_mul_cancel_right₀ (pow_ne_zero _ (hsCell n).ne')]
    _ ≤ C * (radiusC ^ k * ((n : ℝ) + 1) ^ k)⁻¹ := mul_le_mul_of_nonneg_left hinv hC
    _ = _ := by simp only [div_eq_mul_inv, mul_inv, mul_assoc]

theorem summable_paperQjumpScaleTerm (N sCell : ℕ → ℝ) (C radiusC : ℝ) (k p : ℕ)
    (hk : 2 ≤ k) (hC : 0 ≤ C) (hradiusC : 0 < radiusC) (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, N n ^ 2 / (2 : ℝ) ^ n ≤ C * (sCell n ^ (2 * (k + p)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (fun n => N n ^ 2 * sCell n ^ (2 * p) / (2 : ℝ) ^ n) := by
  have hp : Summable (fun n : ℕ => (C / radiusC ^ k) / ((n : ℝ) + 1) ^ k) := by
    have hbase := summable_one_div_nat_add_one_pow (k := k) (by omega)
    exact (hbase.mul_left (C / radiusC ^ k)).congr (fun n => mul_one_div _ _)
  exact hp.of_nonneg_of_le
    (fun n => div_nonneg (mul_nonneg (sq_nonneg _) (pow_pos (hsCell n) _).le) (by positivity))
    (paperQjumpScaleTerm_le_pseries N sCell C radiusC k p hC hradiusC hsCell hradius hqsize)

/-- **Paper radius/amplitude decay implies the exact scalar `qjump` series.**
The exponent is `A = k + 3`; `k ≥ 2` is precisely the sufficient range
`A ≥ 5`, so the summability check uses a quadratic majorant or
stronger. -/
theorem summable_paperQjumpScaleTerm_of_radius_decay
    (N : ℕ → ℕ) (sCell : ℕ → ℝ) (C radiusC : ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hC : 0 ≤ C) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      C * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (fun n => (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  exact summable_paperQjumpScaleTerm (fun n => (N n : ℝ)) sCell C radiusC k 3
    hk hC hradiusC hsCell hradius hqsize

/-- **Checked paper-scale package for the actual changing-field process.**
At symmetric coefficient one, the two remaining scalar scale hypotheses of the
changing-field theorem are proved from `(qtnorm)`, `(qsize)` and the radius-decay
estimate.  The sharp cell-moment estimates remain genuine model inputs; no
uniform pointwise bound on the cutoff height is imposed. -/
theorem summable_and_tsum_dyadicChangingFieldError_of_paperScaleInputs
    (D : InfiniteVolume.StationaryModel) (G : ℕ → InfiniteVolume.StationaryCellTrial.FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (sCell : ℕ → ℝ) (sbar : ℝ → ℝ) (C radiusC : ℝ) (k : ℕ) (K : ℝ)
    (hk : 2 ≤ k) (hK : 0 ≤ K) (hC : 0 ≤ C) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hsharpP : ∀ n, coordinateFourthCellMoment
      D (G n) (squareRect (N n) (hN n)) 1 one_pos 0
        (sCell n • EuclideanSpace.single 0 (1 : ℝ)) ≤
      K * (N n : ℝ) ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, coordinateFourthCellMoment
      D (G n) (squareRect (N n) (hN n)) 1 one_pos 1
        (sCell n • EuclideanSpace.single 1 (1 : ℝ)) ≤
      K * (N n : ℝ) ^ 2 * sCell n ^ 8)
    (start : InfiniteVolume.Lattice) {m : ℝ} (hm : 0 ≤ m)
    (hqtnorm : Tendsto (paperDyadicNormalizationRatio sCell sbar) atTop (𝓝 1))
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      C * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    ∃ Cscale : ℝ,
      Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError D G
        (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
        (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
        (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start
        (fun n => sbar (Real.sqrt ((2 : ℝ) ^ n))) m) ∧
      (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError D G
        (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
        (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
        (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start
        (fun n => sbar (Real.sqrt ((2 : ℝ) ^ n))) m n) ≤
        16 * m * K * Cscale *
          (∑' n, (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  obtain ⟨Cscale, hcompare⟩ := exists_paper_amplitude_scale_comparison
    sCell sbar (fun n => (hsCell n).le) hsbar hqtnorm
  have hscale := summable_paperQjumpScaleTerm_of_radius_decay
    N sCell C radiusC k hk hC hradiusC hsCell hradius hqsize
  obtain ⟨he, htotal⟩ :=
    summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_le_paperScale
      D G (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
      (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
      (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start
      (fun n => (N n : ℝ)) sCell (fun n => sbar (Real.sqrt ((2 : ℝ) ^ n)))
      (K := K) (Cscale := Cscale) (m := m) hK hm hsbar
      hsharpP hsharpQ hcompare hscale
  exact ⟨Cscale, he, htotal⟩

end
end SquareIce.FullPlaneWalk
