/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQjumpQuantitativeBudget

/-!
# Quantitative sextic fourth-jump tails and the radius threshold

This file exports the sextic counterpart of the explicit quartic tail budget.
The cell-moment hypothesis is the older native `K*r²*sCell⁸` estimate, so the
scale term is exactly `r²*sCell⁶/2^n`.  Paper radius decay with exponent
`2*(k+3)` and linearly growing squared amplitude gives a shifted p-series
majorant and a Basel bound for every tail.  The same bound applies to the
literal changing-field annealed corrected fourth-jump errors.

The final definitions give a saturated scale pair at `k=1`.  Its sextic scale
term is exactly `1/(n+1)`, hence is not summable.  This is a counterexample to
dropping the hypothesis `2 ≤ k` in the real-valued scale mechanism, not a
square-cell, square-ice-law, quenched-path or tightness counterexample.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- At the native sextic normalization, radius decay and amplitude growth
give a pointwise shifted p-series bound.  No cell-moment substitution is made
in this scale-only statement. -/
theorem paperQjumpSexticScaleTerm_le_pseries
    (N : ℕ → ℝ) (sCell : ℕ → ℝ) (Cradius radiusC : ℝ) (k : ℕ)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (n : ℕ) :
    N n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n ≤
      (Cradius / radiusC ^ k) / ((n + 1 : ℕ) : ℝ) ^ k := by
  have hs : sCell n ≠ 0 := (hsCell n).ne'
  have hfirst : N n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * k))⁻¹ := by
    calc
      N n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n =
          (N n ^ 2 / (2 : ℝ) ^ n) * sCell n ^ 6 := by ring
      _ ≤ (Cradius * (sCell n ^ (2 * (k + 3)))⁻¹) * sCell n ^ 6 :=
        mul_le_mul_of_nonneg_right (hradius n) (by positivity)
      _ = Cradius * (sCell n ^ (2 * k))⁻¹ := by
        have hexp : 2 * (k + 3) = 2 * k + 6 := by ring
        rw [hexp, pow_add]
        field_simp
  have hpow : radiusC ^ k * ((n : ℝ) + 1) ^ k ≤ sCell n ^ (2 * k) := by
    calc
      radiusC ^ k * ((n : ℝ) + 1) ^ k =
          (radiusC * ((n : ℝ) + 1)) ^ k := by rw [mul_pow]
      _ ≤ (sCell n ^ 2) ^ k :=
        pow_le_pow_left₀ (by positivity) (hqsize n) k
      _ = sCell n ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hden : 0 < radiusC ^ k * ((n : ℝ) + 1) ^ k := by positivity
  have hinv : (sCell n ^ (2 * k))⁻¹ ≤
      (radiusC ^ k * ((n : ℝ) + 1) ^ k)⁻¹ := by
    simpa only [← one_div] using one_div_le_one_div_of_le hden hpow
  calc
    N n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n ≤
        Cradius * (sCell n ^ (2 * k))⁻¹ := hfirst
    _ ≤ Cradius * (radiusC ^ k * ((n : ℝ) + 1) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv hCradius
    _ = (Cradius / radiusC ^ k) / ((n + 1 : ℕ) : ℝ) ^ k := by
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp

/-- **Quantitative sextic scale tail.**  The dyadic denominator stays at
`2^(n+j)` and the subtracted finite Basel sum retains exactly the consumed
part of the majorant. -/
theorem summable_and_tsum_paperQjumpSexticScaleTerm_tail_le
    (N : ℕ → ℝ) (sCell : ℕ → ℝ) (Cradius radiusC : ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (j : ℕ) :
    Summable (fun n : ℕ => N (n + j) ^ 2 * sCell (n + j) ^ 6 /
      (2 : ℝ) ^ (n + j)) ∧
    (∑' n : ℕ, N (n + j) ^ 2 * sCell (n + j) ^ 6 /
      (2 : ℝ) ^ (n + j)) ≤
        (Cradius / radiusC ^ k) * paperQjumpQuarticTailBudget j := by
  let K : ℝ := Cradius / radiusC ^ k
  let q : ℕ → ℝ := fun n => K / ((n + j + 1 : ℕ) : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hqSummable : Summable q := by
    have h := (summable_nat_add_iff
      (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (j + 1)).2
      hasSum_zeta_two.summable |>.mul_left K
    apply h.congr
    intro n
    simp only [q, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring_nf
  have hpoint (n : ℕ) : N (n + j) ^ 2 * sCell (n + j) ^ 6 /
      (2 : ℝ) ^ (n + j) ≤ q n := by
    calc
      _ ≤ K / ((n + j + 1 : ℕ) : ℝ) ^ k := by
        simpa only [K] using paperQjumpSexticScaleTerm_le_pseries
          N sCell Cradius radiusC k hCradius hradiusC hsCell hradius hqsize (n + j)
      _ ≤ K / ((n + j + 1 : ℕ) : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_left hK (by positivity)
        exact pow_le_pow_right₀ (by
          have : (1 : ℕ) ≤ n + j + 1 := by omega
          exact_mod_cast this) hk
      _ = q n := rfl
  have hscale : Summable (fun n : ℕ => N (n + j) ^ 2 * sCell (n + j) ^ 6 /
      (2 : ℝ) ^ (n + j)) :=
    hqSummable.of_nonneg_of_le (fun n => by positivity) hpoint
  have htail : (∑' n : ℕ, (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2) =
      paperQjumpQuarticTailBudget j := by
    have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add (j + 1)
    rw [hasSum_zeta_two.tsum_eq, Finset.sum_range_succ'] at h
    have hsum : (∑ i ∈ Finset.range j,
          (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) +
        (∑' n : ℕ, (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2) =
          Real.pi ^ 2 / 6 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
    unfold paperQjumpQuarticTailBudget
    linarith
  refine ⟨hscale, ?_⟩
  calc
    (∑' n : ℕ, N (n + j) ^ 2 * sCell (n + j) ^ 6 /
      (2 : ℝ) ^ (n + j)) ≤ ∑' n, q n := hscale.tsum_le_tsum hpoint hqSummable
    _ = K * ∑' n : ℕ, (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp [q, div_eq_mul_inv]
    _ = K * paperQjumpQuarticTailBudget j := by rw [htail]
    _ = (Cradius / radiusC ^ k) * paperQjumpQuarticTailBudget j := rfl

/-- Pointwise bound for the actual changing-field corrected fourth-jump
error at the original `r²*sCell⁶/2^n` normalization. -/
theorem dyadicChangingFieldError_le_sexticScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (r sCell s : ℕ → ℝ) {K Cscale m : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2) (n : ℕ) :
    dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n ≤
        16 * m * K * Cscale * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  let A := coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
    0 (qP n) / dyadicCellDenominator s n
  let B := coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
    1 (qQ n) / dyadicCellDenominator s n
  let b := r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n
  have hA : A ≤ (K * Cscale) * b :=
    coordinateChangingCellMoment_ratio_le_paperScale
      D G U ν hν 0 qP r sCell s hK hs hsharpP hcompare n
  have hB : B ≤ (K * Cscale) * b :=
    coordinateChangingCellMoment_ratio_le_paperScale
      D G U ν hν 1 qQ r sCell s hK hs hsharpQ hcompare n
  have hbase := dyadicChangingFieldCoordinateCorrectedFourthJumpError_le_cellMoments
    D G U ν hν qP qQ start s hm hs n
  change _ ≤ 16 * m * K * Cscale * b
  calc
    _ ≤ 8 * m * (A + B) := hbase
    _ ≤ 8 * m * ((K * Cscale) * b + (K * Cscale) * b) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
    _ = 16 * m * K * Cscale * b := by ring

private lemma sexticCscale_nonneg {sCell s Cscale : ℝ}
    (hs : 0 < s) (hcompare : sCell ^ 2 ≤ Cscale * s ^ 2) : 0 ≤ Cscale := by
  by_contra hneg
  have hCs : Cscale < 0 := lt_of_not_ge hneg
  have hprod : Cscale * s ^ 2 < 0 := mul_neg_of_neg_of_pos hCs (pow_pos hs 2)
  nlinarith [sq_nonneg sCell]

/-- Quantitative tail of the literal annealed changing-field fourth-jump
error, controlled by the sextic scale series and its explicit Basel budget. -/
theorem summable_and_tsum_dyadicChangingFieldError_tail_le_sexticScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (r sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (k : ℕ) (hk : 2 ≤ k) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (r n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (j : ℕ) :
    Summable (fun n => dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m (n + j)) ∧
    (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m (n + j)) ≤
      16 * m * K * Cscale * ((Cradius / radiusC ^ k) *
        paperQjumpQuarticTailBudget j) := by
  let e : ℕ → ℝ := fun n => dyadicChangingFieldCoordinateCorrectedFourthJumpError
    D G U ν hν qP qQ start s m n
  let b : ℕ → ℝ := fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n
  let L : ℝ := 16 * m * K * Cscale
  have hCs : 0 ≤ Cscale := sexticCscale_nonneg (hs 0) (hcompare 0)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨hb, hbudget⟩ := summable_and_tsum_paperQjumpSexticScaleTerm_tail_le
    r sCell Cradius radiusC k hk hCradius hradiusC hsCell hradius hqsize j
  have hmajor : Summable (fun n => L * b (n + j)) := hb.mul_left L
  have hpoint (n : ℕ) : e (n + j) ≤ L * b (n + j) := by
    exact dyadicChangingFieldError_le_sexticScale
      D G U ν hν qP qQ start r sCell s hK hm hs hsharpP hsharpQ hcompare (n + j)
  have he : Summable (fun n => e (n + j)) := hmajor.of_nonneg_of_le
    (fun n => dyadicChangingFieldCoordinateCorrectedFourthJumpError_nonneg
      D G U ν hν qP qQ start s m (n + j)) hpoint
  change Summable (fun n => e (n + j)) ∧ _
  refine ⟨he, ?_⟩
  calc
    (∑' n, e (n + j)) ≤ ∑' n, L * b (n + j) := he.tsum_le_tsum hpoint hmajor
    _ = L * ∑' n, b (n + j) := tsum_mul_left
    _ ≤ L * ((Cradius / radiusC ^ k) * paperQjumpQuarticTailBudget j) :=
      mul_le_mul_of_nonneg_left hbudget hL

/-- Total sextic changing-field fourth-jump budget, with no remaining
infinite scale sum on the right-hand side. -/
theorem summable_and_tsum_dyadicChangingFieldError_le_sexticScale_pi_sq
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (r sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (k : ℕ) (hk : 2 ≤ k) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (r n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m) ∧
    (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n) ≤
      16 * m * K * Cscale * ((Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6)) := by
  simpa only [Nat.add_zero, paperQjumpQuarticTailBudget, Finset.range_zero,
    Finset.sum_empty, sub_zero] using
    summable_and_tsum_dyadicChangingFieldError_tail_le_sexticScale
      D G U ν hν qP qQ start r sCell s k hk hK hm hCradius hradiusC
      hsCell hs hsharpP hsharpQ hcompare hradius hqsize 0

/-- Saturated real-valued radius for the sextic scale mechanism at `k=1`.
The square root is on the actual dyadic time, not on a cell law. -/
noncomputable def saturatedSexticRadius (n : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n) / ((n : ℝ) + 1) ^ 2

/-- The companion amplitude has squared value exactly `n+1`. -/
noncomputable def saturatedSexticAmplitude (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) + 1)

lemma saturatedSexticAmplitude_pos (n : ℕ) : 0 < saturatedSexticAmplitude n := by
  exact Real.sqrt_pos.mpr (by positivity)

lemma saturatedSexticAmplitude_sq (n : ℕ) :
    saturatedSexticAmplitude n ^ 2 = (n : ℝ) + 1 := by
  exact Real.sq_sqrt (by positivity)

/-- The saturated pair satisfies the `k=1` radius-decay hypothesis with
unit constants, by equality. -/
theorem saturatedSexticRadius_decay_k_one (n : ℕ) :
    saturatedSexticRadius n ^ 2 / (2 : ℝ) ^ n =
      1 * (saturatedSexticAmplitude n ^ (2 * (1 + 3)))⁻¹ := by
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hx : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [saturatedSexticRadius, div_pow, Real.sq_sqrt hT]
  norm_num only [Nat.reduceAdd, mul_one]
  rw [show saturatedSexticAmplitude n ^ 8 =
    ((n : ℝ) + 1) ^ 4 by
      calc
        saturatedSexticAmplitude n ^ 8 =
            (saturatedSexticAmplitude n ^ 2) ^ 4 := by ring
        _ = ((n : ℝ) + 1) ^ 4 := by rw [saturatedSexticAmplitude_sq]]
  field_simp

/-- The saturated amplitude also satisfies the unit lower-growth hypothesis,
again by equality. -/
theorem saturatedSexticAmplitude_growth (n : ℕ) :
    1 * ((n : ℝ) + 1) ≤ saturatedSexticAmplitude n ^ 2 := by
  rw [saturatedSexticAmplitude_sq, one_mul]

/-- At `k=1` saturation, the native sextic scale term is exactly the shifted
harmonic summand. -/
theorem saturatedSexticScaleTerm_eq_harmonic (n : ℕ) :
    saturatedSexticRadius n ^ 2 * saturatedSexticAmplitude n ^ 6 /
      (2 : ℝ) ^ n = 1 / ((n : ℝ) + 1) := by
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hT0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hx : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [saturatedSexticRadius, div_pow, Real.sq_sqrt hT]
  rw [show saturatedSexticAmplitude n ^ 6 =
    ((n : ℝ) + 1) ^ 3 by
      calc
        saturatedSexticAmplitude n ^ 6 =
            (saturatedSexticAmplitude n ^ 2) ^ 3 := by ring
        _ = ((n : ℝ) + 1) ^ 3 := by rw [saturatedSexticAmplitude_sq]]
  field_simp

/-- Consequently the scale theorem cannot be extended to `k=1` without a
stronger radius or amplitude input. -/
theorem not_summable_saturatedSexticScaleTerm :
    ¬ Summable (fun n : ℕ => saturatedSexticRadius n ^ 2 *
      saturatedSexticAmplitude n ^ 6 / (2 : ℝ) ^ n) := by
  rw [show (fun n : ℕ => saturatedSexticRadius n ^ 2 *
      saturatedSexticAmplitude n ^ 6 / (2 : ℝ) ^ n) =
      (fun n : ℕ => 1 / ((n : ℝ) + 1)) by
    funext n
    exact saturatedSexticScaleTerm_eq_harmonic n]
  have hshift : ¬ Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    exact mt (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp
      Real.not_summable_one_div_natCast
  simpa only [Nat.cast_add, Nat.cast_one] using hshift

/-- Packaged form of the sharpness witness: unit-constant positivity,
radius-decay and amplitude-growth hypotheses all hold at `k=1`, while the
native sextic scale series diverges. -/
theorem saturatedSextic_k_one_counterexample :
    ∃ N sCell : ℕ → ℝ,
      (∀ n, 0 < sCell n) ∧
      (∀ n, N n ^ 2 / (2 : ℝ) ^ n ≤
        1 * (sCell n ^ (2 * (1 + 3)))⁻¹) ∧
      (∀ n : ℕ, 1 * ((n : ℝ) + 1) ≤ sCell n ^ 2) ∧
      ¬ Summable (fun n : ℕ => N n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  refine ⟨saturatedSexticRadius, saturatedSexticAmplitude,
    saturatedSexticAmplitude_pos, ?_, saturatedSexticAmplitude_growth,
    not_summable_saturatedSexticScaleTerm⟩
  intro n
  exact (saturatedSexticRadius_decay_k_one n).le

end
end SquareIce.FullPlaneWalk
