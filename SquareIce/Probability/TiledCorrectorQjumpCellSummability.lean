import SquareIce.Probability.TiledCorrectorQmomMixedEnvelope

/-!
# Dyadic `qjump` summability from the two scalar cell moments

The mixed-cell Cauchy--Schwarz envelope controls the process full-field fourth
moment by the two scalar minimizing cell moments. This file turns that bound
into a summable dyadic estimate at the literal rate-two and `√(T*s)`
normalizations. It also records the paper-scale consequence of scalar
`C*r²*sCell⁸` hypotheses, the comparison `sCell² ≤ A*s²`, and summability of
`r²*sCell⁶/2^n`. These statistical inputs remain hypotheses: no sharp cell
moment theorem or scale comparison is proved here, and the offset defect is
not identified with zero.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- One scalar minimizing cell moment at a coordinate datum. Keeping the
rectangle, mass proof and flux explicit allows all of them to vary along the
paper's dyadic sequence. -/
noncomputable def coordinateFourthCellMoment (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  localMinimizingFourthCellMoment D G U ν hν (coordinateDatum i q)

lemma coordinateFourthCellMoment_nonneg (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (q : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ coordinateFourthCellMoment D G U ν hν i q := by
  exact localMinimizingFourthCellMoment_nonneg D G U ν hν (coordinateDatum i q)

/-- The denominator occurring after evaluating `a_T = √(T*s)` at `T = 2^n`. -/
noncomputable def dyadicCellDenominator (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * s n ^ 2

/-- The actual annealed corrected fourth-jump error at `T_n = 2^n` and the
literal paper spatial normalization. -/
noncomputable def dyadicCoordinateCorrectedFourthJumpError (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) : ℝ :=
  fullPlaneAnnealedCorrectedFourthJumpMoment D
    (tiledTrialVector D G (U n) (ν n) (hν n)
      (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
    start ((2 : ℝ) ^ n * m) / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4

lemma dyadicCoordinateCorrectedFourthJumpError_nonneg (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    0 ≤ dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m n := by
  unfold dyadicCoordinateCorrectedFourthJumpError
  exact div_nonneg (fullPlaneAnnealedCorrectedFourthJumpMoment_nonneg _ _ _ _)
    (by positivity)

/-- Pointwise mixed-cell majorant after the exact rate-two and paper time
normalizations. The weaker `8*m*(A/w+B/w)` form is summable whenever the two
scalar cell-moment ratios are summable. -/
theorem dyadicCoordinateCorrectedFourthJumpError_le_cellMoments
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : ℕ → CellGrid.Rect)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n) (n : ℕ) :
    dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m n ≤
      8 * m *
        (coordinateFourthCellMoment D G (U n) (ν n) (hν n) 0 (qP n) /
            dyadicCellDenominator s n +
          coordinateFourthCellMoment D G (U n) (ν n) (hν n) 1 (qQ n) /
            dyadicCellDenominator s n) := by
  let A := coordinateFourthCellMoment D G (U n) (ν n) (hν n) 0 (qP n)
  let B := coordinateFourthCellMoment D G (U n) (ν n) (hν n) 1 (qQ n)
  let w := dyadicCellDenominator s n
  have hT : 0 < (2 : ℝ) ^ n := by positivity
  have hw : 0 ≤ w := by dsimp [w, dyadicCellDenominator]; positivity
  have hbase := normalized_fullPlaneAnnealedCoordinateTiledTrialCorrectedFourthJumpMoment_qpaper_le_sqrt_cellMoments
    D G (U n) (ν n) (hν n) (qP n) (qQ n) start hT (hs n) hm
  have hA : 0 ≤ A := coordinateFourthCellMoment_nonneg D G (U n) (ν n) (hν n) 0 (qP n)
  have hB : 0 ≤ B := coordinateFourthCellMoment_nonneg D G (U n) (ν n) (hν n) 1 (qQ n)
  have hsharp : 2 * (A + B) + 4 * (Real.sqrt A * Real.sqrt B) ≤ 4 * (A + B) := by
    have hsA := Real.sq_sqrt hA
    have hsB := Real.sq_sqrt hB
    nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
  have hnum : 2 * m * (2 * (A + B) + 4 * (Real.sqrt A * Real.sqrt B)) ≤
      8 * m * (A + B) := by nlinarith
  change fullPlaneAnnealedCorrectedFourthJumpMoment D
      (tiledTrialVector D G (U n) (ν n) (hν n)
        (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
      start ((2 : ℝ) ^ n * m) / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4 ≤ _
  calc
    _ ≤ 2 * m * (2 * (A + B) + 4 * (Real.sqrt A * Real.sqrt B)) /
        ((2 : ℝ) ^ n * s n ^ 2) := by
      simpa only [A, B, coordinateFourthCellMoment] using hbase
    _ ≤ (8 * m * (A + B)) / w := by
      exact div_le_div_of_nonneg_right hnum hw
    _ = 8 * m * (A / w + B / w) := by ring

/-- **Dyadic `qjump` summability and an explicit total-error bound.** The
only moment inputs are the two source-defined scalar cell-moment series;
there is no separate assumption about the full-field series. -/
theorem summable_and_tsum_dyadicCoordinateCorrectedFourthJumpError_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : ℕ → CellGrid.Rect)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n)
    (hP : Summable fun n => coordinateFourthCellMoment D G (U n) (ν n) (hν n)
      0 (qP n) / dyadicCellDenominator s n)
    (hQ : Summable fun n => coordinateFourthCellMoment D G (U n) (ν n) (hν n)
      1 (qQ n) / dyadicCellDenominator s n) :
    Summable (dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m) ∧
      (∑' n, dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m n) ≤
        8 * m *
          ((∑' n, coordinateFourthCellMoment D G (U n) (ν n) (hν n)
              0 (qP n) / dyadicCellDenominator s n) +
            (∑' n, coordinateFourthCellMoment D G (U n) (ν n) (hν n)
              1 (qQ n) / dyadicCellDenominator s n)) := by
  let e := dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m
  let A := fun n => coordinateFourthCellMoment D G (U n) (ν n) (hν n)
    0 (qP n) / dyadicCellDenominator s n
  let B := fun n => coordinateFourthCellMoment D G (U n) (ν n) (hν n)
    1 (qQ n) / dyadicCellDenominator s n
  have hpoint : ∀ n, e n ≤ 8 * m * (A n + B n) := fun n =>
    dyadicCoordinateCorrectedFourthJumpError_le_cellMoments
      D G U ν hν qP qQ start s hm hs n
  have hmajor : Summable (fun n => 8 * m * (A n + B n)) := (hP.add hQ).mul_left (8 * m)
  have he : Summable e := hmajor.of_nonneg_of_le
    (fun n => dyadicCoordinateCorrectedFourthJumpError_nonneg
      D G U ν hν qP qQ start s m n) hpoint
  refine ⟨he, ?_⟩
  calc
    (∑' n, e n) ≤ ∑' n, 8 * m * (A n + B n) := he.tsum_le_tsum hpoint hmajor
    _ = 8 * m * ((∑' n, A n) + ∑' n, B n) := by
      rw [tsum_mul_left, hP.tsum_add hQ]

/-- A scalar `(qmom)` bound and the cell/time-scale comparison give exactly
the summand needed for the paper-scale series. -/
lemma coordinateCellMoment_ratio_le_paperScale
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : ℕ → CellGrid.Rect)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (i : Axis)
    (q : ℕ → EuclideanSpace ℝ (Fin 2)) (r sCell s : ℕ → ℝ)
    {K Cscale : ℝ} (hK : 0 ≤ K) (hs : ∀ n, 0 < s n)
    (hsharp : ∀ n, coordinateFourthCellMoment D G (U n) (ν n) (hν n) i (q n) ≤
      K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2) (n : ℕ) :
    coordinateFourthCellMoment D G (U n) (ν n) (hν n) i (q n) /
        dyadicCellDenominator s n ≤
      (K * Cscale) * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  have hT : 0 < (2 : ℝ) ^ n := by positivity
  have hs2 : 0 < s n ^ 2 := pow_pos (hs n) 2
  have hden : 0 < dyadicCellDenominator s n := by
    unfold dyadicCellDenominator
    positivity
  have hbase : 0 ≤ r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n := by positivity
  have hdiv : sCell n ^ 2 / s n ^ 2 ≤ Cscale := (div_le_iff₀ hs2).2 (hcompare n)
  calc
    coordinateFourthCellMoment D G (U n) (ν n) (hν n) i (q n) /
        dyadicCellDenominator s n ≤
        (K * r n ^ 2 * sCell n ^ 8) / dyadicCellDenominator s n :=
      div_le_div_of_nonneg_right (hsharp n) hden.le
    _ = (K * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n)) *
        (sCell n ^ 2 / s n ^ 2) := by
      unfold dyadicCellDenominator
      field_simp [ne_of_gt hT, ne_of_gt (hs n)]
    _ ≤ (K * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n)) * Cscale :=
      mul_le_mul_of_nonneg_left hdiv (mul_nonneg hK hbase)
    _ = (K * Cscale) * (r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by ring

/-- **Paper-scale `qjump` reduction.** Scalar `K*r²*sCell⁸` bounds for both
coordinate minimizing fields, `sCell² ≤ Cscale*s²`, and the native finite
series `∑ r²*sCell⁶/2^n` imply both summability of the actual corrected
fourth-jump errors and the displayed bound on their total sum. -/
theorem summable_and_tsum_dyadicCoordinateCorrectedFourthJumpError_le_paperScale
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : ℕ → CellGrid.Rect)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (r sCell s : ℕ → ℝ) {K Cscale m : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D G (U n) (ν n) (hν n)
      0 (qP n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D G (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hscale : Summable fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) :
    Summable (dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m) ∧
      (∑' n, dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m n) ≤
        16 * m * K * Cscale *
          (∑' n, r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  let A := fun n => coordinateFourthCellMoment D G (U n) (ν n) (hν n)
    0 (qP n) / dyadicCellDenominator s n
  let B := fun n => coordinateFourthCellMoment D G (U n) (ν n) (hν n)
    1 (qQ n) / dyadicCellDenominator s n
  let b := fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n
  have hPpoint : ∀ n, A n ≤ (K * Cscale) * b n := fun n =>
    coordinateCellMoment_ratio_le_paperScale D G U ν hν 0 qP r sCell s
      hK hs hsharpP hcompare n
  have hQpoint : ∀ n, B n ≤ (K * Cscale) * b n := fun n =>
    coordinateCellMoment_ratio_le_paperScale D G U ν hν 1 qQ r sCell s
      hK hs hsharpQ hcompare n
  have hmajor : Summable (fun n => (K * Cscale) * b n) := hscale.mul_left (K * Cscale)
  have hP0 : ∀ n, 0 ≤ A n := fun n => div_nonneg
    (coordinateFourthCellMoment_nonneg _ _ _ _ _ _ _) (by dsimp [dyadicCellDenominator]; positivity)
  have hQ0 : ∀ n, 0 ≤ B n := fun n => div_nonneg
    (coordinateFourthCellMoment_nonneg _ _ _ _ _ _ _) (by dsimp [dyadicCellDenominator]; positivity)
  have hP : Summable A := hmajor.of_nonneg_of_le hP0 hPpoint
  have hQ : Summable B := hmajor.of_nonneg_of_le hQ0 hQpoint
  obtain ⟨he, htotal⟩ := summable_and_tsum_dyadicCoordinateCorrectedFourthJumpError_le
    D G U ν hν qP qQ start s hm hs hP hQ
  have hPA : (∑' n, A n) ≤ (K * Cscale) * ∑' n, b n := by
    calc
      _ ≤ ∑' n, (K * Cscale) * b n := hP.tsum_le_tsum hPpoint hmajor
      _ = _ := tsum_mul_left
  have hQB : (∑' n, B n) ≤ (K * Cscale) * ∑' n, b n := by
    calc
      _ ≤ ∑' n, (K * Cscale) * b n := hQ.tsum_le_tsum hQpoint hmajor
      _ = _ := tsum_mul_left
  refine ⟨he, htotal.trans ?_⟩
  have hm8 : 0 ≤ 8 * m := by positivity
  nlinarith

/-- In particular, each actual normalized fourth-jump error tends to zero;
this follows from the proved series bound, not from an assumed limit. -/
theorem tendsto_dyadicCoordinateCorrectedFourthJumpError
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : ℕ → CellGrid.Rect)
    (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n)
    (hP : Summable fun n => coordinateFourthCellMoment D G (U n) (ν n) (hν n)
      0 (qP n) / dyadicCellDenominator s n)
    (hQ : Summable fun n => coordinateFourthCellMoment D G (U n) (ν n) (hν n)
      1 (qQ n) / dyadicCellDenominator s n) :
    Tendsto (dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m)
      atTop (𝓝 0) := by
  exact (summable_and_tsum_dyadicCoordinateCorrectedFourthJumpError_le
    D G U ν hν qP qQ start s hm hs hP hQ).1.tendsto_atTop_zero

end
end SquareIce.FullPlaneWalk
