import SquareIce.Probability.TiledCorrectorQjumpFixedFieldStatistics
import SquareIce.Probability.QuenchedJ1Statement

/-!
# Changing-field cell statistics for the dyadic `qjump` reduction

The Wave 61 fixed-field estimate applies at every index of a bounded family.
This module places that family in the *actual corrected fourth-jump process*:
its `n`-th dyadic corrector is built from `G n`, rather than comparing a list of
unrelated fixed-field conclusions.  The cell position/size `N`, the source
scale `sCell`, and the physical normalization scale `s` remain independent.

A single uniform face-field bound and the sufficient source hypotheses give the
same `50 * r^2 * sCell^8` scalar estimate for every member of the family.  We
then prove summability and an explicit total-error estimate for the resulting
changing-field process.  No identification of `sCell` with the paper's
`sbar_r`, no Moser estimate, and no uniform boundedness of an actual cutoff
family is asserted.  The last definitions identify the arbitrary scale `s`
with the literal `paperSpatialScale sbar` only when that physical scale is
explicitly supplied.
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

/-- The actual annealed corrected fourth-jump error with the field, cell,
coefficient, datum and scale all allowed to change at the dyadic index. -/
noncomputable def dyadicChangingFieldCoordinateCorrectedFourthJumpError
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) : ℝ :=
  fullPlaneAnnealedCorrectedFourthJumpMoment D
    (tiledTrialVector D (G n) (U n) (ν n) (hν n)
      (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
    start ((2 : ℝ) ^ n * m) / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4

lemma dyadicChangingFieldCoordinateCorrectedFourthJumpError_nonneg
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    0 ≤ dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n := by
  unfold dyadicChangingFieldCoordinateCorrectedFourthJumpError
  exact div_nonneg (fullPlaneAnnealedCorrectedFourthJumpMoment_nonneg _ _ _ _)
    (by positivity)

/-- A constant family recovers the Wave 61 fixed-field error definition
exactly; the new process is not a renamed scalar surrogate. -/
lemma dyadicChangingFieldCoordinateCorrectedFourthJumpError_const
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    dyadicChangingFieldCoordinateCorrectedFourthJumpError D (fun _ => G)
      U ν hν qP qQ start s m n =
    dyadicCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start s m n := rfl

/-- Pointwise mixed-cell majorant for the changing-field process. -/
theorem dyadicChangingFieldCoordinateCorrectedFourthJumpError_le_cellMoments
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n) (n : ℕ) :
    dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n ≤
      8 * m *
        (coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n) 0 (qP n) /
            dyadicCellDenominator s n +
          coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n) 1 (qQ n) /
            dyadicCellDenominator s n) := by
  exact dyadicCoordinateCorrectedFourthJumpError_le_cellMoments
    D (G n) U ν hν qP qQ start s hm hs n

/-- Changing-field summability and total-error bound from the two literal
scalar cell-moment series. -/
theorem summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_le
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n)
    (hP : Summable fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) / dyadicCellDenominator s n)
    (hQ : Summable fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) / dyadicCellDenominator s n) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m) ∧
      (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
        D G U ν hν qP qQ start s m n) ≤
        8 * m *
          ((∑' n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
              0 (qP n) / dyadicCellDenominator s n) +
            (∑' n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
              1 (qQ n) / dyadicCellDenominator s n)) := by
  let e := dyadicChangingFieldCoordinateCorrectedFourthJumpError
    D G U ν hν qP qQ start s m
  let A := fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
    0 (qP n) / dyadicCellDenominator s n
  let B := fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
    1 (qQ n) / dyadicCellDenominator s n
  have hpoint : ∀ n, e n ≤ 8 * m * (A n + B n) := fun n =>
    dyadicChangingFieldCoordinateCorrectedFourthJumpError_le_cellMoments
      D G U ν hν qP qQ start s hm hs n
  have hmajor : Summable (fun n => 8 * m * (A n + B n)) := (hP.add hQ).mul_left (8 * m)
  have he : Summable e := hmajor.of_nonneg_of_le
    (fun n => dyadicChangingFieldCoordinateCorrectedFourthJumpError_nonneg
      D G U ν hν qP qQ start s m n) hpoint
  refine ⟨he, ?_⟩
  calc
    (∑' n, e n) ≤ ∑' n, 8 * m * (A n + B n) := he.tsum_le_tsum hpoint hmajor
    _ = 8 * m * ((∑' n, A n) + (∑' n, B n)) := by
      rw [tsum_mul_left, hP.tsum_add hQ]

/-- The bounded-horizon scale in `QuenchedJ1Statement`, evaluated at the
literal nonnegative dyadic time `2^n`. -/
noncomputable def physicalDyadicSpatialScale (sbar : ℝ → ℝ) (n : ℕ) : ℝ :=
  QuenchedJ1.paperSpatialScale sbar ((2 : ℝ≥0) ^ n)

lemma physicalDyadicSpatialScale_eq (sbar : ℝ → ℝ) (n : ℕ) :
    physicalDyadicSpatialScale sbar n =
      qpaperNormalization ((2 : ℝ) ^ n) (sbar (Real.sqrt ((2 : ℝ) ^ n))) := by
  simp [physicalDyadicSpatialScale, QuenchedJ1.paperSpatialScale]

/-- Setting `s n = sbar (sqrt (2^n))` makes the changing-field denominator
exactly the faithful bounded-horizon QIP scale.  The source scale `sCell` does
not occur in this identification. -/
theorem dyadicChangingFieldCoordinateCorrectedFourthJumpError_physicalScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (sbar : ℝ → ℝ) (m : ℝ) (n : ℕ) :
    dyadicChangingFieldCoordinateCorrectedFourthJumpError D G U ν hν qP qQ start
      (fun k => sbar (Real.sqrt ((2 : ℝ) ^ k))) m n =
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (tiledTrialVector D (G n) (U n) (ν n) (hν n)
        (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
      start ((2 : ℝ) ^ n * m) / physicalDyadicSpatialScale sbar n ^ 4 := by
  rw [physicalDyadicSpatialScale_eq]
  rfl

/-- Field-scale estimate at one index.  The source scale `sCell n` and the
physical normalization scale `s n` are deliberately separate. -/
lemma coordinateChangingCellMoment_ratio_le_paperScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (i : Axis)
    (q : ℕ → EuclideanSpace ℝ (Fin 2)) (r sCell s : ℕ → ℝ)
    {K Cscale : ℝ} (hK : 0 ≤ K) (hs : ∀ n, 0 < s n)
    (hsharp : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n) i (q n) ≤
      K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2) (n : ℕ) :
    coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n) i (q n) /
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
    coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n) i (q n) /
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

/-- **Paper-scale changing-field `qjump` reduction.**  The sharp scalar
hypotheses use `G n` in the actual `n`-th cell minimizer. -/
theorem summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_le_paperScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (r sCell s : ℕ → ℝ) {K Cscale m : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hscale : Summable fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m) ∧
      (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
        D G U ν hν qP qQ start s m n) ≤
        16 * m * K * Cscale *
          (∑' n, r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  let A := fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
    0 (qP n) / dyadicCellDenominator s n
  let B := fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
    1 (qQ n) / dyadicCellDenominator s n
  let b := fun n => r n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n
  have hPpoint : ∀ n, A n ≤ (K * Cscale) * b n := fun n =>
    coordinateChangingCellMoment_ratio_le_paperScale D G U ν hν 0 qP r sCell s
      hK hs hsharpP hcompare n
  have hQpoint : ∀ n, B n ≤ (K * Cscale) * b n := fun n =>
    coordinateChangingCellMoment_ratio_le_paperScale D G U ν hν 1 qQ r sCell s
      hK hs hsharpQ hcompare n
  have hmajor : Summable (fun n => (K * Cscale) * b n) := hscale.mul_left (K * Cscale)
  have hP0 : ∀ n, 0 ≤ A n := fun n => div_nonneg
    (coordinateFourthCellMoment_nonneg _ _ _ _ _ _ _)
    (by dsimp [dyadicCellDenominator]; positivity)
  have hQ0 : ∀ n, 0 ≤ B n := fun n => div_nonneg
    (coordinateFourthCellMoment_nonneg _ _ _ _ _ _ _)
    (by dsimp [dyadicCellDenominator]; positivity)
  have hP : Summable A := hmajor.of_nonneg_of_le hP0 hPpoint
  have hQ : Summable B := hmajor.of_nonneg_of_le hQ0 hQpoint
  obtain ⟨he, htotal⟩ := summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_le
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

/-- One uniform face bound controls every member of a changing family on
actual nondegenerate square cells. -/
theorem coordinateFourthCellMoment_changingField_square_sequence_le_fifty
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (i : Axis)
    (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * C ≤ sCell n) (n : ℕ) :
    coordinateFourthCellMoment D (G n) (squareRect (N n) (hN n)) 1 one_pos i
      (sCell n • EuclideanSpace.single i (1 : ℝ)) ≤
        50 * (N n : ℝ) ^ 2 * sCell n ^ 8 :=
  coordinateFourthCellMoment_square_at_one_le_fifty D (G n) (N n) (hN n) i
    (sCell n) C (hC n) (hsCell n) (hsC n)

/-- **Changing-field dyadic fourth statistics.**  The field `G n` occurs in
both the corrected process and its scalar minimizer.  The remaining inputs
are one uniform source bound, source-to-physical scale comparison and the
explicit series; boundedness of any actual paper cutoff family is not assumed. -/
theorem summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_boundedFamily
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (sCell s : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * C ≤ sCell n)
    (start : Lattice) {Cscale m : ℝ} (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hscale : Summable fun n => (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError D G
      (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
      (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
      (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s m) ∧
      (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError D G
        (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
        (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
        (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s m n) ≤
        800 * m * Cscale *
          (∑' n, (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  obtain ⟨he, htotal⟩ :=
    summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_le_paperScale
      D G (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
      (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
      (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start
      (fun n => (N n : ℝ)) sCell s (K := 50) (Cscale := Cscale) (m := m)
      (by norm_num) hm hs
      (fun n => coordinateFourthCellMoment_changingField_square_sequence_le_fifty
        D G N hN 0 sCell C hC hsCell hsC n)
      (fun n => coordinateFourthCellMoment_changingField_square_sequence_le_fifty
        D G N hN 1 sCell C hC hsCell hsC n)
      hcompare hscale
  refine ⟨he, htotal.trans_eq ?_⟩
  ring

/-- The bounded-family estimate at the exact physical scale
`paperSpatialScale sbar (2^n)`. -/
theorem summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_physicalScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (sCell : ℕ → ℝ) (sbar : ℝ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * C ≤ sCell n)
    (start : Lattice) {Cscale m : ℝ} (hm : 0 ≤ m)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hcompare : ∀ n, sCell n ^ 2 ≤
      Cscale * sbar (Real.sqrt ((2 : ℝ) ^ n)) ^ 2)
    (hscale : Summable fun n => (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) :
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
        800 * m * Cscale *
          (∑' n, (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) :=
  summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_boundedFamily
    D G N hN sCell (fun n => sbar (Real.sqrt ((2 : ℝ) ^ n))) C hC
    hsCell hsC start hm hsbar hcompare hscale

end
end SquareIce.FullPlaneWalk
