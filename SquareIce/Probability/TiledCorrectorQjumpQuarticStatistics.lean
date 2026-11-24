import SquareIce.Probability.QuenchedChangingFieldFourthJump
import SquareIce.Probability.TiledCorrectorPaperScaleSummability

/-!
# Quartic changing-cell statistics for the fourth-jump reduction

The constant-competitor estimate for the actual minimizing square-cell field
has a stronger conclusion than its earlier `50 * r^2 * s^8` corollary. With
`1 ≤ s` and `2*C ≤ s`, the same weighted `L^4` comparison and source bound give
`50 * r^2 * s^4`. This module retains that sharper power and propagates it
through the literal changing-field corrected fourth-jump error.

Consequently the scale series becomes `N^2 * sCell^2 / 2^n`, rather than
`N^2 * sCell^6 / 2^n`. Under paper-style radius decay and an amplitude lower
bound, exponent `k + 1` suffices where the older octic estimate needed
`k + 3`; `k ≥ 2` is still the summability range. The source bound, physical
amplitude comparison and radius/statistical inputs remain explicit. No actual
cutoff family, DKKLM/DCHLRR estimate, Moser iteration, tightness theorem or
invariance principle is constructed here.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

set_option maxHeartbeats 800000

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open InfiniteVolume

noncomputable section

/-- The sharper quartic conclusion of the existing deterministic constant
competitor. Minimality is used only to control the actual minimizing field. -/
theorem fourthEnergy_coordinateDatum_at_one_le_fifty_sq (U : Rect)
    (g : Rect.Face U → ℝ) (i : Axis) (s C : ℝ)
    (hg : ∀ x, |g x| ≤ C) (hs : 1 ≤ s) (hsC : 2 * C ≤ s) :
    Rect.fourthEnergy U (localGradient U 1 one_pos g
      (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) ≤
        50 * Rect.area U * s ^ 4 := by
  have hK := streamOperator_coordinate_le U g i C hg
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg (Rect.streamOperator U g
      (datumConstant U (EuclideanSpace.single i (1 : ℝ))))).trans hK
    linarith
  have he := localGradient_norm_sq_le_datum_add_source_at_one U g
    (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
  simp only [FullPlaneWalk.coordinateDatum, withLp_fst_pair, withLp_snd_pair] at he
  simp only [PiLp.norm_single, norm_one, one_pow] at he
  have hq : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ))‖ = s := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hs),
      datumConstant_coordinate_norm, mul_one]
  have hsrc : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ)) -
      Rect.streamOperator U g
        (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ ≤ s + 2 * C := by
    calc
      _ ≤ ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ))‖ +
          ‖Rect.streamOperator U g
            (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ := norm_sub_le _ _
      _ ≤ s + 2 * C := add_le_add (le_of_eq hq) hK
  have hsrcSq : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ)) -
      Rect.streamOperator U g
        (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤
        (s + 2 * C) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsrc
  have he1 : ‖localGradient U 1 one_pos g
      (FiniteCell.pair (EuclideanSpace.single i (1 : ℝ))
        (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤ 1 + (s + 2 * C) ^ 2 := by
    nlinarith
  have hB : 1 + (s + 2 * C) ^ 2 ≤ 5 * s ^ 2 := by
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    have hsum : (s + 2 * C) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    nlinarith
  calc
    Rect.fourthEnergy U (localGradient U 1 one_pos g
      (FullPlaneWalk.coordinateDatum i
        (s • EuclideanSpace.single i (1 : ℝ)))) ≤
        2 * Rect.area U * ‖localGradient U 1 one_pos g
          (FullPlaneWalk.coordinateDatum i
            (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 4 :=
      Rect.fourthEnergy_le_two_area_mul_norm_pow_four _ _
    _ = 2 * Rect.area U * (‖localGradient U 1 one_pos g
          (FullPlaneWalk.coordinateDatum i
            (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2) ^ 2 := by ring
    _ ≤ 2 * Rect.area U * (1 + (s + 2 * C) ^ 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Rect.area_pos U).le)
      exact (sq_le_sq₀ (by positivity) (by positivity)).mpr he1
    _ ≤ 2 * Rect.area U * (5 * s ^ 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Rect.area_pos U).le)
      exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hB
    _ = 50 * Rect.area U * s ^ 4 := by ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose
open RealizedTrajectory RealizedTrajectory.Canonical CorrectedMaximalSquaredJump

noncomputable section

local instance quarticOffsetProbability (U : CellGrid.Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The integrated quartic scalar estimate on an arbitrary actual cell. -/
theorem coordinateFourthCellMoment_at_one_le_fifty_sq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (i : Axis)
    (s C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hs : 1 ≤ s) (hsC : 2 * C ≤ s) :
    coordinateFourthCellMoment D G U 1 one_pos i
      (s • EuclideanSpace.single i (1 : ℝ)) ≤ 50 * Rect.area U * s ^ 4 := by
  unfold coordinateFourthCellMoment localMinimizingFourthCellMoment
  calc
    _ ≤ ∫ _a : Environment × GridOffset U, 50 * Rect.area U * s ^ 4 ∂jointLaw D U := by
      apply integral_mono
      · exact integrable_localMinimizing_fourthCellEnergy D G U 1 one_pos
          (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
      · exact integrable_const _
      · intro a
        apply fourthEnergy_coordinateDatum_at_one_le_fifty_sq U _ i s C _ hs hsC
        intro f
        exact hC a.1 (cellAnchor U a.2 0 + ((f.1.val : ℤ), (f.2.val : ℤ)))
    _ = 50 * Rect.area U * s ^ 4 := by simp

/-- The quartic scalar estimate on the literal nondegenerate square cell. -/
theorem coordinateFourthCellMoment_square_at_one_le_fifty_sq (D : StationaryModel)
    (G : FiniteRangeFaceField) (N : ℕ) (hN : 0 < N) (i : Axis)
    (s C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hs : 1 ≤ s) (hsC : 2 * C ≤ s) :
    coordinateFourthCellMoment D G (squareRect N hN) 1 one_pos i
      (s • EuclideanSpace.single i (1 : ℝ)) ≤ 50 * (N : ℝ) ^ 2 * s ^ 4 := by
  rw [← area_squareRect N hN]
  exact coordinateFourthCellMoment_at_one_le_fifty_sq D G (squareRect N hN) i s C hC hs hsC

/-- One uniform face bound controls a genuinely changing family with the
quartic, rather than octic, source-amplitude power. -/
theorem coordinateFourthCellMoment_changingField_square_sequence_le_fifty_sq
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (i : Axis)
    (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * C ≤ sCell n) (n : ℕ) :
    coordinateFourthCellMoment D (G n) (squareRect (N n) (hN n)) 1 one_pos i
      (sCell n • EuclideanSpace.single i (1 : ℝ)) ≤
        50 * (N n : ℝ) ^ 2 * sCell n ^ 4 :=
  coordinateFourthCellMoment_square_at_one_le_fifty_sq D (G n) (N n) (hN n) i
    (sCell n) C (hC n) (hsCell n) (hsC n)

/-- After exact dyadic/paper normalization, a quartic cell estimate needs only
the series with two remaining powers of the source-cell amplitude. -/
lemma coordinateChangingCellMoment_ratio_le_quarticScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (i : Axis)
    (q : ℕ → EuclideanSpace ℝ (Fin 2)) (N sCell s : ℕ → ℝ)
    {K Cscale : ℝ} (hK : 0 ≤ K) (hs : ∀ n, 0 < s n)
    (hsharp : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n) i
      (q n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2) (n : ℕ) :
    coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n) i (q n) /
        dyadicCellDenominator s n ≤
      (K * Cscale) * (N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) := by
  have hT : 0 < (2 : ℝ) ^ n := by positivity
  have hs2 : 0 < s n ^ 2 := pow_pos (hs n) 2
  have hden : 0 < dyadicCellDenominator s n := by
    unfold dyadicCellDenominator
    positivity
  have hbase : 0 ≤ N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n := by positivity
  have hdiv : sCell n ^ 2 / s n ^ 2 ≤ Cscale := (div_le_iff₀ hs2).2 (hcompare n)
  calc
    coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n) i (q n) /
        dyadicCellDenominator s n ≤
        (K * N n ^ 2 * sCell n ^ 4) / dyadicCellDenominator s n :=
      div_le_div_of_nonneg_right (hsharp n) hden.le
    _ = (K * (N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n)) *
        (sCell n ^ 2 / s n ^ 2) := by
      unfold dyadicCellDenominator
      field_simp [ne_of_gt hT, ne_of_gt (hs n)]
    _ ≤ (K * (N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n)) * Cscale :=
      mul_le_mul_of_nonneg_left hdiv (mul_nonneg hK hbase)
    _ = (K * Cscale) * (N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) := by ring

/-- Paper-style radius/amplitude decay proves the reduced quartic scale
series. The radius exponent is `k + 1`; `k ≥ 2` is sufficient. -/
theorem summable_paperQjumpQuarticScaleTerm_of_radius_decay
    (N : ℕ → ℕ) (sCell : ℕ → ℝ) (C radiusC : ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hC : 0 ≤ C) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      C * (sCell n ^ (2 * (k + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (fun n => (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) := by
  let K : ℝ := C / radiusC ^ k
  have hp : Summable (fun n : ℕ => K / ((n : ℝ) + 1) ^ k) := by
    have hbase := summable_one_div_nat_add_one_pow (k := k) (by omega)
    exact hbase.mul_left K |>.congr (fun n => by simp [div_eq_mul_inv])
  apply hp.of_nonneg_of_le (fun n => by positivity)
  intro n
  have hs : sCell n ≠ 0 := (hsCell n).ne'
  have hfirst : (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n ≤
      C * (sCell n ^ (2 * k))⁻¹ := by
    calc
      (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n =
          ((N n : ℝ) ^ 2 / (2 : ℝ) ^ n) * sCell n ^ 2 := by ring
      _ ≤ (C * (sCell n ^ (2 * (k + 1)))⁻¹) * sCell n ^ 2 :=
        mul_le_mul_of_nonneg_right (hradius n) (by positivity)
      _ = C * (sCell n ^ (2 * k))⁻¹ := by
        have hexp : 2 * (k + 1) = 2 * k + 2 := by ring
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
    (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n ≤
        C * (sCell n ^ (2 * k))⁻¹ := hfirst
    _ ≤ C * (radiusC ^ k * ((n : ℝ) + 1) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv hC
    _ = K / ((n : ℝ) + 1) ^ k := by
      unfold K
      field_simp


/-- **Quartic changing-field fourth-jump statistics.** Both scalar moments
occur in the actual `n`-th minimizing field. The only scalar series is
`N^2*sCell^2/2^n`; the total annealed error bound is explicit. -/
theorem summable_and_tsum_dyadicChangingFieldError_le_quarticScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (N sCell s : ℕ → ℝ) {K Cscale m : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hscale : Summable fun n => N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m) ∧
      (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
        D G U ν hν qP qQ start s m n) ≤
        16 * m * K * Cscale *
          (∑' n, N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) := by
  let A := fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
    0 (qP n) / dyadicCellDenominator s n
  let B := fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
    1 (qQ n) / dyadicCellDenominator s n
  let b := fun n => N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n
  have hPpoint : ∀ n, A n ≤ (K * Cscale) * b n := fun n =>
    coordinateChangingCellMoment_ratio_le_quarticScale D G U ν hν 0 qP N sCell s
      hK hs hsharpP hcompare n
  have hQpoint : ∀ n, B n ≤ (K * Cscale) * b n := fun n =>
    coordinateChangingCellMoment_ratio_le_quarticScale D G U ν hν 1 qQ N sCell s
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

/-- The proved quartic square-cell bound discharges both scalar-moment
premises for a uniformly bounded changing family. -/
theorem summable_and_tsum_dyadicChangingFieldError_boundedFamily_quartic
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (sCell s : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * C ≤ sCell n)
    (start : Lattice) {Cscale m : ℝ} (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hscale : Summable fun n => (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError D G
      (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
      (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
      (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s m) ∧
      (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError D G
        (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
        (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
        (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s m n) ≤
        800 * m * Cscale *
          (∑' n, (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) := by
  obtain ⟨he, htotal⟩ := summable_and_tsum_dyadicChangingFieldError_le_quarticScale
    D G (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
    (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
    (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start
    (fun n => (N n : ℝ)) sCell s (K := 50) (Cscale := Cscale) (m := m)
    (by norm_num) hm hs
    (fun n => coordinateFourthCellMoment_changingField_square_sequence_le_fifty_sq
      D G N hN 0 sCell C hC hsCell hsC n)
    (fun n => coordinateFourthCellMoment_changingField_square_sequence_le_fifty_sq
      D G N hN 1 sCell C hC hsCell hsC n)
    hcompare hscale
  refine ⟨he, htotal.trans_eq ?_⟩
  ring

/-- On the existing Tonelli event, the reduced quartic series also controls
the literal quenched fourth-jump errors and the expected normalized maximal
squared corrected jump for the same genuinely changing tiled correctors. -/
theorem ae_dyadicChangingFieldQuenchedFourthJump_and_maximalJump_boundedFamily_quartic
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (sCell s : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * C ≤ sCell n)
    (start : Lattice) {Cscale m : ℝ} (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hscale : Summable fun n => (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) :
    ∀ᵐ ω ∂D.π,
      Summable (QuenchedChangingField.dyadicChangingFieldQuenchedCorrectedFourthJumpError
        D G (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
        (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
        (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) ω start s m) ∧
      Tendsto (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
        (tiledTrialVector D (G n) (squareRect (N n) (hN n)) 1 one_pos
          (coordinateDatum 0 (sCell n • EuclideanSpace.single 0 (1 : ℝ)))
          (coordinateDatum 1 (sCell n • EuclideanSpace.single 1 (1 : ℝ))))
        ω start ((2 : ℝ) ^ n * m) (qpaperNormalization ((2 : ℝ) ^ n) (s n)) z
        ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  apply QuenchedChangingField.ae_dyadicChangingFieldQuenchedFourthJump_and_maximalJump
    D G (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
    (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
    (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s hm
  exact (summable_and_tsum_dyadicChangingFieldError_boundedFamily_quartic
    D G N hN sCell s C hC hsCell hsC start hm hs hcompare hscale).1

/-- At the faithful physical scale, `(qtnorm)` and the weakened radius decay
`2*(k+1)` suffice for the whole quenched fourth-jump/maximal-jump package.
The uniform face bound remains an explicit input on the actual field family. -/
theorem ae_dyadicChangingFieldQuenchedFourthJump_and_maximalJump_paperScale_quartic
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (sCell : ℕ → ℝ) (sbar : ℝ → ℝ) (Cfield Cradius radiusC : ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ Cfield)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * Cfield ≤ sCell n)
    (start : Lattice) {m : ℝ} (hm : 0 ≤ m)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hqtnorm : Tendsto (paperDyadicNormalizationRatio sCell sbar) atTop (𝓝 1))
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    ∀ᵐ ω ∂D.π,
      Summable (QuenchedChangingField.dyadicChangingFieldQuenchedCorrectedFourthJumpError
        D G (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
        (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
        (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) ω start
        (fun n => sbar (Real.sqrt ((2 : ℝ) ^ n))) m) ∧
      Tendsto (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
        (tiledTrialVector D (G n) (squareRect (N n) (hN n)) 1 one_pos
          (coordinateDatum 0 (sCell n • EuclideanSpace.single 0 (1 : ℝ)))
          (coordinateDatum 1 (sCell n • EuclideanSpace.single 1 (1 : ℝ))))
        ω start ((2 : ℝ) ^ n * m)
        (qpaperNormalization ((2 : ℝ) ^ n) (sbar (Real.sqrt ((2 : ℝ) ^ n)))) z
        ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  obtain ⟨Cscale, hcompare⟩ := exists_paper_amplitude_scale_comparison
    sCell sbar (fun n => zero_le_one.trans (hsCell n)) hsbar hqtnorm
  have hscale := summable_paperQjumpQuarticScaleTerm_of_radius_decay
    N sCell Cradius radiusC k hk hCradius hradiusC
    (fun n => zero_lt_one.trans_le (hsCell n)) hradius hqsize
  exact ae_dyadicChangingFieldQuenchedFourthJump_and_maximalJump_boundedFamily_quartic
    D G N hN sCell (fun n => sbar (Real.sqrt ((2 : ℝ) ^ n))) Cfield hC
    hsCell hsC start hm hsbar hcompare hscale

end
end SquareIce.FullPlaneWalk
