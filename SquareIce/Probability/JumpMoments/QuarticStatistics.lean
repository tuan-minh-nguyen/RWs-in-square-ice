import SquareIce.Probability.Corrector.QuenchedChangingFieldFourthJump
import SquareIce.Probability.Corrector.PaperScaleSummability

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
  exact cellMoment_div_le_scale (p := 2) (t := (2 : ℝ) ^ n)
    (hsharp n) (hcompare n) hK (by positivity) (hs n) (by positivity)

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
  exact summable_paperQjumpScaleTerm (fun n => (N n : ℝ)) sCell C radiusC k 1
    hk hC hradiusC hsCell hradius hqsize

/-- The actual changing-field annealed fourth-jump error has an explicit
pointwise majorant at its original dyadic index.  Unlike the tail proof, this
statement needs no radius or amplitude-growth hypothesis. -/
theorem dyadicChangingFieldError_le_quarticScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (N sCell s : ℕ → ℝ) {K Cscale m : ℝ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2) (n : ℕ) :
    dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n ≤
        16 * m * K * Cscale * (N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) := by
  exact fourthJumpError_le_of_coordinate_bounds hm
    (dyadicChangingFieldCoordinateCorrectedFourthJumpError_le_cellMoments
      D G U ν hν qP qQ start s hm hs n)
    (coordinateChangingCellMoment_ratio_le_quarticScale
      D G U ν hν 0 qP N sCell s hK hs hsharpP hcompare n)
    (coordinateChangingCellMoment_ratio_le_quarticScale
      D G U ν hν 1 qQ N sCell s hK hs hsharpQ hcompare n)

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
  have hCs := nonnegative_cscale_of_compare (hs 0) (hcompare 0)
  exact summable_and_tsum_le_of_mul (K := 16 * m * K * Cscale)
    (g := fun n => N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) (by positivity)
    (dyadicChangingFieldCoordinateCorrectedFourthJumpError_nonneg D G U ν hν qP qQ start s m)
    (dyadicChangingFieldError_le_quarticScale
      D G U ν hν qP qQ start N sCell s hK hm hs hsharpP hsharpQ hcompare)
    ⟨hscale, le_rfl⟩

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
