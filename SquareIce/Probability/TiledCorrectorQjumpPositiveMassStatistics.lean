/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQjumpSexticTailBudget

/-!
# Positive-mass cell statistics for the dyadic `qjump` reduction

The unit-coefficient cell estimate is extended to every positive stream
coefficient `ν`. The constant-competitor estimate gives a squared gradient
bound with the exact factor `ν⁻²` on its constant-source term. When
`max 1 ν⁻¹ ≤ sCell` and `2*C ≤ sCell`, this yields the same `50*r²*sCell⁸`
majorant used by the sextic tail. Rectangle size, environment face field,
positive coefficient, cell scale and physical normalization remain independent.
No small-mass asymptotic, physical cutoff construction or QIP is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

set_option maxHeartbeats 800000

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- At every positive coefficient, minimality against the constant trial
controls the actual primal minimizer, with exact inverse-square coefficient
on the trial source defect. -/
theorem localGradient_norm_sq_le_datum_add_source (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (g : Rect.Face U → ℝ) (P : Datum2) :
    ‖localGradient U ν hν g P‖ ^ 2 ≤
      ‖WithLp.fst P‖ ^ 2 + ν⁻¹ ^ 2 *
        ‖datumConstant U (WithLp.snd P) - Rect.streamOperator U g
          (datumConstant U (WithLp.fst P))‖ ^ 2 := by
  have h := localMinimizer_primal_energy_le_constantTrial U ν hν g P
  have hres : 0 ≤ ν⁻¹ * ‖WithLp.snd (localPrimalMinimizer U ν hν g P) -
      Rect.streamOperator U g (WithLp.fst (localPrimalMinimizer U ν hν g P))‖ ^ 2 := by
    positivity
  have hmain : ν * ‖localGradient U ν hν g P‖ ^ 2 ≤
      ν * ‖WithLp.fst P‖ ^ 2 + ν⁻¹ *
        ‖datumConstant U (WithLp.snd P) - Rect.streamOperator U g
          (datumConstant U (WithLp.fst P))‖ ^ 2 := by
    dsimp only [localGradient]
    nlinarith
  apply (mul_le_mul_iff_right₀ hν).mp
  calc
    ν * ‖localGradient U ν hν g P‖ ^ 2 ≤
        ν * ‖WithLp.fst P‖ ^ 2 + ν⁻¹ *
          ‖datumConstant U (WithLp.snd P) - Rect.streamOperator U g
            (datumConstant U (WithLp.fst P))‖ ^ 2 := hmain
    _ = ν * (‖WithLp.fst P‖ ^ 2 + ν⁻¹ ^ 2 *
          ‖datumConstant U (WithLp.snd P) - Rect.streamOperator U g
            (datumConstant U (WithLp.fst P))‖ ^ 2) := by
      field_simp [hν.ne']

/-- Exact constant-trial fourth-energy bound at arbitrary positive mass.
The half endpoint weights are contained in the preceding native area bound. -/
theorem fourthEnergy_le_two_area_mul_datum_add_source_sq (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (g : Rect.Face U → ℝ) (P : Datum2) :
    Rect.fourthEnergy U (localGradient U ν hν g P) ≤
      2 * Rect.area U * (‖WithLp.fst P‖ ^ 2 + ν⁻¹ ^ 2 *
        ‖datumConstant U (WithLp.snd P) - Rect.streamOperator U g
          (datumConstant U (WithLp.fst P))‖ ^ 2) ^ 2 := by
  calc
    Rect.fourthEnergy U (localGradient U ν hν g P) ≤
        2 * Rect.area U * ‖localGradient U ν hν g P‖ ^ 4 :=
      Rect.fourthEnergy_le_two_area_mul_norm_pow_four _ _
    _ = 2 * Rect.area U * (‖localGradient U ν hν g P‖ ^ 2) ^ 2 := by ring
    _ ≤ 2 * Rect.area U * (‖WithLp.fst P‖ ^ 2 + ν⁻¹ ^ 2 *
          ‖datumConstant U (WithLp.snd P) - Rect.streamOperator U g
            (datumConstant U (WithLp.fst P))‖ ^ 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (by norm_num) (Rect.area_pos U).le)
      exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
        (localGradient_norm_sq_le_datum_add_source U ν hν g P)

/-- The coordinate cell estimate at arbitrary positive mass.  The extra
`ν⁻¹ ≤ s` hypothesis is exactly what absorbs the inverse-mass source defect;
it is not a small-mass convergence assertion. -/
theorem fourthEnergy_coordinateDatum_le_fifty_of_inv_le (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (g : Rect.Face U → ℝ) (i : Axis) (s C : ℝ)
    (hg : ∀ x, |g x| ≤ C) (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * C ≤ s) :
    Rect.fourthEnergy U (localGradient U ν hν g
      (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) ≤
        50 * Rect.area U * s ^ 8 := by
  have hs1 : 1 ≤ s := (le_max_left 1 ν⁻¹).trans hs
  have hsinv : ν⁻¹ ≤ s := (le_max_right 1 ν⁻¹).trans hs
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hK := streamOperator_coordinate_le U g i C hg
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg (Rect.streamOperator U g
      (datumConstant U (EuclideanSpace.single i (1 : ℝ))))).trans hK
    linarith
  have he := localGradient_norm_sq_le_datum_add_source U ν hν g
    (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
  simp only [FullPlaneWalk.coordinateDatum, withLp_fst_pair, withLp_snd_pair] at he
  simp only [PiLp.norm_single, norm_one, one_pow] at he
  have hq : ‖datumConstant U (s • EuclideanSpace.single i (1 : ℝ))‖ = s := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0,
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
  have he1 : ‖localGradient U ν hν g
      (FiniteCell.pair (EuclideanSpace.single i (1 : ℝ))
        (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2 ≤
        1 + ν⁻¹ ^ 2 * (s + 2 * C) ^ 2 := by
    have hscaled := mul_le_mul_of_nonneg_left hsrcSq (sq_nonneg ν⁻¹)
    exact he.trans (add_le_add (le_refl 1) hscaled)
  have hsum : (s + 2 * C) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have hinvSq : ν⁻¹ ^ 2 ≤ s ^ 2 :=
    (sq_le_sq₀ (by positivity) hs0).mpr hsinv
  have hprod : ν⁻¹ ^ 2 * (s + 2 * C) ^ 2 ≤ s ^ 2 * (4 * s ^ 2) :=
    mul_le_mul hinvSq hsum (sq_nonneg _) (sq_nonneg _)
  have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs1
  have hB : 1 + ν⁻¹ ^ 2 * (s + 2 * C) ^ 2 ≤ 5 * s ^ 4 := by
    nlinarith
  calc
    Rect.fourthEnergy U (localGradient U ν hν g
      (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) ≤
        2 * Rect.area U * ‖localGradient U ν hν g
          (FullPlaneWalk.coordinateDatum i
            (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 4 :=
      Rect.fourthEnergy_le_two_area_mul_norm_pow_four _ _
    _ = 2 * Rect.area U * (‖localGradient U ν hν g
          (FullPlaneWalk.coordinateDatum i
            (s • EuclideanSpace.single i (1 : ℝ)))‖ ^ 2) ^ 2 := by ring
    _ ≤ 2 * Rect.area U * (1 + ν⁻¹ ^ 2 * (s + 2 * C) ^ 2) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (by norm_num) (Rect.area_pos U).le)
      exact (sq_le_sq₀ (by positivity) (by positivity)).mpr he1
    _ ≤ 2 * Rect.area U * (5 * s ^ 4) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (by norm_num) (Rect.area_pos U).le)
      exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hB
    _ = 50 * Rect.area U * s ^ 8 := by ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

noncomputable section

local instance positiveMassOffsetProbability (U : CellGrid.Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Integrated native cell moment at arbitrary positive coefficient. -/
theorem coordinateFourthCellMoment_le_fifty_of_inv_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * C ≤ s) :
    coordinateFourthCellMoment D G U ν hν i
      (s • EuclideanSpace.single i (1 : ℝ)) ≤ 50 * Rect.area U * s ^ 8 := by
  unfold coordinateFourthCellMoment localMinimizingFourthCellMoment
  calc
    _ ≤ ∫ _a : Environment × GridOffset U, 50 * Rect.area U * s ^ 8 ∂jointLaw D U := by
      apply integral_mono
      · exact integrable_localMinimizing_fourthCellEnergy D G U ν hν
          (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
      · exact integrable_const _
      · intro a
        apply fourthEnergy_coordinateDatum_le_fifty_of_inv_le U ν hν _ i s C _ hs hsC
        intro f
        exact hC a.1 (cellAnchor U a.2 0 + ((f.1.val : ℤ), (f.2.val : ℤ)))
    _ = 50 * Rect.area U * s ^ 8 := by simp

/-- The positive-mass `r²*sCell⁸` estimate on an actual nondegenerate square. -/
theorem coordinateFourthCellMoment_square_le_fifty_of_inv_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (N : ℕ) (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (s C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * C ≤ s) :
    coordinateFourthCellMoment D G (squareRect N hN) ν hν i
      (s • EuclideanSpace.single i (1 : ℝ)) ≤ 50 * (N : ℝ) ^ 2 * s ^ 8 := by
  rw [← area_squareRect N hN]
  exact coordinateFourthCellMoment_le_fifty_of_inv_le
    D G (squareRect N hN) ν hν i s C hC hs hsC

/-- One uniform face bound and the mass/source compatibility relation give
cell statistics for every member of a changing family. -/
theorem coordinateFourthCellMoment_changingField_square_sequence_le_fifty_of_inv_le
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (i : Axis) (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hs : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * C ≤ sCell n) (n : ℕ) :
    coordinateFourthCellMoment D (G n) (squareRect (N n) (hN n)) (ν n) (hν n) i
      (sCell n • EuclideanSpace.single i (1 : ℝ)) ≤
        50 * (N n : ℝ) ^ 2 * sCell n ^ 8 :=
  coordinateFourthCellMoment_square_le_fifty_of_inv_le
    D (G n) (N n) (hN n) (ν n) (hν n) i (sCell n) C (hC n) (hs n) (hsC n)

/-- **Positive-mass bounded-family input to the literal sextic tail.**
The actual `G n`, `ν n`, `N n` and `sCell n` occur in both the corrected
fourth-jump process and its minimizing cell moment.  Only the independently
meaningful physical-scale, radius and amplitude hypotheses remain. -/
theorem summable_and_tsum_dyadicChangingFieldError_le_sexticScale_pi_sq_positiveMassBoundedFamily
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (sCell s : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * C ≤ sCell n)
    (start : Lattice) {Cscale Cradius radiusC m : ℝ}
    (k : ℕ) (hk : 2 ≤ k) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError D G
      (fun n => squareRect (N n) (hN n)) ν hν
      (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
      (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s m) ∧
      (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError D G
        (fun n => squareRect (N n) (hN n)) ν hν
        (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
        (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s m n) ≤
        800 * m * Cscale * ((Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6)) := by
  have hsCell : ∀ n, 0 < sCell n := by
    intro n
    exact zero_lt_one.trans_le ((le_max_left 1 (ν n)⁻¹).trans (hsMass n))
  obtain ⟨he, htotal⟩ :=
    summable_and_tsum_dyadicChangingFieldError_le_sexticScale_pi_sq
      D G (fun n => squareRect (N n) (hN n)) ν hν
      (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
      (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start
      (fun n => (N n : ℝ)) sCell s
      (K := 50) (Cscale := Cscale) (m := m)
      (Cradius := Cradius) (radiusC := radiusC)
      k hk (by norm_num) hm hCradius hradiusC hsCell hs
      (fun n => coordinateFourthCellMoment_changingField_square_sequence_le_fifty_of_inv_le
        D G N hN ν hν 0 sCell C hC hsMass hsC n)
      (fun n => coordinateFourthCellMoment_changingField_square_sequence_le_fifty_of_inv_le
        D G N hN ν hν 1 sCell C hC hsMass hsC n)
      hcompare hradius hqsize
  refine ⟨he, htotal.trans_eq ?_⟩
  ring

end
end SquareIce.FullPlaneWalk
