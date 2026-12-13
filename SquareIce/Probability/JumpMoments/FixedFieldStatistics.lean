import SquareIce.Probability.JumpMoments.CellSummability
import SquareIce.Analysis.FiniteCell.GridTranspose

/-!
# Fixed-field cell statistics for the dyadic `qjump` reduction

This module proves the deterministic constant-competitor estimate for the
actual minimizing cell field. The elementary weighted `L²`-to-`L⁴`
comparison keeps the rectangle area and its half endpoint weights explicit.
A bounded finite-range covariant face field has one uniform source bound over
all rectangles and offsets. Consequently, at symmetric coefficient one and
at the paper datum `(e_i, s*e_i)`, its minimizing fourth cell moment is at
most `50 * r² * s⁸` on an `r × r` square whenever `max 1 (4*C) ≤ s`.
No changing-cutoff estimate, Moser iteration, or identification of `s` with
the paper's `s̄_r` is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

set_option maxHeartbeats 800000

namespace SquareIce.CellGrid.Rect

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The half endpoint weights give an exact weighted `L⁴`/`L²²` comparison. -/
lemma weighted_fourth_le_two_sq_second {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, (1 : ℝ) / 2 ≤ w i) (f : ι → ℝ) :
    (∑ i, w i * f i ^ 4) ≤ 2 * (∑ i, w i * f i ^ 2) ^ 2 := by
  have hw0 : ∀ i, 0 ≤ w i := fun i => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hw i)
  have hpoint : ∀ i, w i * f i ^ 4 ≤ 2 * (w i * f i ^ 2) ^ 2 := by
    intro i
    have hs : w i ≤ 2 * w i ^ 2 := by nlinarith [hw i]
    have hf : 0 ≤ f i ^ 4 := by positivity
    calc
      w i * f i ^ 4 ≤ (2 * w i ^ 2) * f i ^ 4 :=
        mul_le_mul_of_nonneg_right hs hf
      _ = 2 * (w i * f i ^ 2) ^ 2 := by ring
  calc
    (∑ i, w i * f i ^ 4) ≤ ∑ i, 2 * (w i * f i ^ 2) ^ 2 := by
      exact Finset.sum_le_sum fun i _ => hpoint i
    _ = 2 * ∑ i, (w i * f i ^ 2) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 2 * (∑ i, w i * f i ^ 2) ^ 2 := by
      gcongr
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => mul_nonneg (hw0 i) (sq_nonneg _))

lemma coordWeight_half_le {N : ℕ} (i : Fin (N + 1)) :
    (1 : ℝ) / 2 ≤ coordWeight N i := by
  unfold coordWeight
  split <;> norm_num

/-- Horizontal form of the weighted fourth-to-squared-second estimate. -/
lemma horizontalFourthEnergy_le_two_sq_horizontalEnergy (U : Rect) (F : EdgeField U) :
    horizontalFourthEnergy U F ≤ 2 * (horizontalEnergy U F) ^ 2 := by
  have h := weighted_fourth_le_two_sq_second
    (fun e : HEdge U => coordWeight U.n e.2) (fun e => coordWeight_half_le e.2)
    (fun e => F (Sum.inl e))
  simpa only [horizontalFourthEnergy, horizontalEnergy, pow_two, ← mul_assoc] using h

/-- Vertical form of the weighted fourth-to-squared-second estimate. -/
lemma verticalFourthEnergy_le_two_sq_verticalEnergy (U : Rect) (F : EdgeField U) :
    verticalFourthEnergy U F ≤ 2 * (verticalEnergy U F) ^ 2 := by
  have h := weighted_fourth_le_two_sq_second
    (fun e : VEdge U => coordWeight U.m e.1) (fun e => coordWeight_half_le e.1)
    (fun e => F (Sum.inr e))
  simpa only [verticalFourthEnergy, verticalEnergy, pow_two, ← mul_assoc] using h

/-- **Area-exact finite-cell `L⁴` estimate.** The factor two comes from the
literal half weights on coordinate endpoints; no unit-weight replacement is
made. -/
theorem fourthEnergy_le_two_area_mul_norm_pow_four (U : Rect) (F : EdgeField U) :
    fourthEnergy U F ≤ 2 * area U * ‖F‖ ^ 4 := by
  have hh := horizontalFourthEnergy_le_two_sq_horizontalEnergy U F
  have hv := verticalFourthEnergy_le_two_sq_verticalEnergy U F
  have hH := horizontalEnergy_nonneg U F
  have hV := verticalEnergy_nonneg U F
  have hsum : horizontalFourthEnergy U F + verticalFourthEnergy U F ≤
      2 * (horizontalEnergy U F + verticalEnergy U F) ^ 2 := by
    nlinarith [mul_nonneg hH hV]
  have ha : 0 ≤ (area U)⁻¹ := inv_nonneg.mpr (area_pos U).le
  have hscaled := mul_le_mul_of_nonneg_left hsum ha
  have hnorm : ‖F‖ ^ 2 = (area U)⁻¹ *
      (horizontalEnergy U F + verticalEnergy U F) := by
    rw [norm_sq_eq_unnormalizedEnergy, unnormalizedEnergy_eq]
  calc
    fourthEnergy U F = (area U)⁻¹ *
        (horizontalFourthEnergy U F + verticalFourthEnergy U F) := rfl
    _ ≤ (area U)⁻¹ * (2 * (horizontalEnergy U F + verticalEnergy U F) ^ 2) := hscaled
    _ = 2 * area U * ‖F‖ ^ 4 := by
      rw [show ‖F‖ ^ 4 = (‖F‖ ^ 2) ^ 2 by ring, hnorm]
      field_simp [area_ne_zero U]

end SquareIce.CellGrid.Rect

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open InfiniteVolume

noncomputable section

/-- Minimality against the zero, hence constant, variation controls the primal
part of the actual cell minimizer by its constant datum/source energy. -/
theorem localMinimizer_primal_energy_le_constantTrial (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (g : Rect.Face U → ℝ) (P : Datum2) :
    ν * ‖WithLp.fst (localPrimalMinimizer U ν hν g P)‖ ^ 2 ≤
      ν * ‖WithLp.fst P‖ ^ 2 + ν⁻¹ *
        ‖datumConstant U (WithLp.snd P) - Rect.streamOperator U g
          (datumConstant U (WithLp.fst P))‖ ^ 2 := by
  have h := primalMinimizer_energy_le ν hν (Rect.streamOperator U g)
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) P 0
    (pairSubspace (Rect.potZero U) (Rect.solZero U)).zero_mem
  simp only [add_zero] at h
  change FiniteCell.streamEnergy ν (Rect.streamOperator U g)
    (localPrimalMinimizer U ν hν g P) ≤ _ at h
  unfold FiniteCell.streamEnergy at h
  change ν * ‖WithLp.fst (localPrimalMinimizer U ν hν g P)‖ ^ 2 +
      ν⁻¹ * ‖WithLp.snd (localPrimalMinimizer U ν hν g P) -
        Rect.streamOperator U g (WithLp.fst (localPrimalMinimizer U ν hν g P))‖ ^ 2 ≤
    ν * ‖datumConstant U (WithLp.fst P)‖ ^ 2 + ν⁻¹ *
      ‖datumConstant U (WithLp.snd P) - Rect.streamOperator U g
        (datumConstant U (WithLp.fst P))‖ ^ 2 at h
  rw [FiniteCell.Response.Grid.datumConstant_norm_sq] at h
  have hres : 0 ≤ ν⁻¹ * ‖WithLp.snd (localPrimalMinimizer U ν hν g P) -
      Rect.streamOperator U g (WithLp.fst (localPrimalMinimizer U ν hν g P))‖ ^ 2 := by
    positivity
  change ν * ‖WithLp.fst (localPrimalMinimizer U ν hν g P)‖ ^ 2 + _ ≤ _ at h
  exact (le_add_of_nonneg_right hres).trans h

/-- Symmetric-coefficient form of the constant-competitor estimate. -/
theorem localGradient_norm_sq_le_datum_add_source_at_one (U : Rect)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    ‖localGradient U 1 one_pos g P‖ ^ 2 ≤
      ‖WithLp.fst P‖ ^ 2 + ‖datumConstant U (WithLp.snd P) -
        Rect.streamOperator U g (datumConstant U (WithLp.fst P))‖ ^ 2 := by
  simpa only [localGradient, inv_one, one_mul] using
    localMinimizer_primal_energy_le_constantTrial U 1 one_pos g P

/-- Every bounded finite-range covariant face field has one absolute bound at
all lattice points. Translation covariance moves the bound from the origin. -/
theorem exists_uniform_abs_faceField_bound (G : FiniteRangeFaceField) :
    ∃ C : ℝ, ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C := by
  obtain ⟨C, hC⟩ := G.data.bound_comp (fun H : Lattice → ℝ => H 0)
  refine ⟨C, fun ω x => ?_⟩
  have h := hC (translate x ω)
  simpa only [Real.norm_eq_abs, G.covariant, zero_add] using h

/-- The unit constant field has norm one on every weighted rectangle. -/
lemma datumConstant_coordinate_norm (U : Rect) (i : Axis) :
    ‖datumConstant U (EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
  have h := FiniteCell.Response.Grid.datumConstant_norm_sq U
    (EuclideanSpace.single i (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, one_pow] at h
  nlinarith [norm_nonneg (datumConstant U (EuclideanSpace.single i (1 : ℝ)))]

/-- A uniform face bound controls the stream source at a coordinate datum. -/
theorem streamOperator_coordinate_le (U : Rect) (g : Rect.Face U → ℝ)
    (i : Axis) (C : ℝ) (hg : ∀ x, |g x| ≤ C) :
    ‖Rect.streamOperator U g
      (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ ≤ 2 * C := by
  have h := Rect.streamOperator_norm_apply_le U g
    (datumConstant U (EuclideanSpace.single i (1 : ℝ))) hg
  rw [datumConstant_coordinate_norm, mul_one] at h
  exact h

/-- The sharper quartic conclusion of the existing deterministic constant
competitor. Minimality is used only to control the actual minimizing field. -/
theorem fourthEnergy_coordinateDatum_at_one_le_fifty_sq (U : Rect)
    (g : Rect.Face U → ℝ) (i : Axis) (s C : ℝ)
    (hg : ∀ x, |g x| ≤ C) (hs : 1 ≤ s) (hsC : 2 * C ≤ s) :
    Rect.fourthEnergy U (localGradient U 1 one_pos g
      (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) ≤
        50 * Rect.area U * s ^ 4 := by
  have hK := streamOperator_coordinate_le U g i C hg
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
  have hsrcSq := pow_le_pow_left₀ (norm_nonneg _) hsrc 2
  have hsum : (s + 2 * C) ^ 2 ≤ (s + s) ^ 2 :=
    pow_le_pow_left₀ ((norm_nonneg _).trans hsrc) (add_le_add_right hsC s) 2
  have hB : 1 + (s + 2 * C) ^ 2 ≤ 5 * s ^ 2 := by
    have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
    linarith only [hsum, hs2]
  have he1 := he.trans ((add_le_add_right hsrcSq 1).trans hB)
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
    _ ≤ 2 * Rect.area U * (5 * s ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) he1 2)
        (mul_nonneg (by norm_num) (Rect.area_pos U).le)
    _ = 50 * Rect.area U * s ^ 4 := by ring

/-- **Deterministic fixed-source `qmom` estimate at coefficient one.** The
constant competitor gives the full minimizing field, not merely its corrector.
The right side has the paper's `r²*s⁸` form after specializing to a square. -/
theorem fourthEnergy_coordinateDatum_at_one_le_fifty (U : Rect)
    (g : Rect.Face U → ℝ) (i : Axis) (s C : ℝ)
    (hg : ∀ x, |g x| ≤ C) (hs : 1 ≤ s) (hsC : 2 * C ≤ s) :
    Rect.fourthEnergy U (localGradient U 1 one_pos g
      (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) ≤
        50 * Rect.area U * s ^ 8 := by
  refine (fourthEnergy_coordinateDatum_at_one_le_fifty_sq U g i s C hg hs hsC).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : (4 : ℕ) ≤ 8))
    (mul_nonneg (by norm_num) (Rect.area_pos U).le)

/-- The local stream bound transported to any actual finite-range cell datum. -/
theorem streamOperator_fieldCellFaceData_coordinate_le
    (G : FiniteRangeFaceField) (C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (U : Rect) (a : Environment × GridOffset U) (i : Axis) :
    ‖Rect.streamOperator U (fieldCellFaceData G U a 0)
      (datumConstant U (EuclideanSpace.single i (1 : ℝ)))‖ ≤ 2 * C := by
  apply streamOperator_coordinate_le
  intro f
  exact hC a.1 (cellAnchor U a.2 0 + ((f.1.val : ℤ), (f.2.val : ℤ)))

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

noncomputable section

local instance fixedFieldOffsetProbability (U : CellGrid.Rect) :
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

/-- **Integrated fixed-field scalar cell estimate.** The constant is uniform
in the stationary law, rectangle, offset and square scale. -/
theorem coordinateFourthCellMoment_at_one_le_fifty (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (i : Axis)
    (s C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hs : 1 ≤ s) (hsC : 2 * C ≤ s) :
    coordinateFourthCellMoment D G U 1 one_pos i
      (s • EuclideanSpace.single i (1 : ℝ)) ≤ 50 * Rect.area U * s ^ 8 := by
  refine (coordinateFourthCellMoment_at_one_le_fifty_sq D G U i s C hC hs hsC).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : (4 : ℕ) ≤ 8))
    (mul_nonneg (by norm_num) (Rect.area_pos U).le)

/-- Area of the literal square used below, with no dyadic or triadic change
of spatial normalization. -/
lemma area_squareRect (N : ℕ) (hN : 0 < N) :
    Rect.area (squareRect N hN) = (N : ℝ) ^ 2 := by
  simp [squareRect, Rect.area, pow_two]

/-- The `r²*s⁸` bound on an actual nondegenerate square cell. -/
theorem coordinateFourthCellMoment_square_at_one_le_fifty (D : StationaryModel)
    (G : FiniteRangeFaceField) (N : ℕ) (hN : 0 < N) (i : Axis)
    (s C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hs : 1 ≤ s) (hsC : 2 * C ≤ s) :
    coordinateFourthCellMoment D G (squareRect N hN) 1 one_pos i
      (s • EuclideanSpace.single i (1 : ℝ)) ≤ 50 * (N : ℝ) ^ 2 * s ^ 8 := by
  rw [← area_squareRect N hN]
  exact coordinateFourthCellMoment_at_one_le_fifty D G (squareRect N hN) i s C hC hs hsC

/-- A fixed-field, coefficient-one sufficient condition for the scalar
`qjump` hypotheses on a sequence of square cells. -/
theorem coordinateFourthCellMoment_square_sequence_le_fifty (D : StationaryModel)
    (G : FiniteRangeFaceField) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (i : Axis)
    (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * C ≤ sCell n) (n : ℕ) :
    coordinateFourthCellMoment D G (squareRect (N n) (hN n)) 1 one_pos i
      (sCell n • EuclideanSpace.single i (1 : ℝ)) ≤
        50 * (N n : ℝ) ^ 2 * sCell n ^ 8 :=
  coordinateFourthCellMoment_square_at_one_le_fifty D G (N n) (hN n) i
    (sCell n) C hC (hsCell n) (hsC n)

/-- **Dyadic `qjump` summability with proved scalar statistics.** The only
remaining statistical inputs are the time/cell-scale comparison and the
explicit scalar scale series.  The fixed face field and its source-to-`sCell`
condition are arguments, not silently identified with the paper's changing
cutoff sequence. -/
theorem summable_and_tsum_dyadicCoordinateCorrectedFourthJumpError_fixedField
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (sCell s : ℕ → ℝ) (C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hsCell : ∀ n, 1 ≤ sCell n) (hsC : ∀ n, 2 * C ≤ sCell n)
    (start : Lattice) {Cscale m : ℝ} (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hscale : Summable fun n => (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) :
    Summable (dyadicCoordinateCorrectedFourthJumpError D G
      (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
      (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
      (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s m) ∧
      (∑' n, dyadicCoordinateCorrectedFourthJumpError D G
        (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
        (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
        (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start s m n) ≤
        800 * m * Cscale *
          (∑' n, (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n) := by
  obtain ⟨he, htotal⟩ :=
    summable_and_tsum_dyadicCoordinateCorrectedFourthJumpError_le_paperScale
      D G (fun n => squareRect (N n) (hN n)) (fun _ => 1) (fun _ => one_pos)
      (fun n => sCell n • EuclideanSpace.single 0 (1 : ℝ))
      (fun n => sCell n • EuclideanSpace.single 1 (1 : ℝ)) start
      (fun n => (N n : ℝ)) sCell s (K := 50) (Cscale := Cscale) (m := m)
      (by norm_num) hm hs
      (fun n => coordinateFourthCellMoment_square_sequence_le_fifty
        D G N hN 0 sCell C hC hsCell hsC n)
      (fun n => coordinateFourthCellMoment_square_sequence_le_fifty
        D G N hN 1 sCell C hC hsCell hsC n)
      hcompare hscale
  refine ⟨he, htotal.trans_eq ?_⟩
  ring

end
end SquareIce.FullPlaneWalk
