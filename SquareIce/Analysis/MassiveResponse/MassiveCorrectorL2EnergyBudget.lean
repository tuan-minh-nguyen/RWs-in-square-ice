import SquareIce.InfiniteVolume.MassiveSourceFaceL2

/-!
# Improved exact `L²` energy budget for the genuine massive correctors

For every supplied phase-augmented `StationaryModel`, the existing resolvent
energy identity is combined with the exact `PiLp 2` squared-norm formula.
The two diagonal differences each use only a pair of face entries, so Cauchy's
inequality gives a better bound than summing four entrywise estimates.

The resulting constant is four, both for the whole face corrector (`eq:mul1`
at `p = 2`) and for `sqrt μ` times the scalar corrector (`eq:mul2` at `p = 2`).
No raw convolution, cutoff, or transference assertion is used here.  These are
unconditional action-space estimates, but they make no claim away from `p = 2`
and do not prove either `thm:main` or `qip`.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveHeat SquareIce.MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

/-- The elementary squared Cauchy bound in any normed additive group. -/
lemma norm_add_sq_le_two_mul_sq {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_add_le x y
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma inv_faceScale_sq : (SquareIce.Stream.faceScale⁻¹) ^ 2 = 2 := by
  have hs := SquareIce.Stream.faceScale_sq
  have hn : SquareIce.Stream.faceScale ≠ 0 := by
    unfold SquareIce.Stream.faceScale
    positivity
  field_simp [hn]
  nlinarith

/-- The plus diagonal has squared norm at most four times the full face
vector's squared norm. -/
lemma norm_diagonalPlus_sq_le_four (D : StationaryModel) (v : phaseH D) :
    ‖diagonalPlus D v‖ ^ 2 ≤ 4 * ‖phaseFaceMap D v‖ ^ 2 := by
  have hpair := norm_add_sq_le_two_mul_sq (phaseFaceMap D v 0) (phaseFaceMap D v 1)
  have hv : ‖phaseFaceMap D v 0‖ ^ 2 + ‖phaseFaceMap D v 1‖ ^ 2 ≤
      ‖phaseFaceMap D v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    nlinarith [sq_nonneg ‖phaseFaceMap D v 2‖, sq_nonneg ‖phaseFaceMap D v 3‖]
  rw [diagonalPlus_eq_faceCombination, norm_smul, norm_inv,
    complex_norm_faceScale, mul_pow]
  calc
    (SquareIce.Stream.faceScale⁻¹) ^ 2 * ‖phaseFaceMap D v 0 + phaseFaceMap D v 1‖ ^ 2 ≤
        (SquareIce.Stream.faceScale⁻¹) ^ 2 *
          (2 * (‖phaseFaceMap D v 0‖ ^ 2 + ‖phaseFaceMap D v 1‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hpair (sq_nonneg _)
    _ ≤ (SquareIce.Stream.faceScale⁻¹) ^ 2 * (2 * ‖phaseFaceMap D v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) (sq_nonneg _)
    _ = 4 * ‖phaseFaceMap D v‖ ^ 2 := by rw [inv_faceScale_sq]; ring

/-- The corresponding estimate for the minus diagonal. -/
lemma norm_diagonalMinus_sq_le_four (D : StationaryModel) (v : phaseH D) :
    ‖diagonalMinus D v‖ ^ 2 ≤ 4 * ‖phaseFaceMap D v‖ ^ 2 := by
  have hpair := norm_add_sq_le_two_mul_sq (phaseFaceMap D v 0) (phaseFaceMap D v 3)
  have hv : ‖phaseFaceMap D v 0‖ ^ 2 + ‖phaseFaceMap D v 3‖ ^ 2 ≤
      ‖phaseFaceMap D v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    nlinarith [sq_nonneg ‖phaseFaceMap D v 1‖, sq_nonneg ‖phaseFaceMap D v 2‖]
  rw [diagonalMinus_eq_faceCombination, norm_smul, norm_neg, norm_inv,
    complex_norm_faceScale, mul_pow]
  calc
    (SquareIce.Stream.faceScale⁻¹) ^ 2 * ‖phaseFaceMap D v 0 + phaseFaceMap D v 3‖ ^ 2 ≤
        (SquareIce.Stream.faceScale⁻¹) ^ 2 *
          (2 * (‖phaseFaceMap D v 0‖ ^ 2 + ‖phaseFaceMap D v 3‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hpair (sq_nonneg _)
    _ ≤ (SquareIce.Stream.faceScale⁻¹) ^ 2 * (2 * ‖phaseFaceMap D v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) (sq_nonneg _)
    _ = 4 * ‖phaseFaceMap D v‖ ^ 2 := by rw [inv_faceScale_sq]; ring

lemma norm_diagonalPlus_le_two (D : StationaryModel) (v : phaseH D) :
    ‖diagonalPlus D v‖ ≤ 2 * ‖phaseFaceMap D v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).1
  have hs := norm_diagonalPlus_sq_le_four D v
  nlinarith

lemma norm_diagonalMinus_le_two (D : StationaryModel) (v : phaseH D) :
    ‖diagonalMinus D v‖ ≤ 2 * ‖phaseFaceMap D v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).1
  have hs := norm_diagonalMinus_sq_le_four D v
  nlinarith

/-- The complete massive energy of the first resolvent corrector is bounded
by its face norm, with coefficient four. -/
lemma massiveEnergyOne_le_four (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (ψ : phaseH D) :
    let u := streamCorrectorOne D 2 μ ψ
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 ≤
      4 * ‖phaseFaceMap D u‖ * ‖ψ‖ := by
  let u := streamCorrectorOne D 2 μ ψ
  have hres := phaseFaceMassiveOperator_streamCorrectorOne D hμ ψ
  have he := norm_sq_face_add_mass_eq_re_inner D hres
  rw [inner_phaseForcingOne_eq_diagonals] at he
  have hr : re (⟪diagonalMinus D u, ψ⟫_ℂ + ⟪diagonalPlus D u, ψ⟫_ℂ) ≤
      (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by
    calc
      re (⟪diagonalMinus D u, ψ⟫_ℂ + ⟪diagonalPlus D u, ψ⟫_ℂ) ≤
          ‖⟪diagonalMinus D u, ψ⟫_ℂ + ⟪diagonalPlus D u, ψ⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖⟪diagonalMinus D u, ψ⟫_ℂ‖ + ‖⟪diagonalPlus D u, ψ⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖diagonalMinus D u‖ * ‖ψ‖ + ‖diagonalPlus D u‖ * ‖ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by ring
  calc
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 =
        re (⟪diagonalMinus D u, ψ⟫_ℂ + ⟪diagonalPlus D u, ψ⟫_ℂ) := he
    _ ≤ (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := hr
    _ ≤ (2 * ‖phaseFaceMap D u‖ + 2 * ‖phaseFaceMap D u‖) * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right
        (add_le_add (norm_diagonalMinus_le_two D u) (norm_diagonalPlus_le_two D u))
        (norm_nonneg _)
    _ = 4 * ‖phaseFaceMap D u‖ * ‖ψ‖ := by ring

/-- The complete massive energy of the second resolvent corrector. -/
lemma massiveEnergyTwo_le_four (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (ψ : phaseH D) :
    let u := streamCorrectorTwo D 2 μ ψ
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 ≤
      4 * ‖phaseFaceMap D u‖ * ‖ψ‖ := by
  let u := streamCorrectorTwo D 2 μ ψ
  have hres := phaseFaceMassiveOperator_streamCorrectorTwo D hμ ψ
  have he := norm_sq_face_add_mass_eq_re_inner D hres
  rw [inner_phaseForcingTwo_eq_diagonals] at he
  have hr : re (⟪diagonalMinus D u, ψ⟫_ℂ - ⟪diagonalPlus D u, ψ⟫_ℂ) ≤
      (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by
    calc
      re (⟪diagonalMinus D u, ψ⟫_ℂ - ⟪diagonalPlus D u, ψ⟫_ℂ) ≤
          ‖⟪diagonalMinus D u, ψ⟫_ℂ - ⟪diagonalPlus D u, ψ⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖⟪diagonalMinus D u, ψ⟫_ℂ‖ + ‖⟪diagonalPlus D u, ψ⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖diagonalMinus D u‖ * ‖ψ‖ + ‖diagonalPlus D u‖ * ‖ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by ring
  calc
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 =
        re (⟪diagonalMinus D u, ψ⟫_ℂ - ⟪diagonalPlus D u, ψ⟫_ℂ) := he
    _ ≤ (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := hr
    _ ≤ (2 * ‖phaseFaceMap D u‖ + 2 * ‖phaseFaceMap D u‖) * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right
        (add_le_add (norm_diagonalMinus_le_two D u) (norm_diagonalPlus_le_two D u))
        (norm_nonneg _)
    _ = 4 * ‖phaseFaceMap D u‖ * ‖ψ‖ := by ring

lemma massiveEnergyOne_le_sixteen (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (ψ : phaseH D) :
    let u := streamCorrectorOne D 2 μ ψ
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 ≤ 16 * ‖ψ‖ ^ 2 := by
  let u := streamCorrectorOne D 2 μ ψ
  have he := massiveEnergyOne_le_four D hμ ψ
  have hs : ‖phaseFaceMap D u‖ ^ 2 ≤ 4 * ‖phaseFaceMap D u‖ * ‖ψ‖ :=
    (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _))).trans he
  have ha : ‖phaseFaceMap D u‖ ≤ 4 * ‖ψ‖ := by
    have hh := le_four_mul_of_sq_le (a := ‖phaseFaceMap D u‖) (c := 1) (b := ‖ψ‖)
      (norm_nonneg _) (by norm_num) (norm_nonneg _) (by simpa using hs)
    simpa using hh
  calc
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 ≤ 4 * ‖phaseFaceMap D u‖ * ‖ψ‖ := he
    _ ≤ 4 * (4 * ‖ψ‖) * ‖ψ‖ := by gcongr
    _ = 16 * ‖ψ‖ ^ 2 := by ring

lemma massiveEnergyTwo_le_sixteen (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (ψ : phaseH D) :
    let u := streamCorrectorTwo D 2 μ ψ
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 ≤ 16 * ‖ψ‖ ^ 2 := by
  let u := streamCorrectorTwo D 2 μ ψ
  have he := massiveEnergyTwo_le_four D hμ ψ
  have hs : ‖phaseFaceMap D u‖ ^ 2 ≤ 4 * ‖phaseFaceMap D u‖ * ‖ψ‖ :=
    (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _))).trans he
  have ha : ‖phaseFaceMap D u‖ ≤ 4 * ‖ψ‖ := by
    have hh := le_four_mul_of_sq_le (a := ‖phaseFaceMap D u‖) (c := 1) (b := ‖ψ‖)
      (norm_nonneg _) (by norm_num) (norm_nonneg _) (by simpa using hs)
    simpa using hh
  calc
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 ≤ 4 * ‖phaseFaceMap D u‖ * ‖ψ‖ := he
    _ ≤ 4 * (4 * ‖ψ‖) * ‖ψ‖ := by gcongr
    _ = 16 * ‖ψ‖ ^ 2 := by ring

/-- **Actual mass-uniform `L²` `eq:mul1` estimate, first corrector.**
The constant four improves the pre-existing `4 / faceScale = 4 * sqrt 2`. -/
theorem norm_phaseFaceMap_streamCorrectorOne_le_four
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMap D (streamCorrectorOne D 2 μ ψ)‖ ≤ 4 * ‖ψ‖ := by
  have he := massiveEnergyOne_le_sixteen D hμ ψ
  have hs := (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _))).trans he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).1
  nlinarith

/-- The corresponding actual second-corrector `L²` face estimate. -/
theorem norm_phaseFaceMap_streamCorrectorTwo_le_four
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMap D (streamCorrectorTwo D 2 μ ψ)‖ ≤ 4 * ‖ψ‖ := by
  have he := massiveEnergyTwo_le_sixteen D hμ ψ
  have hs := (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _))).trans he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).1
  nlinarith

/-- **Actual mass-scaled scalar `L²` estimate, first corrector.** -/
theorem sqrt_mass_mul_norm_streamCorrectorOne_le_four
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    Real.sqrt μ * ‖streamCorrectorOne D 2 μ ψ‖ ≤ 4 * ‖ψ‖ := by
  have he := massiveEnergyOne_le_sixteen D hμ ψ
  have hm : μ * ‖streamCorrectorOne D 2 μ ψ‖ ^ 2 ≤ 16 * ‖ψ‖ ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans he
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (by norm_num) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt hμ.le]
  nlinarith

/-- The corresponding mass-scaled scalar estimate for the second corrector. -/
theorem sqrt_mass_mul_norm_streamCorrectorTwo_le_four
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    Real.sqrt μ * ‖streamCorrectorTwo D 2 μ ψ‖ ≤ 4 * ‖ψ‖ := by
  have he := massiveEnergyTwo_le_sixteen D hμ ψ
  have hm : μ * ‖streamCorrectorTwo D 2 μ ψ‖ ^ 2 ≤ 16 * ‖ψ‖ ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans he
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (by norm_num) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt hμ.le]
  nlinarith

/-- Unscaled `eq:mul2` form at `p = 2`, with the explicit mass inverse square
root and constant four. -/
theorem norm_streamCorrectorOne_two_le_four_inv_sqrt_mass
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖streamCorrectorOne D 2 μ ψ‖ ≤ 4 * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  have hs := sqrt_mass_mul_norm_streamCorrectorOne_le_four D hμ ψ
  have hpos : Real.sqrt μ ≠ 0 := Real.sqrt_ne_zero'.2 hμ
  calc
    ‖streamCorrectorOne D 2 μ ψ‖ = (Real.sqrt μ)⁻¹ *
        (Real.sqrt μ * ‖streamCorrectorOne D 2 μ ψ‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    _ ≤ (Real.sqrt μ)⁻¹ * (4 * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = 4 * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by ring

/-- The corresponding unscaled `L²` `eq:mul2` form for the second corrector. -/
theorem norm_streamCorrectorTwo_two_le_four_inv_sqrt_mass
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖streamCorrectorTwo D 2 μ ψ‖ ≤ 4 * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  have hs := sqrt_mass_mul_norm_streamCorrectorTwo_le_four D hμ ψ
  have hpos : Real.sqrt μ ≠ 0 := Real.sqrt_ne_zero'.2 hμ
  calc
    ‖streamCorrectorTwo D 2 μ ψ‖ = (Real.sqrt μ)⁻¹ *
        (Real.sqrt μ * ‖streamCorrectorTwo D 2 μ ψ‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    _ ≤ (Real.sqrt μ)⁻¹ * (4 * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = 4 * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2
