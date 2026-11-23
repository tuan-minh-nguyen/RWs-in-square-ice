import SquareIce.InfiniteVolume.MassiveStreamGradientCoefficients

/-!
# Mass-uniform energy bounds for the actual phase-face correctors

This module works on the genuine checkerboard-phase-augmented Hilbert space.
It uses the resolvent equation and the exact `D*D` Gram normalization, not
transference from the lattice and not a finite-`ℓ¹` kernel estimate.  The
constant obtained here is deliberately explicit and larger than necessary;
only a mass-uniform `L²` estimate is claimed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier

noncomputable section

/-- `D₊` is the normalized sum of the first two actual face components. -/
theorem diagonalPlus_eq_faceCombination (D : StationaryModel) (v : phaseH D) :
    diagonalPlus D v = (SquareIce.Stream.faceScale : ℂ)⁻¹ •
      (phaseFaceMap D v 0 + phaseFaceMap D v 1) := by
  have hc : (SquareIce.Stream.faceScale : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by unfold SquareIce.Stream.faceScale; positivity)
  simp only [diagonalPlus, phaseFaceMap_apply, phaseComponent, phaseDifference,
    ContinuousLinearMap.sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_add, smul_smul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [inv_mul_cancel₀ hc]
  simp only [one_smul, map_sub]
  change phaseTranslate D (step 0 + step 1) v - v =
    phaseTranslate D (step 0) v - v +
      (phaseTranslate D (step 0) (phaseTranslate D (step 1) v) -
        phaseTranslate D (step 0) v)
  rw [← ContinuousLinearMap.comp_apply, phaseTranslate_comp]
  abel

/-- `D₋` is the negative normalized sum of the zeroth and third actual face
components, with the sign forced by the literal face convention. -/
theorem diagonalMinus_eq_faceCombination (D : StationaryModel) (v : phaseH D) :
    diagonalMinus D v = -(SquareIce.Stream.faceScale : ℂ)⁻¹ •
      (phaseFaceMap D v 0 + phaseFaceMap D v 3) := by
  have hc : (SquareIce.Stream.faceScale : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by unfold SquareIce.Stream.faceScale; positivity)
  simp only [diagonalMinus, phaseFaceMap_apply, phaseComponent, phaseDifference,
    ContinuousLinearMap.sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_add, smul_smul, Matrix.cons_val_zero,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [neg_mul, mul_neg, inv_mul_cancel₀ hc, neg_smul, one_smul]
  change phaseTranslate D (step 1) v - phaseTranslate D (step 0) v =
    -(phaseTranslate D (step 0) v - v) + - -(phaseTranslate D (step 1) v - v)
  abel

/-- A diagonal difference is bounded by the full actual face vector, with the
inverse square-root normalization made explicit. -/
theorem norm_diagonalPlus_le_two_inv_faceScale (D : StationaryModel) (v : phaseH D) :
    ‖diagonalPlus D v‖ ≤ 2 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D v‖ := by
  rw [diagonalPlus_eq_faceCombination]
  calc
    ‖(SquareIce.Stream.faceScale : ℂ)⁻¹ •
        (phaseFaceMap D v 0 + phaseFaceMap D v 1)‖ =
        ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          ‖phaseFaceMap D v 0 + phaseFaceMap D v 1‖ := norm_smul _ _
    _ ≤ ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        (‖phaseFaceMap D v 0‖ + ‖phaseFaceMap D v 1‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        (2 * ‖phaseFaceMap D v‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      linarith [PiLp.norm_apply_le (phaseFaceMap D v) 0,
        PiLp.norm_apply_le (phaseFaceMap D v) 1]
    _ = 2 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D v‖ := by
      rw [norm_inv, complex_norm_faceScale]
      ring

/-- The same face-vector bound for the other diagonal difference. -/
theorem norm_diagonalMinus_le_two_inv_faceScale (D : StationaryModel) (v : phaseH D) :
    ‖diagonalMinus D v‖ ≤ 2 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D v‖ := by
  rw [diagonalMinus_eq_faceCombination]
  calc
    ‖-(SquareIce.Stream.faceScale : ℂ)⁻¹ •
        (phaseFaceMap D v 0 + phaseFaceMap D v 3)‖ =
        ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          ‖phaseFaceMap D v 0 + phaseFaceMap D v 3‖ := by
      rw [norm_smul, norm_neg]
    _ ≤ ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        (‖phaseFaceMap D v 0‖ + ‖phaseFaceMap D v 3‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
        (2 * ‖phaseFaceMap D v‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      linarith [PiLp.norm_apply_le (phaseFaceMap D v) 0,
        PiLp.norm_apply_le (phaseFaceMap D v) 3]
    _ = 2 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D v‖ := by
      rw [norm_inv, complex_norm_faceScale]
      ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier

noncomputable section

lemma inner_phaseDirichlet_eq_face (D : StationaryModel) (u : phaseH D) :
    ⟪u, phaseDirichlet D 2 u⟫_ℂ = ⟪phaseFaceMap D u, phaseFaceMap D u⟫_ℂ := by
  rw [← phaseFaceMap_adjoint_comp_eq_phaseDirichlet (D := D)]
  exact (phaseFaceMap D).adjoint_inner_right u (phaseFaceMap D u)

lemma inner_phaseForcingOne_eq_diagonals (D : StationaryModel) (u ψ : phaseH D) :
    ⟪u, phaseForcingOne D 2 ψ⟫_ℂ =
      ⟪diagonalMinus D u, ψ⟫_ℂ + ⟪diagonalPlus D u, ψ⟫_ℂ := by
  rw [phaseForcingOne_eq_adjoints]
  simp only [add_apply, inner_add_right,
    (diagonalMinus D).adjoint_inner_right, (diagonalPlus D).adjoint_inner_right]

lemma inner_phaseForcingTwo_eq_diagonals (D : StationaryModel) (u ψ : phaseH D) :
    ⟪u, phaseForcingTwo D 2 ψ⟫_ℂ =
      ⟪diagonalMinus D u, ψ⟫_ℂ - ⟪diagonalPlus D u, ψ⟫_ℂ := by
  rw [phaseForcingTwo_eq_adjoints]
  simp only [sub_apply, inner_sub_right,
    (diagonalMinus D).adjoint_inner_right, (diagonalPlus D).adjoint_inner_right]

lemma norm_sq_face_add_mass_eq_re_inner (D : StationaryModel) {μ : ℝ} {u v : phaseH D}
    (hres : phaseFaceMassiveOperator D μ u = v) :
    ‖phaseFaceMap D u‖ ^ 2 + μ * ‖u‖ ^ 2 = re ⟪u, v⟫_ℂ := by
  have hL : phaseFaceMassiveOperator D μ u = (μ : ℂ) • u + phaseDirichlet D 2 u := by
    simp only [phaseFaceMassiveOperator, add_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    rw [phaseFaceMap_adjoint_comp_eq_phaseDirichlet]
  rw [← hres, hL, inner_add_right, inner_smul_right, inner_phaseDirichlet_eq_face]
  simp [map_add]; norm_cast; ring

lemma sq_norm_phaseFaceMap_le_of_forcingOne (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (u ψ : phaseH D) (hres : phaseFaceMassiveOperator D μ u = phaseForcingOne D 2 ψ) :
    ‖phaseFaceMap D u‖ ^ 2 ≤
      (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by
  have he := norm_sq_face_add_mass_eq_re_inner D hres
  rw [inner_phaseForcingOne_eq_diagonals] at he
  have hr : re (⟪diagonalMinus D u, ψ⟫_ℂ + ⟪diagonalPlus D u, ψ⟫_ℂ) ≤
      (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by
    calc
      re (⟪diagonalMinus D u, ψ⟫_ℂ + ⟪diagonalPlus D u, ψ⟫_ℂ) ≤
          ‖⟪diagonalMinus D u, ψ⟫_ℂ + ⟪diagonalPlus D u, ψ⟫_ℂ‖ :=
        RCLike.re_le_norm _
      _ ≤ ‖⟪diagonalMinus D u, ψ⟫_ℂ‖ + ‖⟪diagonalPlus D u, ψ⟫_ℂ‖ :=
        norm_add_le _ _
      _ ≤ ‖diagonalMinus D u‖ * ‖ψ‖ + ‖diagonalPlus D u‖ * ‖ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by ring
  nlinarith [norm_nonneg u, norm_nonneg (phaseFaceMap D u), sq_nonneg ‖u‖]

lemma sq_norm_phaseFaceMap_le_of_forcingTwo (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (u ψ : phaseH D) (hres : phaseFaceMassiveOperator D μ u = phaseForcingTwo D 2 ψ) :
    ‖phaseFaceMap D u‖ ^ 2 ≤
      (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by
  have he := norm_sq_face_add_mass_eq_re_inner D hres
  rw [inner_phaseForcingTwo_eq_diagonals] at he
  have hr : re (⟪diagonalMinus D u, ψ⟫_ℂ - ⟪diagonalPlus D u, ψ⟫_ℂ) ≤
      (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by
    calc
      re (⟪diagonalMinus D u, ψ⟫_ℂ - ⟪diagonalPlus D u, ψ⟫_ℂ) ≤
          ‖⟪diagonalMinus D u, ψ⟫_ℂ - ⟪diagonalPlus D u, ψ⟫_ℂ‖ :=
        RCLike.re_le_norm _
      _ ≤ ‖⟪diagonalMinus D u, ψ⟫_ℂ‖ + ‖⟪diagonalPlus D u, ψ⟫_ℂ‖ :=
        norm_sub_le _ _
      _ ≤ ‖diagonalMinus D u‖ * ‖ψ‖ + ‖diagonalPlus D u‖ * ‖ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := by ring
  nlinarith [norm_nonneg u, norm_nonneg (phaseFaceMap D u), sq_nonneg ‖u‖]

lemma le_four_mul_of_sq_le {a c b : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hb : 0 ≤ b)
    (h : a ^ 2 ≤ 4 * c * a * b) : a ≤ 4 * c * b := by
  rcases ha.eq_or_lt with rfl | ha
  · positivity
  refine le_of_mul_le_mul_right ?_ ha
  nlinarith


def massiveSourceFaceL2Constant : ℝ := 4 * (SquareIce.Stream.faceScale)⁻¹

lemma massiveSourceFaceL2Constant_pos : 0 < massiveSourceFaceL2Constant := by
  unfold massiveSourceFaceL2Constant SquareIce.Stream.faceScale
  positivity

lemma norm_phaseFaceMap_streamCorrectorOne_le (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMap D (streamCorrectorOne D 2 μ ψ)‖ ≤ massiveSourceFaceL2Constant * ‖ψ‖ := by
  let u := streamCorrectorOne D 2 μ ψ
  have hs := sq_norm_phaseFaceMap_le_of_forcingOne D hμ u ψ (phaseFaceMassiveOperator_streamCorrectorOne D hμ ψ)
  have hdM := norm_diagonalMinus_le_two_inv_faceScale D u
  have hdP := norm_diagonalPlus_le_two_inv_faceScale D u
  have hs' : ‖phaseFaceMap D u‖ ^ 2 ≤
      4 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D u‖ * ‖ψ‖ := by
    calc
      ‖phaseFaceMap D u‖ ^ 2 ≤
          (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := hs
      _ ≤ (4 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D u‖) * ‖ψ‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        linarith
      _ = 4 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D u‖ * ‖ψ‖ := by ring
  exact le_four_mul_of_sq_le (norm_nonneg _) (by unfold SquareIce.Stream.faceScale; positivity)
    (norm_nonneg _) hs'

lemma norm_phaseFaceMap_streamCorrectorTwo_le (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMap D (streamCorrectorTwo D 2 μ ψ)‖ ≤ massiveSourceFaceL2Constant * ‖ψ‖ := by
  let u := streamCorrectorTwo D 2 μ ψ
  have hs := sq_norm_phaseFaceMap_le_of_forcingTwo D hμ u ψ (phaseFaceMassiveOperator_streamCorrectorTwo D hμ ψ)
  have hdM := norm_diagonalMinus_le_two_inv_faceScale D u
  have hdP := norm_diagonalPlus_le_two_inv_faceScale D u
  have hs' : ‖phaseFaceMap D u‖ ^ 2 ≤
      4 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D u‖ * ‖ψ‖ := by
    calc
      ‖phaseFaceMap D u‖ ^ 2 ≤
          (‖diagonalMinus D u‖ + ‖diagonalPlus D u‖) * ‖ψ‖ := hs
      _ ≤ (4 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D u‖) * ‖ψ‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        linarith
      _ = 4 * (SquareIce.Stream.faceScale)⁻¹ * ‖phaseFaceMap D u‖ * ‖ψ‖ := by ring
  exact le_four_mul_of_sq_le (norm_nonneg _) (by unfold SquareIce.Stream.faceScale; positivity)
    (norm_nonneg _) hs'

lemma norm_phaseComponentLp_streamCorrectorOne_energy_le (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (ψ : phaseH D) (k : Fin 4) :
    ‖phaseComponentLp D 2 k (streamCorrectorOne D 2 μ ψ)‖ ≤ massiveSourceFaceL2Constant * ‖ψ‖ := by
  rw [phaseComponentLp_two]
  change ‖phaseFaceMap D (streamCorrectorOne D 2 μ ψ) k‖ ≤ massiveSourceFaceL2Constant * ‖ψ‖
  exact (PiLp.norm_apply_le (phaseFaceMap D (streamCorrectorOne D 2 μ ψ)) k).trans
    (norm_phaseFaceMap_streamCorrectorOne_le D hμ ψ)


/-- Componentwise form of the same actual second-corrector energy bound. -/
lemma norm_phaseComponentLp_streamCorrectorTwo_energy_le (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (ψ : phaseH D) (k : Fin 4) :
    ‖phaseComponentLp D 2 k (streamCorrectorTwo D 2 μ ψ)‖ ≤
      massiveSourceFaceL2Constant * ‖ψ‖ := by
  rw [phaseComponentLp_two]
  change ‖phaseFaceMap D (streamCorrectorTwo D 2 μ ψ) k‖ ≤
    massiveSourceFaceL2Constant * ‖ψ‖
  exact (PiLp.norm_apply_le (phaseFaceMap D (streamCorrectorTwo D 2 μ ψ)) k).trans
    (norm_phaseFaceMap_streamCorrectorTwo_le D hμ ψ)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- The unreflected square-lattice form of the actual `b₁A₂` Fourier kernel
is definitionally the same coefficient sequence as
`massiveB1A2LatticeKernel`; no change of Fourier sign or reindexing is hidden
in the phase-space representation. -/
theorem massiveB1A2LatticeKernel_eq_smoothPeriodicKernel2Lattice
    {μ : ℝ} (hμ : 0 < μ) :
    massiveB1A2LatticeKernel μ =
      smoothPeriodicKernel2Lattice (periodicB1A2 μ) := by
  funext z
  exact massiveB1A2Kernel_eq_periodicKernel2 hμ ((finTwoArrowEquiv ℤ).symm z)

/-- The actual gradient representation uses precisely the reflected
`b₁A₂` coefficient sequence. -/
theorem reflectedB1A2_eq_reflect_massiveB1A2LatticeKernel {μ : ℝ} (hμ : 0 < μ) :
    reflectedB1A2 μ = reflectCoefficient (massiveB1A2LatticeKernel μ) := by
  change reflectCoefficient (smoothPeriodicKernel2Lattice (periodicB1A2 μ)) = _
  rw [← massiveB1A2LatticeKernel_eq_smoothPeriodicKernel2Lattice hμ]

/-- Downstream bounded-cylinder form of the first actual energy estimate.
The input is an arbitrary bounded finite arrow/phase observable, not an empty
index or a finite-support sequence on the lattice. -/
theorem norm_phaseFaceMap_streamCorrectorOne_boundedCylinder
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (F : BoundedCylinder) :
    ‖phaseFaceMap D (streamCorrectorOne D 2 μ (F.toLp D 2))‖ ≤
      massiveSourceFaceL2Constant * ‖F.toLp D 2‖ :=
  norm_phaseFaceMap_streamCorrectorOne_le D hμ (F.toLp D 2)

/-- Second-corrector bounded-cylinder form, directly usable for a finite
component-radius band once its bounded representative is supplied. -/
theorem norm_phaseFaceMap_streamCorrectorTwo_boundedCylinder
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (F : BoundedCylinder) :
    ‖phaseFaceMap D (streamCorrectorTwo D 2 μ (F.toLp D 2))‖ ≤
      massiveSourceFaceL2Constant * ‖F.toLp D 2‖ :=
  norm_phaseFaceMap_streamCorrectorTwo_le D hμ (F.toLp D 2)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
