import SquareIce.Analysis.Heat.SecondFamilyUniformHeatKernel
import SquareIce.InfiniteVolume.PhaseStreamResolvent

/-!
# Actual phase-field correctors and their massive convolution symbols

The input is a genuine observable on the checkerboard-phase-augmented square-ice
law. The forcing is the literal `D_-^* ± D_+^*` formula from `lem:mult` (with
`D_+ f = f ∘ τ_(e1+e2) - f` and `D_- f = f ∘ τ_e2 - f ∘ τ_e1`). The corrector
is convolution by the proved massive classical-walk Green kernel. We prove its
resolvent equation and identify it with the reflected second-family Fourier
kernels; the reflection is necessary because the forcing uses adjoints.

No finite-band construction, height integrability assertion, or first-family
bound is assumed. The `8*sqrt(pi)` estimate is only for `sqrt(mu)` times the
scalar corrector.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

lemma complexWalkKernel_eq_massiveFourierKernel {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    complexWalkKernel μ z = smoothPeriodicKernel2Lattice (massiveWalkPeriodicSymbol μ) z := by
  exact (ComplexJacobiAnger.smoothPeriodicKernel2Lattice_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ z).symm

/-- Reflection turns a translated even Green coefficient into the oppositely
signed translation. This is the exact coercion/sign bridge for the adjoints. -/
lemma reflect_translatedComplexWalkKernel (μ : ℝ) (a z : Lattice) :
    reflectCoefficient (translatedCoefficient a (complexWalkKernel μ)) z =
      translatedCoefficient (-a) (complexWalkKernel μ) z := by
  unfold reflectCoefficient translatedCoefficient
  rw [show -z - a = -(z + a) by abel, complexWalkKernel_neg]
  congr 2
  abel

/-- The reflected unscaled `A₁/(μ+Λ)` kernel is exactly the Green coefficient
of the literal first adjoint forcing. -/
theorem forcingOneKernel_complexWalk_eq_reflectA1 {μ : ℝ} (hμ : 0 < μ) :
    forcingOneKernel (complexWalkKernel μ) =
      reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ)) := by
  funext z
  rw [show reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ)) z =
      -(translatedCoefficient (1, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.north) (-z) +
        translatedCoefficient (0, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.north) (-z)) by
    exact congrArg (fun K => reflectCoefficient K z)
      (funext (smoothPeriodicKernel2Lattice_periodicA1OverDen_eq_firstDifferences hμ))]
  unfold forcingOneKernel translatedCoefficient
    complexMassiveWalkKernelFirstDifference complexWalkKernel difference directionVector
  simp [step, Prod.sub_def]
  have h01 : massiveWalkKernel μ (-z.1, -z.2 - 1) =
      massiveWalkKernel μ (z.1, z.2 + 1) := by
    rw [show (-z.1, -z.2 - 1) = -(z + (0, 1)) by ext <;> simp <;> abel]
    exact (massiveWalkKernel_neg μ (z + (0, 1))).trans (congrArg (massiveWalkKernel μ)
      (show z + (0, 1) = (z.1, z.2 + 1) by ext <;> simp))
  have h00 : massiveWalkKernel μ (-z.1, -z.2) = massiveWalkKernel μ z := by
    rw [show (-z.1, -z.2) = -z by ext <;> simp]
    exact massiveWalkKernel_neg μ z
  have h11 : massiveWalkKernel μ (-z.1 - 1, -z.2 - 1) =
      massiveWalkKernel μ (z.1 + 1, z.2 + 1) := by
    rw [show (-z.1 - 1, -z.2 - 1) = -(z + (1, 1)) by ext <;> simp <;> abel]
    exact massiveWalkKernel_neg μ (z + (1, 1))
  have h10 : massiveWalkKernel μ (-z.1 - 1, -z.2) =
      massiveWalkKernel μ (z.1 + 1, z.2) := by
    rw [show (-z.1 - 1, -z.2) = -(z + (1, 0)) by ext <;> simp <;> abel]
    exact (massiveWalkKernel_neg μ (z + (1, 0))).trans (congrArg (massiveWalkKernel μ)
      (show z + (1, 0) = (z.1 + 1, z.2) by ext <;> simp))
  rw [h01, h00, h11, h10]
  push_cast
  ring

/-- The reflected unscaled `A₂/(μ+Λ)` kernel is exactly the Green coefficient
of the literal second adjoint forcing. -/
theorem forcingTwoKernel_complexWalk_eq_reflectA2 {μ : ℝ} (hμ : 0 < μ) :
    forcingTwoKernel (complexWalkKernel μ) =
      reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ)) := by
  funext z
  rw [show reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ)) z =
      translatedCoefficient (1, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.east) (-z) +
        translatedCoefficient (1, 0)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.east) (-z) by
    exact congrArg (fun K => reflectCoefficient K z)
      (funext (smoothPeriodicKernel2Lattice_periodicA2OverDen_eq_firstDifferences hμ))]
  unfold forcingTwoKernel translatedCoefficient
    complexMassiveWalkKernelFirstDifference complexWalkKernel difference directionVector
  simp [step, Prod.sub_def]
  have h01 : massiveWalkKernel μ (-z.1, -z.2 - 1) =
      massiveWalkKernel μ (z.1, z.2 + 1) := by
    rw [show (-z.1, -z.2 - 1) = -(z + (0, 1)) by ext <;> simp <;> abel]
    exact (massiveWalkKernel_neg μ (z + (0, 1))).trans (congrArg (massiveWalkKernel μ)
      (show z + (0, 1) = (z.1, z.2 + 1) by ext <;> simp))
  have h00 : massiveWalkKernel μ (-z.1, -z.2) = massiveWalkKernel μ z := by
    rw [show (-z.1, -z.2) = -z by ext <;> simp]
    exact massiveWalkKernel_neg μ z
  have h11 : massiveWalkKernel μ (-z.1 - 1, -z.2 - 1) =
      massiveWalkKernel μ (z.1 + 1, z.2 + 1) := by
    rw [show (-z.1 - 1, -z.2 - 1) = -(z + (1, 1)) by ext <;> simp <;> abel]
    exact massiveWalkKernel_neg μ (z + (1, 1))
  have h10 : massiveWalkKernel μ (-z.1 - 1, -z.2) =
      massiveWalkKernel μ (z.1 + 1, z.2) := by
    rw [show (-z.1 - 1, -z.2) = -(z + (1, 0)) by ext <;> simp <;> abel]
    exact (massiveWalkKernel_neg μ (z + (1, 0))).trans (congrArg (massiveWalkKernel μ)
      (show z + (1, 0) = (z.1 + 1, z.2) by ext <;> simp))
  rw [h01, h00, h11, h10]
  push_cast
  ring

/-- Exact unscaled Fourier-kernel representation of the first actual corrector. -/
theorem streamCorrectorOne_eq_reflectA1_convolution (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    streamCorrectorOne D p μ = convolutionOperator D p
      (reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ))) := by
  rw [← forcingOneKernel_complexWalk_eq_reflectA1 hμ]
  exact (convolution_forcingOneKernel D p (summable_complexWalkKernel hμ)).symm

/-- Exact unscaled Fourier-kernel representation of the second actual corrector. -/
theorem streamCorrectorTwo_eq_reflectA2_convolution (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    streamCorrectorTwo D p μ = convolutionOperator D p
      (reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ))) := by
  rw [← forcingTwoKernel_complexWalk_eq_reflectA2 hμ]
  exact (convolution_forcingTwoKernel D p (summable_complexWalkKernel hμ)).symm


end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent


namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- The reflected literal second-family kernel for the first corrector. -/
noncomputable def actualSecondKernelOne (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ))

/-- The reflected literal second-family kernel for the second corrector. -/
noncomputable def actualSecondKernelTwo (μ : ℝ) : Lattice → ℂ :=
  reflectCoefficient (smoothPeriodicKernel2Lattice (periodicSecondSymbol2 μ))

lemma actualSecondKernelOne_eq_sqrt_mul (μ : ℝ) :
    actualSecondKernelOne μ = fun z => (Real.sqrt μ : ℂ) *
      reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ)) z := by
  funext z
  unfold actualSecondKernelOne reflectCoefficient smoothPeriodicKernel2Lattice
  rw [periodicKernel2_periodicSecondSymbol1_eq_sqrt_mul]

lemma actualSecondKernelTwo_eq_sqrt_mul (μ : ℝ) :
    actualSecondKernelTwo μ = fun z => (Real.sqrt μ : ℂ) *
      reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ)) z := by
  funext z
  unfold actualSecondKernelTwo reflectCoefficient smoothPeriodicKernel2Lattice
  rw [periodicKernel2_periodicSecondSymbol2_eq_sqrt_mul]

lemma summable_reflectA1 {μ : ℝ} (hμ : 0 < μ) :
    Summable (reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA1OverDen μ))) := by
  rw [← forcingOneKernel_complexWalk_eq_reflectA1 hμ]
  exact summable_forcingOneKernel (summable_complexWalkKernel hμ)

lemma summable_reflectA2 {μ : ℝ} (hμ : 0 < μ) :
    Summable (reflectCoefficient (smoothPeriodicKernel2Lattice (periodicA2OverDen μ))) := by
  rw [← forcingTwoKernel_complexWalk_eq_reflectA2 hμ]
  exact summable_forcingTwoKernel (summable_complexWalkKernel hμ)

lemma summable_actualSecondKernelOne {μ : ℝ} (hμ : 0 < μ) :
    Summable (actualSecondKernelOne μ) := by
  rw [actualSecondKernelOne_eq_sqrt_mul]
  exact (summable_reflectA1 hμ).mul_left _

lemma summable_actualSecondKernelTwo {μ : ℝ} (hμ : 0 < μ) :
    Summable (actualSecondKernelTwo μ) := by
  rw [actualSecondKernelTwo_eq_sqrt_mul]
  exact (summable_reflectA2 hμ).mul_left _

/-- Exact `sqrt(mu)` normalization for the first genuine stream corrector. -/
theorem sqrt_smul_streamCorrectorOne (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    (Real.sqrt μ : ℂ) • streamCorrectorOne D p μ =
      convolutionOperator D p (actualSecondKernelOne μ) := by
  rw [actualSecondKernelOne_eq_sqrt_mul,
    convolutionOperator_const_mul D p (Real.sqrt μ : ℂ) (summable_reflectA1 hμ),
    streamCorrectorOne_eq_reflectA1_convolution D p hμ]

/-- Exact `sqrt(mu)` normalization for the second genuine stream corrector. -/
theorem sqrt_smul_streamCorrectorTwo (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    (Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ =
      convolutionOperator D p (actualSecondKernelTwo μ) := by
  rw [actualSecondKernelTwo_eq_sqrt_mul,
    convolutionOperator_const_mul D p (Real.sqrt μ : ℂ) (summable_reflectA2 hμ),
    streamCorrectorTwo_eq_reflectA2_convolution D p hμ]

/-- Application form of the first second-family identity, with the explicit
convergent series inherited from `convolutionOperator_apply`. -/
theorem sqrt_smul_streamCorrectorOne_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ =
      convolutionOperator D p (actualSecondKernelOne μ) ψ := by
  exact congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L ψ)
    (sqrt_smul_streamCorrectorOne D p hμ)

/-- The second application identity. -/
theorem sqrt_smul_streamCorrectorTwo_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ =
      convolutionOperator D p (actualSecondKernelTwo μ) ψ := by
  exact congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L ψ)
    (sqrt_smul_streamCorrectorTwo D p hμ)

/-- Uniform second-family estimate for `sqrt(mu)` times the first corrector. -/
theorem norm_sqrt_smul_streamCorrectorOne_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖(Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * ‖ψ‖ := by
  rw [sqrt_smul_streamCorrectorOne_apply D p hμ]
  calc
    ‖convolutionOperator D p (actualSecondKernelOne μ) ψ‖ ≤
        (∑' z, ‖actualSecondKernelOne μ z‖) * ‖ψ‖ :=
      norm_convolutionOperator_apply_le D p (summable_actualSecondKernelOne hμ) ψ
    _ = (∑' n, ‖DiscreteMikhlin.periodicKernel2 (periodicSecondSymbol1 μ) n‖) * ‖ψ‖ := by
      rw [actualSecondKernelOne, tsum_norm_reflectCoefficient,
        tsum_norm_smoothPeriodicKernel2Lattice]
    _ ≤ (8 * Real.sqrt Real.pi) * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right
        (tsum_norm_periodicKernel2_periodicSecondSymbol1_le hμ) (norm_nonneg ψ)

/-- Uniform second-family estimate for `sqrt(mu)` times the second corrector. -/
theorem norm_sqrt_smul_streamCorrectorTwo_le (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖(Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * ‖ψ‖ := by
  rw [sqrt_smul_streamCorrectorTwo_apply D p hμ]
  calc
    ‖convolutionOperator D p (actualSecondKernelTwo μ) ψ‖ ≤
        (∑' z, ‖actualSecondKernelTwo μ z‖) * ‖ψ‖ :=
      norm_convolutionOperator_apply_le D p (summable_actualSecondKernelTwo hμ) ψ
    _ = (∑' n, ‖DiscreteMikhlin.periodicKernel2 (periodicSecondSymbol2 μ) n‖) * ‖ψ‖ := by
      rw [actualSecondKernelTwo, tsum_norm_reflectCoefficient,
        tsum_norm_smoothPeriodicKernel2Lattice]
    _ ≤ (8 * Real.sqrt Real.pi) * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right
        (tsum_norm_periodicKernel2_periodicSecondSymbol2_le hμ) (norm_nonneg ψ)

/-- `eq:mul2` for the genuine first phase-field corrector, with the explicit
constant proved by the second-family heat-kernel package. -/
theorem norm_streamCorrectorOne_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖streamCorrectorOne D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  have hs : Real.sqrt μ * ‖streamCorrectorOne D p μ ψ‖ =
      ‖(Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ‖ := by
    rw [norm_smul (Real.sqrt μ : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg μ)]
  have hpos : Real.sqrt μ ≠ 0 := Real.sqrt_ne_zero'.2 hμ
  calc
    ‖streamCorrectorOne D p μ ψ‖ = (Real.sqrt μ)⁻¹ *
        (Real.sqrt μ * ‖streamCorrectorOne D p μ ψ‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    _ = (Real.sqrt μ)⁻¹ * ‖(Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ‖ := by rw [hs]
    _ ≤ (Real.sqrt μ)⁻¹ * ((8 * Real.sqrt Real.pi) * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_sqrt_smul_streamCorrectorOne_le D p hμ ψ)
        (inv_nonneg.2 (Real.sqrt_nonneg μ))
    _ = (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by ring

/-- `eq:mul2` for the genuine second phase-field corrector. -/
theorem norm_streamCorrectorTwo_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖streamCorrectorTwo D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  have hs : Real.sqrt μ * ‖streamCorrectorTwo D p μ ψ‖ =
      ‖(Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ‖ := by
    rw [norm_smul (Real.sqrt μ : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg μ)]
  have hpos : Real.sqrt μ ≠ 0 := Real.sqrt_ne_zero'.2 hμ
  calc
    ‖streamCorrectorTwo D p μ ψ‖ = (Real.sqrt μ)⁻¹ *
        (Real.sqrt μ * ‖streamCorrectorTwo D p μ ψ‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    _ = (Real.sqrt μ)⁻¹ * ‖(Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ‖ := by rw [hs]
    _ ≤ (Real.sqrt μ)⁻¹ * ((8 * Real.sqrt Real.pi) * ‖ψ‖) :=
      mul_le_mul_of_nonneg_left (norm_sqrt_smul_streamCorrectorTwo_le D p hμ ψ)
        (inv_nonneg.2 (Real.sqrt_nonneg μ))
    _ = (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by ring

/-- Paper-range `1 < p < infinity` form of `eq:mul2`, first coordinate. -/
theorem norm_streamCorrectorOne_le_of_one_lt_lt_top (D : StationaryModel) (p : ℝ≥0∞)
    (hp : 1 < p) (_hpTop : p < ∞) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorOne D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact norm_streamCorrectorOne_le D p hμ ψ

/-- Paper-range `1 < p < infinity` form of `eq:mul2`, second coordinate. -/
theorem norm_streamCorrectorTwo_le_of_one_lt_lt_top (D : StationaryModel) (p : ℝ≥0∞)
    (hp : 1 < p) (_hpTop : p < ∞) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorTwo D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact norm_streamCorrectorTwo_le D p hμ ψ

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent


namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- The first explicit forcing is literally `D_-^* + D_+^*`. -/
theorem phaseForcingOne_eq_adjoints (D : StationaryModel) :
    phaseForcingOne D 2 = (diagonalMinus D)† + (diagonalPlus D)† := by
  simp [diagonalMinus, diagonalPlus, adjoint_phaseTranslate,
    ContinuousLinearMap.adjoint_id, phaseForcingOne]
  simp only [phaseTranslate]
  abel

/-- The second explicit forcing is literally `D_-^* - D_+^*`. -/
theorem phaseForcingTwo_eq_adjoints (D : StationaryModel) :
    phaseForcingTwo D 2 = (diagonalMinus D)† - (diagonalPlus D)† := by
  simp [diagonalMinus, diagonalPlus, adjoint_phaseTranslate,
    ContinuousLinearMap.adjoint_id, phaseForcingTwo]
  simp only [phaseTranslate]
  abel

/-- First corrector equation, written with the literal `D^*D` operator. -/
theorem phaseFaceMassiveOperator_streamCorrectorOne (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    phaseFaceMassiveOperator D μ (streamCorrectorOne D 2 μ ψ) = phaseForcingOne D 2 ψ := by
  rw [phaseFaceMassiveOperator_eq]
  exact phaseMassiveOperator_streamCorrectorOne D 2 hμ ψ

/-- Second corrector equation, written with the literal `D^*D` operator. -/
theorem phaseFaceMassiveOperator_streamCorrectorTwo (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    phaseFaceMassiveOperator D μ (streamCorrectorTwo D 2 μ ψ) = phaseForcingTwo D 2 ψ := by
  rw [phaseFaceMassiveOperator_eq]
  exact phaseMassiveOperator_streamCorrectorTwo D 2 hμ ψ

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent


namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- Explicit absolutely summable convolution series for the scaled first corrector. -/
theorem sqrt_smul_streamCorrectorOne_apply_eq_tsum (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ =
      ∑' z, actualSecondKernelOne μ z • translateLp D p z ψ := by
  rw [sqrt_smul_streamCorrectorOne_apply D p hμ,
    convolutionOperator_apply D p (summable_actualSecondKernelOne hμ)]

/-- Explicit absolutely summable convolution series for the scaled second corrector. -/
theorem sqrt_smul_streamCorrectorTwo_apply_eq_tsum (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorTwo D p μ ψ =
      ∑' z, actualSecondKernelTwo μ z • translateLp D p z ψ := by
  rw [sqrt_smul_streamCorrectorTwo_apply D p hμ,
    convolutionOperator_apply D p (summable_actualSecondKernelTwo hμ)]

/-- `eq:mul2` for a genuine bounded cylinder observable on the augmented law.
This is the precise local-observable specialization available regardless of how
a finite component-radius band is constructed. -/
theorem norm_streamCorrectorOne_boundedCylinder (D : StationaryModel) (p : ℝ≥0∞)
    (hp : 1 < p) (_hpTop : p < ∞) {μ : ℝ} (hμ : 0 < μ)
    (F : SquareIce.InfiniteVolume.PhaseAugmented.BoundedCylinder) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorOne D p μ (F.toLp D p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖F.toLp D p‖ := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact norm_streamCorrectorOne_le D p hμ (F.toLp D p)

/-- The corresponding bounded-cylinder statement for the second corrector. -/
theorem norm_streamCorrectorTwo_boundedCylinder (D : StationaryModel) (p : ℝ≥0∞)
    (hp : 1 < p) (_hpTop : p < ∞) {μ : ℝ} (hμ : 0 < μ)
    (F : SquareIce.InfiniteVolume.PhaseAugmented.BoundedCylinder) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorTwo D p μ (F.toLp D p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖F.toLp D p‖ := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  exact norm_streamCorrectorTwo_le D p hμ (F.toLp D p)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
