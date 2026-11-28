import SquareIce.InfiniteVolume.MassiveSourceFaceL2
import SquareIce.InfiniteVolume.AugmentedResolventDefect
import SquareIce.Analysis.CumulativeNonperiodicCesaro
import SquareIce.Analysis.SpectralMassResponseWindow

/-!
# Nonperiodic walk-resolvent energy and covariance

This module works on the literal checkerboard-phase-augmented carrier.  It
identifies the scalar quadratic form of the genuine Green resolvent with the
lattice covariance series.  No periodicity or spectral measure is used.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.MassiveHeat
open SquareIce.Analysis.AugmentedCutoffSpectral

noncomputable section

/-- The real quadratic form of the actual augmented walk resolvent. -/
noncomputable def walkDualEnergy (D : StationaryModel) (μ : ℝ) (V : phaseH D) : ℝ :=
  re ⟪V, walkResolvent D 2 μ V⟫_ℂ

/-- One complex term in the full lattice covariance series. -/
noncomputable def covarianceTerm (D : StationaryModel) (μ : ℝ) (V : phaseH D)
    (z : Lattice) : ℂ :=
  (massiveWalkKernel μ z : ℂ) * ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ

/-- Absolute summability of the covariance series at positive mass. -/
theorem summable_covarianceTerm (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (V : phaseH D) : Summable (covarianceTerm D μ V) := by
  apply Summable.of_norm_bounded
    ((summable_complexWalkKernel hμ).norm.mul_right (‖V‖ ^ 2))
  intro z
  calc
    ‖covarianceTerm D μ V z‖ =
        ‖(massiveWalkKernel μ z : ℂ)‖ *
          ‖⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ‖ := by
      rw [covarianceTerm, norm_mul]
    _ ≤ ‖(massiveWalkKernel μ z : ℂ)‖ *
        (‖V‖ * ‖PhaseAugmented.translateLp D 2 z V‖) := by
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
        (norm_nonneg _)
    _ = ‖complexWalkKernel μ z‖ * ‖V‖ ^ 2 := by
      rw [PhaseAugmented.norm_translateLp]
      change ‖(massiveWalkKernel μ z : ℂ)‖ * (‖V‖ * ‖V‖) =
        ‖(massiveWalkKernel μ z : ℂ)‖ * ‖V‖ ^ 2
      ring

/-- The complete nonperiodic Green-covariance identity, before taking real
parts.  The sum is over the original lattice, not a finite quotient. -/
theorem inner_walkResolvent_eq_tsum_covariance (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) :
    ⟪V, walkResolvent D 2 μ V⟫_ℂ = ∑' z, covarianceTerm D μ V z := by
  have hG := summable_complexWalkKernel hμ
  have hseries := summable_convolution_apply_terms D 2 hG V
  rw [walkResolvent, convolutionOperator_apply D 2 hG]
  change (innerSL ℂ V) (∑' z, complexWalkKernel μ z •
    PhaseAugmented.translateLp D 2 z V) = _
  rw [(innerSL ℂ V).map_tsum hseries]
  apply tsum_congr
  intro z
  simp only [innerSL_apply_apply, inner_smul_right, covarianceTerm,
    complexWalkKernel]

/-- Real covariance form of the same identity. -/
theorem walkDualEnergy_eq_tsum_real_covariance (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) :
    walkDualEnergy D μ V =
      ∑' z, massiveWalkKernel μ z *
        re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ := by
  have hcomplex := inner_walkResolvent_eq_tsum_covariance D hμ V
  have hre := Complex.reCLM.map_tsum (summable_covarianceTerm D hμ V)
  change re (∑' z, covarianceTerm D μ V z) =
    ∑' z, re (covarianceTerm D μ V z) at hre
  rw [walkDualEnergy, hcomplex, hre]
  apply tsum_congr
  intro z
  simp [covarianceTerm]

/-- Exact face-energy representation of the resolvent quadratic form. -/
theorem walkDualEnergy_eq_faceEnergy (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) :
    walkDualEnergy D μ V =
      ‖phaseFaceMap D (walkResolvent D 2 μ V)‖ ^ 2 +
        μ * ‖walkResolvent D 2 μ V‖ ^ 2 := by
  have hres : phaseFaceMassiveOperator D μ (walkResolvent D 2 μ V) = V := by
    rw [phaseFaceMassiveOperator_eq]
    exact phaseMassiveOperator_walkResolvent_apply D 2 hμ V
  have henergy := norm_sq_face_add_mass_eq_re_inner D hres
  change re ⟪V, walkResolvent D 2 μ V⟫_ℂ = _
  rw [inner_re_symm V (walkResolvent D 2 μ V)]
  exact henergy.symm

/-- The actual Green-resolvent quadratic form is nonnegative. -/
theorem walkDualEnergy_nonneg (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (V : phaseH D) : 0 ≤ walkDualEnergy D μ V := by
  rw [walkDualEnergy_eq_faceEnergy D hμ]
  positivity

end

end SquareIce.Analysis.NonperiodicWalkEnergy
