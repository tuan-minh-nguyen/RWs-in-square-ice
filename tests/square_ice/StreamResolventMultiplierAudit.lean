import SquareIce.InfiniteVolume.StreamResolventMultiplier

/-!
Independent audit of `StreamResolventMultiplier`.

Source checks: Nguyen `main.tex` lines 1519--1534 (the four-component face
map and `D_±`), 1689--1720 (`lem:mult`, `eq:mul2` and the second family).
The reflection is deliberate: adjoint forcings use negative translations while
`SecondFamilyUniformHeatKernel` exports positive-translation coefficient formulas.
No first-family symbol or estimate is used.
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

/-- Audit the literal four-face `D*D` identity, not merely the expanded Laplacian. -/
example (D : StationaryModel) :
    (phaseFaceMap D)†.comp (phaseFaceMap D) = phaseDirichlet D 2 :=
  phaseFaceMap_adjoint_comp_eq_phaseDirichlet D

/-- Audit the two actual adjoint forcing signs. -/
example (D : StationaryModel) :
    phaseForcingOne D 2 = (diagonalMinus D)† + (diagonalPlus D)† :=
  phaseForcingOne_eq_adjoints D

example (D : StationaryModel) :
    phaseForcingTwo D 2 = (diagonalMinus D)† - (diagonalPlus D)† :=
  phaseForcingTwo_eq_adjoints D

/-- Audit exact finite-difference/reflection representations of both correctors. -/
example (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    streamCorrectorOne D p μ = convolutionOperator D p
      (reflectCoefficient (MassiveHeat.smoothPeriodicKernel2Lattice (periodicA1OverDen μ))) :=
  streamCorrectorOne_eq_reflectA1_convolution D p hμ

example (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    streamCorrectorTwo D p μ = convolutionOperator D p
      (reflectCoefficient (MassiveHeat.smoothPeriodicKernel2Lattice (periodicA2OverDen μ))) :=
  streamCorrectorTwo_eq_reflectA2_convolution D p hμ

/-- Audit the exact mass normalization and convergent actual translation series. -/
example (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    (Real.sqrt μ : ℂ) • streamCorrectorOne D p μ ψ =
      ∑' z, actualSecondKernelOne μ z • translateLp D p z ψ :=
  sqrt_smul_streamCorrectorOne_apply_eq_tsum D p hμ ψ

/-- Paper-range `eq:mul2`, first coordinate, with no C_p left unspecified. -/
example (D : StationaryModel) (p : ℝ≥0∞) (hp : 1 < p) (hpTop : p < ∞)
    {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorOne D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  exact norm_streamCorrectorOne_le_of_one_lt_lt_top D p hp hpTop hμ ψ

/-- Paper-range `eq:mul2`, second coordinate. -/
example (D : StationaryModel) (p : ℝ≥0∞) (hp : 1 < p) (hpTop : p < ∞)
    {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ‖streamCorrectorTwo D p μ ψ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖ := by
  exact norm_streamCorrectorTwo_le_of_one_lt_lt_top D p hp hpTop hμ ψ

#print axioms phaseMassiveOperator_walkResolvent_apply
#print axioms streamCorrectorOne_eq_reflectA1_convolution
#print axioms streamCorrectorTwo_eq_reflectA2_convolution
#print axioms sqrt_smul_streamCorrectorOne_apply_eq_tsum
#print axioms sqrt_smul_streamCorrectorTwo_apply_eq_tsum
#print axioms norm_streamCorrectorOne_le
#print axioms norm_streamCorrectorTwo_le
#print axioms norm_streamCorrectorOne_le_of_one_lt_lt_top
#print axioms norm_streamCorrectorTwo_le_of_one_lt_lt_top
#print axioms norm_streamCorrectorOne_boundedCylinder
#print axioms norm_streamCorrectorTwo_boundedCylinder
#print axioms phaseFaceMap_adjoint_comp_eq_phaseDirichlet
#print axioms phaseForcingOne_eq_adjoints
#print axioms phaseForcingTwo_eq_adjoints
#print axioms phaseFaceMassiveOperator_streamCorrectorOne
#print axioms phaseFaceMassiveOperator_streamCorrectorTwo

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
