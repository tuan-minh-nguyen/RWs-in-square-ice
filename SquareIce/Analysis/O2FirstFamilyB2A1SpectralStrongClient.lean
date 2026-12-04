import SquareIce.Analysis.O2FirstFamilyB2A1SpectralStrong
import SquareIce.Analysis.O2MassZeroFirstRawMatrix
import SquareIce.Analysis.B2A2MassZeroGlobalStrong
import SquareIce.Analysis.AugmentedCutoffSpectralClient
import SquareIce.TorusLimit.BalancedPlaneE1

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Canonical consumers of the nonperiodic B2A1 spectral limits

The southwest and north rows of the first raw corrector matrix are identified
with the canonical physical mass-zero response.  The construction uses the
actual vector spectral measure on the checkerboard-augmented action.  A
balanced-plane client retains the nonconstant native observable explicitly.
No mass-zero kernel, operator-norm convergence, or finite-`p` assertion is
introduced.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier.MassZeroB2A1Strong
open SquareIce.MassiveMultiplier.MassZeroGlobalStrong
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit
open SquareIce.Transverse DiscreteMikhlin

noncomputable section

/-- The massless B2A1 symbol is nonzero at a concrete frequency and attains
its uniform bound two.  This is the independent second-family channel, not a
zero or scalar test symbol. -/
theorem firstFamilyB2A1_massless_quarterPeriod :
    firstFamilyB2A1 0 0 (Real.pi / 2) = -2 * Complex.I := by
  have hexp : unitExp (Real.pi / 2) = Complex.I := by
    rw [unitExp]
    norm_num [Complex.exp_pi_div_two_mul_I]
  simp [firstFamilyB2A1, Transverse.A1, massiveDenominator, massiveLambda,
    Transverse.unitExp]
  apply Complex.ext <;> norm_num [Complex.I_sq]

/-- The spectral southwest-row limit is literally entry one of the canonical
first mass-zero corrector matrix. -/
theorem tendsto_massZeroFirstCorrectorMatrix_one_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 1) V)
      atTop (𝓝 (massZeroFirstCorrectorMatrix D V 1)) := by
  have hW := tendsto_massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ
  have hface : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 1) V)
      atTop (𝓝 (massZeroFirstCorrectorMatrix D V 1)) := by
    have h := ((PiLp.proj 2 (fun _ : Fin 4 => phaseH D) 1 :
      PiLp 2 (fun _ : Fin 4 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto _).comp
      (tendsto_massZeroFirstCorrectorMatrix D μ hμpos hμ V)
    simpa only [Function.comp_def, PiLp.proj_apply, rawFirstCorrectorMatrix_apply] using h
  have hEq : massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ =
      massZeroFirstCorrectorMatrix D V 1 := tendsto_nhds_unique hW hface
  rw [← hEq]
  exact hW

/-- Uniqueness identifies the chosen spectral southwest limit with the
canonical matrix entry; in particular it is independent of the spectral
measure and admissible mass sequence used to represent it. -/
theorem massZeroSouthwestStrongLimit_eq_firstMatrix (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ =
      massZeroFirstCorrectorMatrix D V 1 := by
  exact tendsto_nhds_unique
    (tendsto_massZeroSouthwestStrongLimit D V ν hν μ hμpos hμ)
    (tendsto_massZeroFirstCorrectorMatrix_one_spectral D V ν hν μ hμpos hμ)

/-- The spectral north-row limit is literally entry three of the canonical
first mass-zero corrector matrix. -/
theorem tendsto_massZeroFirstCorrectorMatrix_three_spectral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 3) V)
      atTop (𝓝 (massZeroFirstCorrectorMatrix D V 3)) := by
  have hW := tendsto_massZeroNorthStrongLimit D V ν hν μ hμpos hμ
  have hface : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 3) V)
      atTop (𝓝 (massZeroFirstCorrectorMatrix D V 3)) := by
    have h := ((PiLp.proj 2 (fun _ : Fin 4 => phaseH D) 3 :
      PiLp 2 (fun _ : Fin 4 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto _).comp
      (tendsto_massZeroFirstCorrectorMatrix D μ hμpos hμ V)
    simpa only [Function.comp_def, PiLp.proj_apply, rawFirstCorrectorMatrix_apply] using h
  have hEq : massZeroNorthStrongLimit D V ν hν μ hμpos hμ =
      massZeroFirstCorrectorMatrix D V 3 := tendsto_nhds_unique hW hface
  rw [← hEq]
  exact hW

/-- Uniqueness identifies the chosen spectral north limit with the canonical
matrix entry. -/
theorem massZeroNorthStrongLimit_eq_firstMatrix (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    massZeroNorthStrongLimit D V ν hν μ hμpos hμ =
      massZeroFirstCorrectorMatrix D V 3 := by
  exact tendsto_nhds_unique
    (tendsto_massZeroNorthStrongLimit D V ν hν μ hμpos hμ)
    (tendsto_massZeroFirstCorrectorMatrix_three_spectral D V ν hν μ hμpos hμ)

/-- The actual vector spectral measure discharges the spectral premise on both
rows simultaneously, for every positive mass sequence tending to zero. -/
theorem tendsto_massZeroFirstCorrectorMatrix_b2A1_rows (D : StationaryModel)
    (V : phaseH D) (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n)
    (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 1) V)
      atTop (𝓝 (massZeroFirstCorrectorMatrix D V 1)) ∧
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelOne (μ n) 3) V)
      atTop (𝓝 (massZeroFirstCorrectorMatrix D V 3)) := by
  exact ⟨tendsto_massZeroFirstCorrectorMatrix_one_spectral D V
      (vectorSpectralMeasure D V) (vectorSpectralMeasure_moments D V) μ hμpos hμ,
    tendsto_massZeroFirstCorrectorMatrix_three_spectral D V
      (vectorSpectralMeasure D V) (vectorSpectralMeasure_moments D V) μ hμpos hμ⟩

/-- Native intended-model client: both B2A1 rows converge on the actual
nonconstant checkerboard observable of one balanced full-plane limit. -/
theorem balancedPlane_massZero_b2A1_rows
    (E : TorusLimit.E1.BalancedPlaneLimit) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator E.model 2
      (streamGradientKernelOne (μ n) 1) (phaseObservable E.model)) atTop
      (𝓝 (massZeroFirstCorrectorMatrix E.model (phaseObservable E.model) 1)) ∧
    Tendsto (fun n => convolutionOperator E.model 2
      (streamGradientKernelOne (μ n) 3) (phaseObservable E.model)) atTop
      (𝓝 (massZeroFirstCorrectorMatrix E.model (phaseObservable E.model) 3)) ∧
    phaseObservable E.model ≠ 0 := by
  obtain ⟨hone, hthree⟩ := tendsto_massZeroFirstCorrectorMatrix_b2A1_rows E.model
      (phaseObservable E.model) μ hμpos hμ
  exact ⟨hone, hthree, phaseObservable_ne_zero E.model⟩

end

end SquareIce.MassiveMultiplier.MassZeroB2A1Strong.Client
