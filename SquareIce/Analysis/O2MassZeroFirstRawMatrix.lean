import SquareIce.Analysis.O2MassZeroFaceEqMul3
import SquareIce.Analysis.B2A2MassZeroCanonical

set_option warningAsError true

/-!
# The first corrector's raw four-row mass-zero matrix

The positive-mass matrix is the literal four-row convolution matrix for
`streamGradientKernelOne`. Its strong physical product-`L²` limit is the
already constructed nonperiodic Hodge-projection response `massZeroFaceOne`.
No mass-zero kernel, summability assertion, periodic surrogate, or
operator-norm convergence is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.MassiveMultiplier.MassZeroGlobalStrong
open SquareIce.MassiveHeat

noncomputable section

/-- The first constant-vector stream current as a continuous linear map. -/
noncomputable def streamCurrentOneMap (D : StationaryModel) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 2 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => phaseH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      (0 : phaseH D →L[ℂ] phaseH D),
      (ContinuousLinearMap.id ℂ (phaseH D) : phaseH D →L[ℂ] phaseH D) +
        phaseTranslate D (-step 0)])

@[simp] theorem streamCurrentOneMap_apply (D : StationaryModel) (ψ : phaseH D) :
    streamCurrentOneMap D ψ = streamCurrentOne D ψ := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [streamCurrentOneMap, streamCurrentOne]

/-- The canonical first mass-zero response as a continuous linear map on the
actual checkerboard-augmented physical `L²` space. -/
noncomputable def massZeroFirstCorrectorMatrix (D : StationaryModel) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (faceOfForward D).comp
    ((forwardGradient D).range.topologicalClosure.starProjection.comp
      (streamCurrentOneMap D))

/-- The canonical matrix is exactly the previously constructed first Hodge
projection response; no second or independent limit is selected. -/
theorem massZeroFirstCorrectorMatrix_eq_face (D : StationaryModel) (V : phaseH D) :
    massZeroFirstCorrectorMatrix D V = massZeroFaceOne D V := by
  simp only [massZeroFirstCorrectorMatrix, ContinuousLinearMap.comp_apply,
    streamCurrentOneMap_apply, massZeroFaceOne]

/-- The literal raw convolution matrix of the first corrector at positive
mass, in the native east/southwest/diagonal/north order. -/
noncomputable def rawFirstCorrectorMatrix (D : StationaryModel) (μ : ℝ)
    (V : phaseH D) : PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => phaseH D)).symm
    (fun k => convolutionOperator D 2 (streamGradientKernelOne μ k) V)

@[simp] theorem rawFirstCorrectorMatrix_apply (D : StationaryModel) (μ : ℝ)
    (V : phaseH D) (k : Fin 4) :
    rawFirstCorrectorMatrix D μ V k =
      convolutionOperator D 2 (streamGradientKernelOne μ k) V := rfl

/-- Positive-mass fidelity: every raw matrix row is the corresponding actual
oriented face component of the first scalar corrector. -/
theorem rawFirstCorrectorMatrix_eq_phaseFaceMap (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) :
    rawFirstCorrectorMatrix D μ V = phaseFaceMap D (streamCorrectorOne D 2 μ V) := by
  apply PiLp.ext
  intro k
  change convolutionOperator D 2 (streamGradientKernelOne μ k) V =
    phaseComponentLp D 2 k (streamCorrectorOne D 2 μ V)
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorOne D 2 hμ]

/-- Strong convergence of the complete literal first raw matrix in the
physical product `L²` topology for every positive mass sequence tending to
zero. -/
theorem tendsto_massZeroFirstCorrectorMatrix (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) :
    Tendsto (fun n => rawFirstCorrectorMatrix D (μ n) V) atTop
      (𝓝 (massZeroFirstCorrectorMatrix D V)) := by
  rw [massZeroFirstCorrectorMatrix_eq_face]
  apply (tendsto_massZeroFaceOne D μ hμpos hμ V).congr'
  exact Eventually.of_forall fun n =>
    (rawFirstCorrectorMatrix_eq_phaseFaceMap D (hμpos n) V).symm

/-- The complete first raw-matrix limit retains the physical `sqrt 5`
operator bound. -/
theorem norm_massZeroFirstCorrectorMatrix_le (D : StationaryModel) :
    ‖massZeroFirstCorrectorMatrix D‖ ≤ Real.sqrt 5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 5)
  intro V
  rw [massZeroFirstCorrectorMatrix_eq_face]
  exact norm_massZeroFaceOne_le D referenceMass referenceMass_pos
    tendsto_referenceMass V

/-- Whole-matrix covariance under the exact checkerboard-augmented action. -/
theorem phaseFaceTranslate_massZeroFirstCorrectorMatrix (D : StationaryModel)
    (a : Lattice) (V : phaseH D) :
    phaseFaceTranslateLp D 2 a (massZeroFirstCorrectorMatrix D V) =
      massZeroFirstCorrectorMatrix D (translateLp D 2 a V) := by
  rw [massZeroFirstCorrectorMatrix_eq_face, massZeroFirstCorrectorMatrix_eq_face]
  exact phaseFaceTranslate_massZeroFaceOne D referenceMass referenceMass_pos
    tendsto_referenceMass a V

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix
