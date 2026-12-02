import SquareIce.Analysis.B1A2MassZeroCanonical
import SquareIce.Analysis.O2MassZeroFaceEqMul3
import SquareIce.Analysis.B2A2MassZeroGlobalStrongClient

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# The exact raw four-row mass-zero matrix consumer

The new B1A2 east and diagonal operators combine with the existing B2A2
southwest and north operators.  Every raw matrix row is identified with the
same canonical full physical mass-zero response.  Consequently the literal
raw convolution matrix converges strongly in the physical product `L²` norm,
with no summable mass-zero kernel or operator-norm assertion.  A native
balanced-plane client and an exact nonzero symbol evaluation are included.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroB1A2Strong.Client

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier.MassZeroB1A2Strong
open SquareIce.MassiveMultiplier.MassZeroGlobalStrong
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.MassiveHeat SquareIce.Transverse DiscreteMikhlin
open SquareIce.TorusLimit

noncomputable section

/-- Uniqueness identifies any strong raw-row limit with the corresponding
entry of the existing canonical physical face response. -/
private theorem eq_massZeroFaceTwo_of_tendsto_row (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) (k : Fin 4) (W : phaseH D)
    (hW : Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) k) V)
      atTop (𝓝 W)) :
    W = massZeroFaceTwo D V k := by
  have hface : Tendsto (fun n => phaseFaceMap D (streamCorrectorTwo D 2 (μ n) V) k)
      atTop (𝓝 (massZeroFaceTwo D V k)) := by
    exact ((PiLp.proj 2 (fun _ : Fin 4 => phaseH D) k :
      PiLp 2 (fun _ : Fin 4 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto _).comp
      (tendsto_massZeroFaceTwo D μ hμpos hμ V)
  have heq : (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) k) V) =
      (fun n => phaseFaceMap D (streamCorrectorTwo D 2 (μ n) V) k) := by
    funext n
    rw [← phaseFaceMapLp_two, phaseFaceMapLp_apply, ← ContinuousLinearMap.comp_apply,
      phaseComponentLp_comp_streamCorrectorTwo D 2 (hμpos n)]
  rw [heq] at hW
  exact tendsto_nhds_unique hW hface

/-- The new canonical east B1A2 operator is exactly the east entry of the
canonical physical response. -/
theorem massZeroEastCanonical_eq_face (D : StationaryModel) (V : phaseH D) :
    massZeroEastCanonical D V = massZeroFaceTwo D V 0 :=
  eq_massZeroFaceTwo_of_tendsto_row D referenceMass referenceMass_pos
    tendsto_referenceMass V 0 _ (tendsto_massZeroEastCanonical_apply D _ referenceMass_pos
      tendsto_referenceMass V)

/-- The existing southwest B2A2 operator is the southwest entry of that same
response, not an independently selected vector limit. -/
theorem massZeroSouthwestCanonical_eq_face (D : StationaryModel) (V : phaseH D) :
    massZeroSouthwestCanonical D V = massZeroFaceTwo D V 1 :=
  eq_massZeroFaceTwo_of_tendsto_row D referenceMass referenceMass_pos
    tendsto_referenceMass V 1 _ (tendsto_massZeroSouthwestCanonical_apply D _ referenceMass_pos
      tendsto_referenceMass V)

/-- The new diagonal B1A2 operator is exactly the diagonal entry. -/
theorem massZeroDiagonalCanonical_eq_face (D : StationaryModel) (V : phaseH D) :
    massZeroDiagonalCanonical D V = massZeroFaceTwo D V 2 :=
  eq_massZeroFaceTwo_of_tendsto_row D referenceMass referenceMass_pos
    tendsto_referenceMass V 2 _ (tendsto_massZeroDiagonalCanonical_apply D _ referenceMass_pos
      tendsto_referenceMass V)

/-- The existing north B2A2 operator is the north entry of the same response. -/
theorem massZeroNorthCanonical_eq_face (D : StationaryModel) (V : phaseH D) :
    massZeroNorthCanonical D V = massZeroFaceTwo D V 3 :=
  eq_massZeroFaceTwo_of_tendsto_row D referenceMass referenceMass_pos
    tendsto_referenceMass V 3 _ (tendsto_massZeroNorthCanonical_apply D _ referenceMass_pos
      tendsto_referenceMass V)

/-- The canonical raw four-row operators in their native matrix order. -/
noncomputable def massZeroSecondCorrectorRows (D : StationaryModel) :
    Fin 4 → phaseH D →L[ℂ] phaseH D :=
  ![massZeroEastCanonical D, massZeroSouthwestCanonical D,
    massZeroDiagonalCanonical D, massZeroNorthCanonical D]

/-- The canonical four-row matrix as a continuous linear map on physical L². -/
noncomputable def massZeroSecondCorrectorMatrix (D : StationaryModel) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => phaseH D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (massZeroSecondCorrectorRows D))

@[simp] lemma massZeroSecondCorrectorMatrix_apply (D : StationaryModel)
    (V : phaseH D) (k : Fin 4) :
    massZeroSecondCorrectorMatrix D V k = massZeroSecondCorrectorRows D k V := rfl

/-- The literal raw convolution matrix at positive mass. -/
noncomputable def rawSecondCorrectorMatrix (D : StationaryModel) (μ : ℝ)
    (V : phaseH D) : PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => phaseH D)).symm
    (fun k => convolutionOperator D 2 (streamGradientKernelTwo μ k) V)

/-- Positive-mass fidelity: the raw matrix is exactly the physical four-face
operator applied to the same scalar corrector. -/
theorem rawSecondCorrectorMatrix_eq_phaseFaceMap (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) :
    rawSecondCorrectorMatrix D μ V = phaseFaceMap D (streamCorrectorTwo D 2 μ V) := by
  apply PiLp.ext
  intro k
  change convolutionOperator D 2 (streamGradientKernelTwo μ k) V =
    phaseComponentLp D 2 k (streamCorrectorTwo D 2 μ V)
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D 2 hμ]

/-- All four native raw operators assemble into precisely the existing
canonical mass-zero response. -/
theorem massZeroSecondCorrectorMatrix_eq_face (D : StationaryModel) (V : phaseH D) :
    massZeroSecondCorrectorMatrix D V = massZeroFaceTwo D V := by
  apply PiLp.ext
  intro k
  fin_cases k
  · exact massZeroEastCanonical_eq_face D V
  · exact massZeroSouthwestCanonical_eq_face D V
  · exact massZeroDiagonalCanonical_eq_face D V
  · exact massZeroNorthCanonical_eq_face D V

/-- Strong convergence of the complete literal raw matrix in the physical
product `L²` topology for every admissible mass sequence. -/
theorem tendsto_massZeroSecondCorrectorMatrix (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) :
    Tendsto (fun n => rawSecondCorrectorMatrix D (μ n) V) atTop
      (𝓝 (massZeroSecondCorrectorMatrix D V)) := by
  rw [massZeroSecondCorrectorMatrix_eq_face]
  apply (tendsto_massZeroFaceTwo D μ hμpos hμ V).congr'
  exact Eventually.of_forall fun n => (rawSecondCorrectorMatrix_eq_phaseFaceMap D (hμpos n) V).symm

/-- The complete raw matrix retains the physical `sqrt 5` operator bound. -/
theorem norm_massZeroSecondCorrectorMatrix_le (D : StationaryModel) :
    ‖massZeroSecondCorrectorMatrix D‖ ≤ Real.sqrt 5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 5)
  intro V
  rw [massZeroSecondCorrectorMatrix_eq_face]
  exact norm_massZeroFaceTwo_le D referenceMass referenceMass_pos tendsto_referenceMass V

/-- Whole-matrix covariance under the exact checkerboard-augmented action. -/
theorem phaseFaceTranslate_massZeroSecondCorrectorMatrix (D : StationaryModel)
    (a : Lattice) (V : phaseH D) :
    phaseFaceTranslateLp D 2 a (massZeroSecondCorrectorMatrix D V) =
      massZeroSecondCorrectorMatrix D (translateLp D 2 a V) := by
  rw [massZeroSecondCorrectorMatrix_eq_face, massZeroSecondCorrectorMatrix_eq_face]
  exact phaseFaceTranslate_massZeroFaceTwo D referenceMass referenceMass_pos
    tendsto_referenceMass a V

/-- The mass-zero B1A2 symbol is nonzero at a concrete frequency; its value
attains the uniform bound two. -/
theorem firstFamilyB1A2_massless_quarterPeriod :
    firstFamilyB1A2 0 (Real.pi / 2) 0 = 2 * Complex.I := by
  have hexp : unitExp (Real.pi / 2) = Complex.I := by
    rw [unitExp]
    norm_num [Complex.exp_pi_div_two_mul_I]
  simp [firstFamilyB1A2, Transverse.A2, massiveDenominator, massiveLambda,
    Transverse.unitExp]
  apply Complex.ext <;> norm_num [Complex.I_sq]

/-- Native intended-model client: the full raw matrix converges strongly on
the actual nonconstant augmented checkerboard sign of an arbitrary balanced
full-plane limit, and its limit is the canonical physical response. -/
theorem balancedPlane_massZero_rawSecondCorrectorMatrix
    (E : TorusLimit.E1.BalancedPlaneLimit) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => rawSecondCorrectorMatrix E.model (μ n) (phaseObservable E.model))
      atTop (𝓝 (massZeroSecondCorrectorMatrix E.model (phaseObservable E.model))) ∧
    massZeroSecondCorrectorMatrix E.model (phaseObservable E.model) =
      massZeroFaceTwo E.model (phaseObservable E.model) ∧
    phaseObservable E.model ≠ 0 := by
  exact ⟨tendsto_massZeroSecondCorrectorMatrix E.model μ hμpos hμ _,
    massZeroSecondCorrectorMatrix_eq_face E.model _, phaseObservable_ne_zero E.model⟩

/-- Direct native clients of the two newly constructed B1A2 operators on the
same intended model and observable. -/
theorem balancedPlane_massZero_east_and_diagonal
    (E : TorusLimit.E1.BalancedPlaneLimit) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator E.model 2 (streamGradientKernelTwo (μ n) 0)
      (phaseObservable E.model)) atTop
      (𝓝 (massZeroEastCanonical E.model (phaseObservable E.model))) ∧
    Tendsto (fun n => convolutionOperator E.model 2 (streamGradientKernelTwo (μ n) 2)
      (phaseObservable E.model)) atTop
      (𝓝 (massZeroDiagonalCanonical E.model (phaseObservable E.model))) := by
  exact ⟨tendsto_massZeroEastCanonical_apply E.model μ hμpos hμ _,
    tendsto_massZeroDiagonalCanonical_apply E.model μ hμpos hμ _⟩

end

end SquareIce.MassiveMultiplier.MassZeroB1A2Strong.Client
