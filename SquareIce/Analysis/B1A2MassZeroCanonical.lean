import SquareIce.Analysis.B1A2MassZeroSpectralStrong
import SquareIce.Analysis.B2A2MassZeroCanonical

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Canonical global mass-zero B1A2 rows

The spectral strong construction is promoted to bounded operators on every
actual nonperiodic augmented Hilbert space.  Interleaving two positive mass
sequences identifies their limits, so the reference-mass east and diagonal
operators are independent of the approximation.  Both commute with the exact
checkerboard-augmented translation and retain the physical B1A2 row bound.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroB1A2Strong

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier.MassZeroGlobalStrong
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin

noncomputable section

/-- Pointwise east strong limit with a common mass sequence and exact physical
covariance for every vector. -/
def massZeroEastPointwise (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D → phaseH D :=
  fun V => massZeroEastStrongLimit D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- Strong convergence at every vector in the product topology needed by the
global continuous-linear-map construction. -/
theorem tendsto_massZeroEast_pointwise (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n V => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V)
      atTop (𝓝 (massZeroEastPointwise D μ hμpos hμ)) := by
  apply tendsto_pi_nhds.mpr
  intro V
  exact tendsto_massZeroEastStrongLimit D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- The global east mass-zero operator for one admissible mass sequence. -/
def massZeroEastGlobal (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    phaseH D →L[ℂ] phaseH D :=
  ContinuousLinearMap.ofTendstoOfBoundedRange
    (massZeroEastPointwise D μ hμpos hμ)
    (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0))
    (tendsto_massZeroEast_pointwise D μ hμpos hμ)
    (isBounded_iff_forall_norm_le.mpr ⟨2 * SquareIce.Stream.faceScale, by
      intro A hA
      obtain ⟨n, rfl⟩ := hA
      exact norm_convolutionOperator_streamGradientTwo_zero_L2_of_orderedMikhlin D (hμpos n)⟩)

/-- Strong convergence to the global east operator. -/
theorem tendsto_massZeroEastGlobal_apply (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V)
      atTop (𝓝 (massZeroEastGlobal D μ hμpos hμ V)) := by
  exact (tendsto_pi_nhds.mp (tendsto_massZeroEast_pointwise D μ hμpos hμ)) V

/-- Exact physical operator-norm bound of the east limit. -/
theorem norm_massZeroEastGlobal_le (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroEastGlobal D μ hμpos hμ‖ ≤ 2 * SquareIce.Stream.faceScale := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) faceScale_nonneg)
  intro V
  exact norm_massZeroEastStrongLimit_le D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- The east mass-zero limit covaries with the exact augmented translation,
including its checkerboard-phase update. -/
theorem massZeroEastGlobal_translate (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (z : Lattice) (V : phaseH D) :
    massZeroEastGlobal D μ hμpos hμ (translateLp D 2 z V) =
      translateLp D 2 z (massZeroEastGlobal D μ hμpos hμ V) := by
  have hleft := tendsto_massZeroEastGlobal_apply D μ hμpos hμ (translateLp D 2 z V)
  have hright₀ := (translateLp D 2 z).continuous.tendsto
    (massZeroEastGlobal D μ hμpos hμ V)
  have hright₀ := hright₀.comp (tendsto_massZeroEastGlobal_apply D μ hμpos hμ V)
  have hcomm (n : ℕ) :
      convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) (translateLp D 2 z V) =
        translateLp D 2 z (convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V) :=
    congrArg (fun L : phaseH D →L[ℂ] phaseH D => L V)
      (convolutionOperator_comp_translate_comm D 2 z
        (summable_streamGradientKernelTwo (hμpos n) 0))
  have hright : Tendsto (fun n =>
      convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) (translateLp D 2 z V))
      atTop (𝓝 (translateLp D 2 z (massZeroEastGlobal D μ hμpos hμ V))) := by
    apply hright₀.congr'
    filter_upwards with n
    exact (hcomm n).symm
  exact tendsto_nhds_unique hleft hright

/-- Pointwise diagonal strong limit on the same law and mass sequence. -/
def massZeroDiagonalPointwise (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) : phaseH D → phaseH D :=
  fun V => massZeroDiagonalStrongLimit D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- Strong diagonal convergence in the product topology. -/
theorem tendsto_massZeroDiagonal_pointwise (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n V => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V)
      atTop (𝓝 (massZeroDiagonalPointwise D μ hμpos hμ)) := by
  apply tendsto_pi_nhds.mpr
  intro V
  exact tendsto_massZeroDiagonalStrongLimit D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- The global diagonal mass-zero operator for one mass sequence. -/
def massZeroDiagonalGlobal (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    phaseH D →L[ℂ] phaseH D :=
  ContinuousLinearMap.ofTendstoOfBoundedRange
    (massZeroDiagonalPointwise D μ hμpos hμ)
    (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2))
    (tendsto_massZeroDiagonal_pointwise D μ hμpos hμ)
    (isBounded_iff_forall_norm_le.mpr ⟨2 * SquareIce.Stream.faceScale, by
      intro A hA
      obtain ⟨n, rfl⟩ := hA
      exact norm_convolutionOperator_streamGradientTwo_two_L2_of_orderedMikhlin D (hμpos n)⟩)

/-- Strong convergence to the global diagonal operator. -/
theorem tendsto_massZeroDiagonalGlobal_apply (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V)
      atTop (𝓝 (massZeroDiagonalGlobal D μ hμpos hμ V)) := by
  exact (tendsto_pi_nhds.mp (tendsto_massZeroDiagonal_pointwise D μ hμpos hμ)) V

/-- Exact physical operator-norm bound of the diagonal limit. -/
theorem norm_massZeroDiagonalGlobal_le (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ‖massZeroDiagonalGlobal D μ hμpos hμ‖ ≤ 2 * SquareIce.Stream.faceScale := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) faceScale_nonneg)
  intro V
  exact norm_massZeroDiagonalStrongLimit_le D V (vectorSpectralMeasure D V)
    (vectorSpectralMeasure_moments D V) μ hμpos hμ

/-- The diagonal mass-zero limit also covaries with augmented translation. -/
theorem massZeroDiagonalGlobal_translate (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (z : Lattice) (V : phaseH D) :
    massZeroDiagonalGlobal D μ hμpos hμ (translateLp D 2 z V) =
      translateLp D 2 z (massZeroDiagonalGlobal D μ hμpos hμ V) := by
  have hleft := tendsto_massZeroDiagonalGlobal_apply D μ hμpos hμ (translateLp D 2 z V)
  have hright₀ := (translateLp D 2 z).continuous.tendsto
    (massZeroDiagonalGlobal D μ hμpos hμ V)
  have hright₀ := hright₀.comp (tendsto_massZeroDiagonalGlobal_apply D μ hμpos hμ V)
  have hcomm (n : ℕ) :
      convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) (translateLp D 2 z V) =
        translateLp D 2 z (convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V) :=
    congrArg (fun L : phaseH D →L[ℂ] phaseH D => L V)
      (convolutionOperator_comp_translate_comm D 2 z
        (summable_streamGradientKernelTwo (hμpos n) 2))
  have hright : Tendsto (fun n =>
      convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) (translateLp D 2 z V))
      atTop (𝓝 (translateLp D 2 z (massZeroDiagonalGlobal D μ hμpos hμ V))) := by
    apply hright₀.congr'
    filter_upwards with n
    exact (hcomm n).symm
  exact tendsto_nhds_unique hleft hright

private lemma tendsto_two_mul_atTop_b1A2 :
    Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩

private lemma tendsto_two_mul_add_one_atTop_b1A2 :
    Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩

/-- The east strong limit is independent of the positive mass sequence. -/
theorem massZeroEastGlobal_apply_eq (D : StationaryModel)
    (μ ν : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hνpos : ∀ n, 0 < ν n)
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0))
    (V : phaseH D) :
    massZeroEastGlobal D μ hμpos hμ V = massZeroEastGlobal D ν hνpos hν V := by
  let κ := alternateMass μ ν
  have hκpos : ∀ n, 0 < κ n := alternateMass_pos hμpos hνpos
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_alternateMass hμ hν
  have hmix := tendsto_massZeroEastGlobal_apply D κ hκpos hκ V
  have heven : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V)
      atTop (𝓝 (massZeroEastGlobal D κ hκpos hκ V)) := by
    have hsub := hmix.comp tendsto_two_mul_atTop_b1A2
    have hfun : (fun n => convolutionOperator D 2
        (streamGradientKernelTwo (κ (2 * n)) 0) V) =
        (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V) := by
      funext n
      rw [show κ (2 * n) = μ n from alternateMass_two_mul μ ν n]
    simp only [Function.comp_def] at hsub
    rw [hfun] at hsub
    exact hsub
  have hodd : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (ν n) 0) V)
      atTop (𝓝 (massZeroEastGlobal D κ hκpos hκ V)) := by
    have hsub := hmix.comp tendsto_two_mul_add_one_atTop_b1A2
    have hfun : (fun n => convolutionOperator D 2
        (streamGradientKernelTwo (κ (2 * n + 1)) 0) V) =
        (fun n => convolutionOperator D 2 (streamGradientKernelTwo (ν n) 0) V) := by
      funext n
      rw [show κ (2 * n + 1) = ν n from alternateMass_two_mul_add_one μ ν n]
    simp only [Function.comp_def] at hsub
    rw [hfun] at hsub
    exact hsub
  exact (tendsto_nhds_unique
    (tendsto_massZeroEastGlobal_apply D μ hμpos hμ V) heven).trans
    (tendsto_nhds_unique
      (tendsto_massZeroEastGlobal_apply D ν hνpos hν V) hodd).symm

/-- The diagonal strong limit is independent of the positive mass sequence. -/
theorem massZeroDiagonalGlobal_apply_eq (D : StationaryModel)
    (μ ν : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hνpos : ∀ n, 0 < ν n)
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0))
    (V : phaseH D) :
    massZeroDiagonalGlobal D μ hμpos hμ V =
      massZeroDiagonalGlobal D ν hνpos hν V := by
  let κ := alternateMass μ ν
  have hκpos : ∀ n, 0 < κ n := alternateMass_pos hμpos hνpos
  have hκ : Tendsto κ atTop (𝓝 0) := tendsto_alternateMass hμ hν
  have hmix := tendsto_massZeroDiagonalGlobal_apply D κ hκpos hκ V
  have heven : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V)
      atTop (𝓝 (massZeroDiagonalGlobal D κ hκpos hκ V)) := by
    have hsub := hmix.comp tendsto_two_mul_atTop_b1A2
    have hfun : (fun n => convolutionOperator D 2
        (streamGradientKernelTwo (κ (2 * n)) 2) V) =
        (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V) := by
      funext n
      rw [show κ (2 * n) = μ n from alternateMass_two_mul μ ν n]
    simp only [Function.comp_def] at hsub
    rw [hfun] at hsub
    exact hsub
  have hodd : Tendsto
      (fun n => convolutionOperator D 2 (streamGradientKernelTwo (ν n) 2) V)
      atTop (𝓝 (massZeroDiagonalGlobal D κ hκpos hκ V)) := by
    have hsub := hmix.comp tendsto_two_mul_add_one_atTop_b1A2
    have hfun : (fun n => convolutionOperator D 2
        (streamGradientKernelTwo (κ (2 * n + 1)) 2) V) =
        (fun n => convolutionOperator D 2 (streamGradientKernelTwo (ν n) 2) V) := by
      funext n
      rw [show κ (2 * n + 1) = ν n from alternateMass_two_mul_add_one μ ν n]
    simp only [Function.comp_def] at hsub
    rw [hfun] at hsub
    exact hsub
  exact (tendsto_nhds_unique
    (tendsto_massZeroDiagonalGlobal_apply D μ hμpos hμ V) heven).trans
    (tendsto_nhds_unique
      (tendsto_massZeroDiagonalGlobal_apply D ν hνpos hν V) hodd).symm

/-- Operator-level mass-sequence independence for the east row. -/
theorem massZeroEastGlobal_eq (D : StationaryModel)
    (μ ν : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hνpos : ∀ n, 0 < ν n)
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0)) :
    massZeroEastGlobal D μ hμpos hμ = massZeroEastGlobal D ν hνpos hν := by
  apply ContinuousLinearMap.ext
  intro V
  exact massZeroEastGlobal_apply_eq D μ ν hμpos hνpos hμ hν V

/-- Operator-level mass-sequence independence for the diagonal row. -/
theorem massZeroDiagonalGlobal_eq (D : StationaryModel)
    (μ ν : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hνpos : ∀ n, 0 < ν n)
    (hμ : Tendsto μ atTop (𝓝 0)) (hν : Tendsto ν atTop (𝓝 0)) :
    massZeroDiagonalGlobal D μ hμpos hμ = massZeroDiagonalGlobal D ν hνpos hν := by
  apply ContinuousLinearMap.ext
  intro V
  exact massZeroDiagonalGlobal_apply_eq D μ ν hμpos hνpos hμ hν V

/-- Canonical east mass-zero operator, independent of any mass approximation. -/
def massZeroEastCanonical (D : StationaryModel) : phaseH D →L[ℂ] phaseH D :=
  massZeroEastGlobal D referenceMass referenceMass_pos tendsto_referenceMass

/-- Canonical diagonal mass-zero operator on the same carrier. -/
def massZeroDiagonalCanonical (D : StationaryModel) : phaseH D →L[ℂ] phaseH D :=
  massZeroDiagonalGlobal D referenceMass referenceMass_pos tendsto_referenceMass

theorem massZeroEastGlobal_eq_canonical (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    massZeroEastGlobal D μ hμpos hμ = massZeroEastCanonical D :=
  massZeroEastGlobal_eq D μ referenceMass hμpos referenceMass_pos hμ
    tendsto_referenceMass

theorem massZeroDiagonalGlobal_eq_canonical (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    massZeroDiagonalGlobal D μ hμpos hμ = massZeroDiagonalCanonical D :=
  massZeroDiagonalGlobal_eq D μ referenceMass hμpos referenceMass_pos hμ
    tendsto_referenceMass

/-- Every admissible mass sequence converges strongly to the canonical east
operator. -/
theorem tendsto_massZeroEastCanonical_apply (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 0) V)
      atTop (𝓝 (massZeroEastCanonical D V)) := by
  rw [← massZeroEastGlobal_eq_canonical D μ hμpos hμ]
  exact tendsto_massZeroEastGlobal_apply D μ hμpos hμ V

/-- Every admissible mass sequence converges strongly to the canonical
diagonal operator. -/
theorem tendsto_massZeroDiagonalCanonical_apply (D : StationaryModel)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (streamGradientKernelTwo (μ n) 2) V)
      atTop (𝓝 (massZeroDiagonalCanonical D V)) := by
  rw [← massZeroDiagonalGlobal_eq_canonical D μ hμpos hμ]
  exact tendsto_massZeroDiagonalGlobal_apply D μ hμpos hμ V

/-- Exact physical operator-norm bound of the canonical east row. -/
theorem norm_massZeroEastCanonical_le (D : StationaryModel) :
    ‖massZeroEastCanonical D‖ ≤ 2 * SquareIce.Stream.faceScale :=
  norm_massZeroEastGlobal_le D referenceMass referenceMass_pos tendsto_referenceMass

/-- Exact physical operator-norm bound of the canonical diagonal row. -/
theorem norm_massZeroDiagonalCanonical_le (D : StationaryModel) :
    ‖massZeroDiagonalCanonical D‖ ≤ 2 * SquareIce.Stream.faceScale :=
  norm_massZeroDiagonalGlobal_le D referenceMass referenceMass_pos tendsto_referenceMass

/-- The canonical east row retains exact augmented translation covariance. -/
theorem massZeroEastCanonical_translate (D : StationaryModel)
    (z : Lattice) (V : phaseH D) :
    massZeroEastCanonical D (translateLp D 2 z V) =
      translateLp D 2 z (massZeroEastCanonical D V) :=
  massZeroEastGlobal_translate D referenceMass referenceMass_pos
    tendsto_referenceMass z V

/-- The canonical diagonal row retains exact augmented translation covariance. -/
theorem massZeroDiagonalCanonical_translate (D : StationaryModel)
    (z : Lattice) (V : phaseH D) :
    massZeroDiagonalCanonical D (translateLp D 2 z V) =
      translateLp D 2 z (massZeroDiagonalCanonical D V) :=
  massZeroDiagonalGlobal_translate D referenceMass referenceMass_pos
    tendsto_referenceMass z V

end

end SquareIce.MassiveMultiplier.MassZeroB1A2Strong
