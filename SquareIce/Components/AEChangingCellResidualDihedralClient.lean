/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDihedralComparison
import SquareIce.InfiniteVolume.NativeCumulativePhaseBlindnessClient
import SquareIce.Components.AEFourfoldChangingCellTransportClient

set_option maxHeartbeats 800000

/-!
# Nonzero finite-orbit client of the direct transposed comparison

The law is the explicit dihedral-and-reversal augmentation of the original
sixteen-sample orbit, now packaged as a stationary model. It is not the
original law. The level-zero all-odd dyadic band is proved nonzero in second
moment. The main client gives positive actual local energy, exact fixed-phase
`F-R` conversion, and the direct residual defect for the reindexed transposed
band at a two-by-two square with unit cell weight.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralModel
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoDuality.AEFourfoldMeanCell.Client
open SquareIce.CelisoDuality.AEFourfoldChangingCell.Client
open TorusLimit FiniteOrbitExample
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

noncomputable section

local instance dihedralClientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The concrete augmented stationary law; its carrier and construction remain
visible through `model_pi`. -/
noncomputable def symmetricModel : StationaryModel :=
  DihedralModel.model FiniteOrbitExample.model

@[simp] theorem symmetricModel_pi :
    symmetricModel.π = finiteOrbitSymmetricLaw := rfl

theorem measurePreserving_transpose_symmetricModel :
    MeasurePreserving transposeEnvironment symmetricModel.π symmetricModel.π := by
  change MeasurePreserving transposeEnvironment finiteOrbitSymmetricLaw
    finiteOrbitSymmetricLaw
  exact measurePreserving_transpose_finiteOrbitSymmetricLaw

theorem measurePreserving_reflect_symmetricModel :
    MeasurePreserving reflectEnvironment symmetricModel.π symmetricModel.π := by
  change MeasurePreserving reflectEnvironment finiteOrbitSymmetricLaw
    finiteOrbitSymmetricLaw
  exact measurePreserving_reflect_finiteOrbitSymmetricLaw

theorem measurePreserving_reverse_symmetricModel :
    MeasurePreserving SquareIce.reverse symmetricModel.π symmetricModel.π := by
  change MeasurePreserving SquareIce.reverse finiteOrbitSymmetricLaw
    finiteOrbitSymmetricLaw
  exact measurePreserving_reverse_finiteOrbitSymmetricLaw

/-- The original all-odd finiteness field transported to the augmented law. -/
theorem symmetricOddFiniteField : ∀ i : OddFaceIndex,
    ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt i.1 ω :=
  DihedralModel.allOddFinite_model orbitOddFiniteField

/-- The literal all-odd actual dyadic bands on the augmented law. -/
noncomputable def symmetricBand (n : ℕ) : AEActualBandData symmetricModel OddFaceIndex :=
  AEActualBandData.dyadicBand symmetricModel symmetricOddFiniteField n

theorem symmetricBand_isSeedSaturated (n : ℕ) :
    (symmetricBand n).IsSeedSaturated :=
  AEActualBandData.saturated_isSeedSaturated symmetricModel
    (dyadicScale n) symmetricOddFiniteField


/-- The original nonzero actual band still has positive source second moment
on the explicit augmented law, with the previously proved `3/64` lower bound.
This nonvacuity statement is about the original one-mark band on that law; it
is not a new evaluation of a physical response. -/
theorem augmented_actualBand_source_second_moment_pos :
    0 < ∫ ω, (actualBand.value seed ω) ^ 2 ∂symmetricModel.π := by
  have h := finiteOrbitSymmetric_source_second_moment_lower
  rw [← symmetricModel_pi] at h
  norm_num at h ⊢
  linarith


/-- The nontrivial datum change in the two-by-two client: both potential and
flux move from the first basis axis to the second. -/
theorem pairEquiv_transposeDatumAxis_native_e0_e0 :
    pairEquiv transposeDatumAxis
      (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0) =
    FiniteCell.pair CelisoTranspose.SquareOrbit.e1 CelisoTranspose.SquareOrbit.e1 := by
  apply pair_ext <;> apply (WithLp.ext_iff 2).mpr <;>
    funext i <;> fin_cases i <;> rfl

/-- Two-by-two nonzero-datum client.  The first conjunct is native coercivity
for the exact band being compared; the second is the exact fixed-phase local
energy conversion; the third is the new direct residual defect for the
transposed marked configuration. -/
theorem symmetricBand_zero_twoByTwo_localEnergy_and_transposedDefect
    (σ : Phase) (hν : 0 < (1 : ℝ)) (i : Axis) :
    let B := symmetricBand 0
    let C := transposedSaturatedData B (symmetricBand_isSeedSaturated 0)
      measurePreserving_transpose_symmetricModel σ
    let U := squareRect 2 (by norm_num)
    let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    0 < localGradientMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν P +
      localResidualMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν P ∧
    1 * localDifferenceMoment U (phaseJointCellDataMap C σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν
        (pairEquiv transposeDatumAxis P) =
      1 * localDifferenceMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν P ∧
    1 * (∫ a, (augmentedResidualZValue C U 1 hν
        (pairEquiv transposeDatumAxis P) i a 0) ^ 2
      ∂(law symmetricModel).prod (offsetLaw U)) ≤
      (∫ τ, centreResponse symmetricModel.π (phaseObservable C τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis P) ∂phaseLaw) -
        2 * inner ℝ CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0 := by
  dsimp only
  let B := symmetricBand 0
  let C := transposedSaturatedData B (symmetricBand_isSeedSaturated 0)
    measurePreserving_transpose_symmetricModel σ
  let U := squareRect 2 (by norm_num)
  let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
    CelisoTranspose.SquareOrbit.e0
  have hP : P ≠ 0 := by
    intro h
    have he : (CelisoTranspose.SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      congrArg WithLp.fst h
    have hn := CelisoDuality.norm_native_e0
    rw [he, norm_zero] at hn
    norm_num at hn
  refine ⟨?_, ?_, ?_⟩
  · exact localEnergy_pos U (phaseJointCellDataMap B σ U 0)
      (symmetricModel.π.prod (offsetLaw U)) 1 hν P hP
  · exact nu_mul_localDifferenceMoment_transposedSaturatedData
      B (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel
      σ (by norm_num) 1 hν P
  · exact augmentedResidualZ_sq_le_phaseCentreResponse_transposedSaturatedData
      B (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel
      σ (by norm_num) 1 hν P i 0

end
end SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
