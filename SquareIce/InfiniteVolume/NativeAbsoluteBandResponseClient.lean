/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandResponse
import SquareIce.InfiniteVolume.BandForcingAbsoluteDatumClient
import SquareIce.InfiniteVolume.NativeSuccessorCellCorrectorClient
import SquareIce.Components.ChangingScaleActualStrictFlux

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Nonzero native cutoff-zero client of the absolute band response

The sample space is the finite product of the sixteen torus translations,
the two checkerboard phases and the four offsets.  The observable is the
literal normalized cumulative cutoff-zero field on the original orbit.  At
`chargedIndex`, its cell datum is `±cornerHeight`, the old zero-stream
coercive energy is one, and the absolute band-face second moment is one.
The complete old-minimizer source is positive and at most four.

A Dirac mass on this finite index is used only to keep the evaluation short;
the observable and its finiteness field are the actual native ones.  This is
a nonzero finite-orbit test of the estimate, not a uniform plane-law or
successor-band smallness assertion.-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.ChangingScaleActualStrictFlux
open SquareIce.FiniteOrbitExample
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- Finite index for an actual torus translation, phase and grid offset.-/
abbrev OrbitTestIndex := (Vertex 4 × Phase) × GridOffset cell22

/-- Embed a finite test index into the actual native augmented carrier.-/
def orbitTestSample (z : OrbitTestIndex) : PhaseAugmented.Ω × GridOffset cell22 :=
  ((sampleEnv z.1.1, z.1.2), z.2)

/-- Literal normalized cumulative cutoff-zero cell data, pulled back only
along the sample index; the bands and their multiplicities are not replaced.-/
def initialOrbitCellData (z : OrbitTestIndex) : Rect.Face cell22 → ℝ :=
  cumulativeNormalizedPhaseCellFaceData FiniteOrbitExample.model orbitOddFiniteField 0
    cell22 (orbitTestSample z) 0

/-- The old zero stream on the same finite test index.-/
def zeroOrbitCellData (_ : OrbitTestIndex) : Rect.Face cell22 → ℝ := fun _ => 0

@[simp] lemma zeroOrbitCellData_eq_zero (z : OrbitTestIndex) :
    zeroOrbitCellData z = (fun _ => 0) := rfl

/-- The charged phase-zero sample whose offset produces the signed corner.-/
def chargedIndex : OrbitTestIndex := (((1, 3), 0), (1, 0))

/-- The sign of the distinguished normalized band value is a unit.-/
lemma chargedBandSign_sq :
    (actualBand.value seed (sampleEnv (3, 3))) ^ 2 = 1 := by
  exact value_sq_of_not_nonSingleton (by decide +kernel)

/-- Evaluation of the literal native cumulative cell at the charged sample.-
The right side is the actual signed corner, not a separate test field.-/
theorem initialOrbitCellData_charged :
    initialOrbitCellData chargedIndex =
      actualBand.value seed (sampleEnv (3, 3)) • cornerHeight := by
  have h := cumulative_cellData_signed_corner
  dsimp only at h
  exact h

/-- On the charged orbit sample the absolute band-face square sum is exactly
one. This is the missing absolute datum, not an increment estimate.-/
theorem initialOrbitCellData_charged_bandFaceSquareSum :
    bandFaceSquareSum (initialOrbitCellData chargedIndex) = 1 := by
  rw [initialOrbitCellData_charged]
  have ha := chargedBandSign_sq
  classical
  norm_num [bandFaceSquareSum, cornerHeight, Fintype.sum_prod_type,
    Fin.sum_univ_succ, sq_abs, ha]

/-- The zero-stream/unit-potential old-minimizer energy is one.-/
theorem zeroOrbitCellData_oldMinimizerEnergySq :
    oldMinimizerEnergySq cell22 1 one_pos (zeroOrbitCellData chargedIndex)
      cornerDatum = 1 := by
  rw [zeroOrbitCellData_eq_zero]
  have h := zeroStream_oldMinimizer_potentialDatum_factor cell22 ![1, 0]
  dsimp only at h
  simpa [oldMinimizerEnergySq, cornerDatum] using h

/-- The charged native signed corner has exactly the same positive complete
source bound as the certified corner. Stream-sign symmetry handles both
possibilities without asserting that the source vanishes.-/
theorem initialOrbitCellData_charged_bandForcing_pos_and_le_four :
    0 < localBandForcingSq cell22 1 one_pos (zeroOrbitCellData chargedIndex)
      (initialOrbitCellData chargedIndex) cornerDatum ∧
    localBandForcingSq cell22 1 one_pos (zeroOrbitCellData chargedIndex)
      (initialOrbitCellData chargedIndex) cornerDatum ≤ 4 := by
  rw [initialOrbitCellData_charged, zeroOrbitCellData_eq_zero]
  rcases cumulative_cellData_corner_sign with ha | ha
  · rw [ha]
    simpa only [one_smul, zeroOrbitCellData, localBandForcingSq, cornerDatum] using
      (cornerHeight_bandForcing_pos_and_le_four)
  · rw [ha]
    simpa only [neg_one_smul, zeroOrbitCellData, localBandForcingSq, cornerDatum,
      FiniteCell.SignSymmetry.Grid.streamOperator_neg, LinearMap.neg_apply,
      norm_neg] using (cornerHeight_bandForcing_pos_and_le_four)

/-- Dirac evaluation of the native absolute band second moment.-/
theorem initialOrbit_absoluteBandSecondMoment_dirac :
    absoluteBandSecondMoment cell22 zeroOrbitCellData initialOrbitCellData
      (Measure.dirac chargedIndex) 1 one_pos cornerDatum = 1 := by
  simp only [absoluteBandSecondMoment, integral_dirac]
  rw [zeroOrbitCellData_oldMinimizerEnergySq,
    initialOrbitCellData_charged_bandFaceSquareSum]
  norm_num

/-- The complete native band source on the charged finite-orbit atom is
strictly positive and bounded by four.-/
theorem initialOrbit_bandForcingIntegral_dirac_pos_and_le_four :
    0 < bandForcingIntegral cell22 zeroOrbitCellData initialOrbitCellData
      (Measure.dirac chargedIndex) 1 one_pos cornerDatum ∧
    bandForcingIntegral cell22 zeroOrbitCellData initialOrbitCellData
      (Measure.dirac chargedIndex) 1 one_pos cornerDatum ≤ 4 := by
  simpa only [bandForcingIntegral, integral_dirac] using
    initialOrbitCellData_charged_bandForcing_pos_and_le_four

/-- **Nontrivial normalized native client.** The absolute statistic is exactly
one and the complete source is nonzero. The general response theorem then
gives, at unit rate on `cell22`, `Mλ ≤ 128λ+16`, `R≤64` and local `D≤160`.
Every response/source integrability premise is discharged on the finite index
space. The much sharper `B≤4` is retained separately rather than replacing it
by the generic Cauchy constant.-/
theorem finiteOrbit_initial_absoluteBand_response_client {lambda : ℝ}
    (hlambda : 0 < lambda) :
    0 < bandForcingIntegral cell22 zeroOrbitCellData initialOrbitCellData
        (Measure.dirac chargedIndex) 1 one_pos cornerDatum ∧
    bandForcingIntegral cell22 zeroOrbitCellData initialOrbitCellData
        (Measure.dirac chargedIndex) 1 one_pos cornerDatum ≤ 4 ∧
    absoluteBandSecondMoment cell22 zeroOrbitCellData initialOrbitCellData
        (Measure.dirac chargedIndex) 1 one_pos cornerDatum = 1 ∧
    cellMassivePrimalDifferenceIntegral cell22 zeroOrbitCellData initialOrbitCellData
        (Measure.dirac chargedIndex) 1 one_pos cornerDatum lambda ≤
      128 * lambda + 16 ∧
    normalizedResidualDifferenceIntegral cell22 zeroOrbitCellData initialOrbitCellData
        (Measure.dirac chargedIndex) 1 one_pos cornerDatum ≤ 64 ∧
    dualResidualDifferenceIntegral cell22 zeroOrbitCellData initialOrbitCellData
        (Measure.dirac chargedIndex) 1 one_pos cornerDatum ≤ 160 := by
  have hsum : ∀ z, initialOrbitCellData z =
      zeroOrbitCellData z + initialOrbitCellData z := by
    intro z
    rw [zeroOrbitCellData_eq_zero]
    funext f
    simp
  have hM := cellMassivePrimalDifferenceIntegral_le_absoluteBandSecondMoment
    cell22 zeroOrbitCellData initialOrbitCellData initialOrbitCellData
    (Measure.dirac chargedIndex) 1 one_pos cornerDatum hlambda.le hsum
    Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
  have hR := normalizedResidualDifferenceIntegral_le_absoluteBandSecondMoment
    cell22 zeroOrbitCellData initialOrbitCellData initialOrbitCellData
    (Measure.dirac chargedIndex) 1 one_pos cornerDatum hsum
    Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
  have hD := dualResidualDifferenceIntegral_le_absoluteBandSecondMoment
    cell22 zeroOrbitCellData initialOrbitCellData initialOrbitCellData
    (Measure.dirac chargedIndex) 1 one_pos cornerDatum hsum
    Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
  rw [initialOrbit_absoluteBandSecondMoment_dirac] at hM hR hD
  norm_num at hM hR hD
  have hM' : cellMassivePrimalDifferenceIntegral cell22 zeroOrbitCellData
      initialOrbitCellData (Measure.dirac chargedIndex) 1 one_pos cornerDatum lambda ≤
      128 * lambda + 16 := by
    calc
      _ ≤ (2 * lambda * 4 + 1) * 16 := hM
      _ = _ := by ring
  exact ⟨initialOrbit_bandForcingIntegral_dirac_pos_and_le_four.1,
    initialOrbit_bandForcingIntegral_dirac_pos_and_le_four.2,
    initialOrbit_absoluteBandSecondMoment_dirac, hM', hR, hD⟩

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Client
