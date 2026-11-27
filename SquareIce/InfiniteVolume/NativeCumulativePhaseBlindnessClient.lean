/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCumulativePhaseBlindness
import SquareIce.Analysis.CumulativeNonperiodicSpectralClient

/-!
# A positive-mass obstruction for the literal cumulative field

On the genuine sixteen-environment square-ice translation orbit, the level-zero
`cumulativeNormalizedPhaseField` has phase zero equal to zero at the origin on
every environment.  Its phase-one origin value is nonzero at the charged
sample.  Thus even the origin/negative-`x` part of the scalar face-agreement
interface is impossible, for every fully covariant finite-range `G`.

The proof uses the actual all-odd-seed cumulative dyadic band at its canonical
level zero.  It does not use `evenAnchorExtension`, a replacement phase field,
an auxiliary cutoff outside the canonical dyadic family, or an assertion about
the intended balanced plane law.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.FiniteOrbitExample
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

noncomputable section

/-- Stationarity propagates the one-seed finite-component law to every odd
face, since two odd faces differ by an even translation.  This supplies the
actual finiteness field used by the cumulative dyadic bands on the orbit. -/
theorem orbitOddFiniteField : ∀ i : OddFaceIndex,
    ∀ᵐ ω ∂FiniteOrbitExample.model.π, FiniteComponentAt i.1 ω := by
  intro i
  let z := i.1 - seed
  have hz : EvenFace z := evenFace_sub_of_oddFace i.2 odd_seed
  have hbase : ∀ᵐ ω ∂FiniteOrbitExample.model.π, FiniteComponentAt seed ω :=
    actualBand.finiteComponent_ae ()
  filter_upwards [FiniteOrbitExample.model.ae_translate z hbase] with ω hω
  have h := (finiteComponentAt_translate_iff ω hz seed).mp hω
  simpa only [z, add_sub_cancel] using h

/-- Translation on the actual four-torus orbit. -/
private theorem translate_sampleEnv (w : Lattice) (z : Vertex 4) :
    translate w (sampleEnv z) = sampleEnv (vertexMod 4 w + z) := by
  simpa only [sampleEnv, add_vadd] using
    (periodicLift_translate 4 (z +ᵥ torusHeightIceEnvironment 4 defectHeight) w).symm

/-- Every nonexceptional sample has its marked singleton in the literal zeroth
all-odd-seed dyadic band. -/
theorem isActiveAt_orbitOddFiniteField_zero_of_not_nonSingleton
    {z : Vertex 4} (hz : ¬ nonSingleton z) :
    (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0).IsActiveAt
      ⟨seed, odd_seed⟩ seed (sampleEnv z) := by
  let hC := component_finite_sampleEnv z
  have hcomp : complementComponent (normalizedHeight (sampleEnv z)) seed = {seed} := by
    rw [normalizedHeight_sampleEnv]
    exact component_eq_singleton_of_not_nonSingleton hz
  have hr : dualRadius (normalizedHeight (sampleEnv z)) seed hC = 1 :=
    SingletonComponent.dualRadius_singleton odd_seed hcomp hC
  have hp : componentPotential (normalizedHeight (sampleEnv z)) seed hC seed ≠ 0 := by
    have ho := odd_componentPotential_of_mem (normalizedHeight (sampleEnv z))
      odd_seed hC (seed_mem_complementComponent _ _)
    intro hzero
    rw [hzero] at ho
    norm_num at ho
  refine ⟨hC, hp, ?_, ?_⟩
  · change dyadicScale 0 < dualRadius (normalizedHeight (sampleEnv z)) seed hC
    rw [hr, dyadicScale_zero]
    norm_num
  · change dualRadius (normalizedHeight (sampleEnv z)) seed hC ≤ 2 * dyadicScale 0
    rw [hr, dyadicScale_zero]
    norm_num

/-- The normalized phase-zero origin of the literal level-zero cumulative
field is zero at every orbit environment. -/
theorem cumulativeOrbit_zeroPhase_origin (ω : Environment) :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
      0 ω 0 = 0 := by
  change (∑ n ∈ Finset.range (0 + 1),
    normalizedPhaseValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField n)
      0 0 ω) = 0
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    normalizedPhaseValue_zero]
  exact normalizedValue_dyadic_zero_origin FiniteOrbitExample.model orbitOddFiniteField ω

/-- An even two-anchor shift identifies the phase-one origin value with the
marked seed value on a nonexceptional sample. -/
theorem cumulativeOrbit_onePhase_origin_eq_shiftedSeed :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
      1 (sampleEnv goodOrbitSample) 0 =
    AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0)
      seed (sampleEnv (3, 1)) := by
  change (∑ n ∈ Finset.range (0 + 1),
    normalizedPhaseValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField n)
      1 0 (sampleEnv goodOrbitSample)) = _
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    normalizedPhaseValue_one, zero_sub]
  have haa : EvenFace (phaseOneAnchor + phaseOneAnchor) :=
    ComponentTranslation.evenFace_add_of_odd_of_odd
      oddFace_phaseOneAnchor oddFace_phaseOneAnchor
  have hcov := normalizedValue_translate_of_isSeedSaturated
    (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0)
    (AEActualBandData.saturated_isSeedSaturated FiniteOrbitExample.model
      (dyadicScale 0) orbitOddFiniteField)
    (phaseOneAnchor + phaseOneAnchor) haa (-phaseOneAnchor)
    (translate (-phaseOneAnchor) (sampleEnv goodOrbitSample))
  have htrans : translate (phaseOneAnchor + phaseOneAnchor)
      (translate (-phaseOneAnchor) (sampleEnv goodOrbitSample)) =
      translate phaseOneAnchor (sampleEnv goodOrbitSample) := by
    rw [translate_translate]
    congr 1
  have hface : -phaseOneAnchor + (phaseOneAnchor + phaseOneAnchor) = seed := by
    change -phaseOneAnchor + (phaseOneAnchor + phaseOneAnchor) = phaseOneAnchor
    abel
  rw [htrans, hface] at hcov
  have hshift : translate (-phaseOneAnchor) (sampleEnv goodOrbitSample) =
      sampleEnv (3, 1) := by
    rw [translate_sampleEnv]
    congr 1
  rw [hshift] at hcov
  exact hcov

/-- The literal cumulative phase-one origin value is nonzero on the charged
sample.  This is the value that scalar origin/negative-`x` promotion forces to
vanish by `cumulativeOrbit_zeroPhase_origin`. -/
theorem cumulativeOrbit_onePhase_origin_ne_zero :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
      1 (sampleEnv goodOrbitSample) 0 ≠ 0 := by
  rw [cumulativeOrbit_onePhase_origin_eq_shiftedSeed]
  apply normalizedValue_dyadic_zero_ne_zero_of_isActiveAt odd_seed
  exact isActiveAt_orbitOddFiniteField_zero_of_not_nonSingleton (by decide +kernel)

/-- Consequently phase one and phase zero of the actual cumulative field
 differ, not merely their unproved finite-range representatives. -/
theorem cumulativeOrbit_phaseOne_ne_phaseZero_origin :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
      1 (sampleEnv goodOrbitSample) 0 ≠
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
      0 (sampleEnv goodOrbitSample) 0 := by
  rw [cumulativeOrbit_zeroPhase_origin]
  exact cumulativeOrbit_onePhase_origin_ne_zero

/-- The same charged-sample statement relative to the original unphased
cumulative field, using its pointwise identification with phase zero. -/
theorem cumulativeOrbit_phaseOne_ne_unphased_origin :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
      1 (sampleEnv goodOrbitSample) 0 ≠
    (cumulativeUnphasedFaceField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
      (sampleEnv goodOrbitSample) 0 := by
  rw [← cumulativeNormalizedPhaseField_zero_eq_unphased]
  exact cumulativeOrbit_phaseOne_ne_phaseZero_origin

/-- The charged orbit atom has positive mass. -/
private theorem orbitUniform_goodOrbitSample_ne_zero :
    orbitUniform {goodOrbitSample} ≠ 0 := by
  rw [orbitUniform, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp [PMF.uniformOfFintype_apply]

/-- Phase-one/phase-zero equality fails with positive measure for the literal
cumulative field, already at the origin. -/
theorem not_ae_cumulativeOrbit_phaseOne_eq_phaseZero_origin :
    ¬ (∀ᵐ ω ∂FiniteOrbitExample.model.π,
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        1 ω 0 =
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        0 ω 0) := by
  let F := cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0
  have hms : MeasurableSet {ω | F.toFun 1 ω 0 = F.toFun 0 ω 0} :=
    measurableSet_eq_fun (F.measurable_toFun 1 0) (F.measurable_toFun 0 0)
  intro h
  change ∀ᵐ ω ∂orbitMeasure, F.toFun 1 ω 0 = F.toFun 0 ω 0 at h
  rw [orbitMeasure, ae_map_iff measurable_sampleEnv.aemeasurable hms] at h
  have heq := (ae_iff_of_countable.mp h) goodOrbitSample
    orbitUniform_goodOrbitSample_ne_zero
  exact cumulativeOrbit_phaseOne_ne_phaseZero_origin heq

/-- The positive-measure obstruction also applies verbatim to the original
unphased cumulative field, rather than only to the phase-zero representative. -/
theorem not_ae_cumulativeOrbit_phaseOne_eq_unphased_origin :
    ¬ (∀ᵐ ω ∂FiniteOrbitExample.model.π,
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        1 ω 0 =
      (cumulativeUnphasedFaceField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        ω 0) := by
  simpa only [cumulativeNormalizedPhaseField_zero_eq_unphased] using
    not_ae_cumulativeOrbit_phaseOne_eq_phaseZero_origin

/-- **No scalar promoter, even using only two faces.**  A fully covariant
finite-range scalar field cannot simultaneously have the required origin and
negative-`x` agreements with the literal level-zero cumulative phase field. -/
theorem no_orbitOddFiniteField_origin_negX_promoter (G : FiniteRangeFaceField) :
    ¬ ((∀ᵐ ω ∂FiniteOrbitExample.model.π,
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        0 ω 0 = G.data.toFun ω 0) ∧
      (∀ᵐ ω ∂FiniteOrbitExample.model.π,
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        0 ω (-step 0) = G.data.toFun ω (-step 0))) := by
  rintro ⟨h0, hX⟩
  apply not_ae_cumulativeOrbit_phaseOne_eq_phaseZero_origin
  exact native_phaseOne_origin_eq_phaseZero_of_origin_negX
    FiniteOrbitExample.model G _ h0 hX

/-- In particular the full four-face `PhaseZeroScalarFaceAgreement` is empty
for the actual cumulative object, for every scalar `G`. -/
theorem no_orbitOddFiniteField_scalarFaceAgreement (G : FiniteRangeFaceField) :
    IsEmpty (PhaseZeroScalarFaceAgreement FiniteOrbitExample.model G
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0)) where
  false A := no_orbitOddFiniteField_origin_negX_promoter G ⟨A.origin, A.negX⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.orbitOddFiniteField
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.isActiveAt_orbitOddFiniteField_zero_of_not_nonSingleton
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.cumulativeOrbit_zeroPhase_origin
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.cumulativeOrbit_onePhase_origin_eq_shiftedSeed
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.cumulativeOrbit_onePhase_origin_ne_zero
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.cumulativeOrbit_phaseOne_ne_phaseZero_origin
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.cumulativeOrbit_phaseOne_ne_unphased_origin
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.not_ae_cumulativeOrbit_phaseOne_eq_phaseZero_origin
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.not_ae_cumulativeOrbit_phaseOne_eq_unphased_origin
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.no_orbitOddFiniteField_origin_negX_promoter
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.no_orbitOddFiniteField_scalarFaceAgreement
