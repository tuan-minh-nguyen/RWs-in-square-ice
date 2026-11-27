/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCumulativePhaseFourier
import SquareIce.InfiniteVolume.NativeCumulativePhaseBlindnessClient
import SquareIce.Components.NonSingletonActualComponentSignsClient

/-!
# Positive-cutoff client of the phase-retaining dictionary

On the genuine four-torus defect orbit every marked component has radius one
or radius at least three.  Consequently the first dyadic shell `(1,2]` is
empty for every seed, face, phase and sample.  The literal cumulative field at
`N=1` therefore equals the `N=0` field on the whole translation orbit, while
its next shell is genuinely nonzero.  This proves persistence of the charged
value at a positive cutoff; it is not a stability claim at larger cutoffs or
on the intended DKKLM plane law.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.FiniteOrbitExample
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

set_option maxHeartbeats 1600000

/-- Translation on the actual sample orbit, computed modulo four. -/
theorem translate_sampleEnv (w : Lattice) (z : Vertex 4) :
    translate w (sampleEnv z) = sampleEnv (vertexMod 4 w + z) := by
  simpa only [sampleEnv, add_vadd] using
    (periodicLift_translate 4 (z +ᵥ torusHeightIceEnvironment 4 defectHeight) w).symm

/-- Exact marked-component transport between two samples of the translation
orbit. -/
theorem complementComponent_sampleEnv_translate_mod (w : Lattice)
    (hw : EvenFace w) (z : Vertex 4) :
    complementComponent
        (normalizedHeight (sampleEnv (vertexMod 4 w + z))) seed =
      (fun x => x + w) ⁻¹'
        complementComponent (normalizedHeight (sampleEnv z)) (seed + w) := by
  rw [← translate_sampleEnv w z]
  exact ComponentTranslation.complementComponent_normalizedHeight_translate
    (sampleEnv z) hw seed

/-- The four component templates are translates of the zero-sample diamond. -/
theorem complementComponent_sampleEnv_one_one :
    complementComponent (normalizedHeight (sampleEnv ((1, 1) : Vertex 4))) seed =
      envelope (1, 1) := by
  let w : Lattice := (1, 1)
  have hw : EvenFace w := by norm_num [w, EvenFace]
  have hmod : vertexMod 4 w + (0 : Vertex 4) = (1, 1) := by decide +kernel
  rw [← hmod, complementComponent_sampleEnv_translate_mod w hw 0]
  have hrep : seed + w ∈ complementComponent
      (normalizedHeight (sampleEnv (0 : Vertex 4))) seed := by
    rw [complementComponent_sampleEnv_zero]
    simp +decide [envelope, w]
  rw [SaturatedActualPhase.complementComponent_eq_of_mem hrep,
    complementComponent_sampleEnv_zero]
  ext x
  rcases x with ⟨x, y⟩
  simp +decide [envelope, w]
  all_goals omega

/-- Second translated non-singleton template. -/
theorem complementComponent_sampleEnv_one_three :
    complementComponent (normalizedHeight (sampleEnv ((1, 3) : Vertex 4))) seed =
      envelope (1, 3) := by
  let w : Lattice := (1, -1)
  have hw : EvenFace w := by norm_num [w, EvenFace]
  have hmod : vertexMod 4 w + (0 : Vertex 4) = (1, 3) := by decide +kernel
  rw [← hmod, complementComponent_sampleEnv_translate_mod w hw 0]
  have hrep : seed + w ∈ complementComponent
      (normalizedHeight (sampleEnv (0 : Vertex 4))) seed := by
    rw [complementComponent_sampleEnv_zero]
    simp +decide [envelope, w]
  rw [SaturatedActualPhase.complementComponent_eq_of_mem hrep,
    complementComponent_sampleEnv_zero]
  ext x
  rcases x with ⟨x, y⟩
  simp +decide [envelope, w]
  all_goals omega

/-- Third translated non-singleton template. -/
theorem complementComponent_sampleEnv_two_zero :
    complementComponent (normalizedHeight (sampleEnv ((2, 0) : Vertex 4))) seed =
      envelope (2, 0) := by
  let w : Lattice := (2, 0)
  have hw : EvenFace w := by norm_num [w, EvenFace]
  have hmod : vertexMod 4 w + (0 : Vertex 4) = (2, 0) := by decide +kernel
  rw [← hmod, complementComponent_sampleEnv_translate_mod w hw 0]
  have hrep : seed + w ∈ complementComponent
      (normalizedHeight (sampleEnv (0 : Vertex 4))) seed := by
    rw [complementComponent_sampleEnv_zero]
    simp +decide [envelope, w]
  rw [SaturatedActualPhase.complementComponent_eq_of_mem hrep,
    complementComponent_sampleEnv_zero]
  ext x
  rcases x with ⟨x, y⟩
  simp +decide [envelope, w]
  all_goals omega

/-- Distance two between two points of every non-singleton component forces
its `1 + diam` radius to be at least three. -/
theorem three_le_dualRadius_sampleEnv_of_nonSingleton {z : Vertex 4}
    (hz : nonSingleton z) :
    3 ≤ dualRadius (normalizedHeight (sampleEnv z)) seed
      (component_finite_sampleEnv z) := by
  rcases hz with rfl | rfl | rfl | rfl
  · let hC := component_finite_sampleEnv (0 : Vertex 4)
    have hseedFill : seed ∈ dualFill (normalizedHeight (sampleEnv (0 : Vertex 4)))
        seed hC := complementComponent_subset_dualFill odd_seed hC
      (seed_mem_complementComponent _ _)
    have hfar : (3, 0) ∈ complementComponent
        (normalizedHeight (sampleEnv (0 : Vertex 4))) seed := by
      rw [complementComponent_sampleEnv_zero]
      simp +decide
    have hd := dist_le_dualRadius_sub_one hC hseedFill
      (complementComponent_subset_dualFill odd_seed hC hfar)
    rw [dist_integerToPlane] at hd
    norm_num [lInfinityDist, seed] at hd
    simp only [seed] at hd ⊢
    change 3 ≤ dualRadius (normalizedHeight (sampleEnv (0 : Vertex 4))) (1, 0) hC
    linarith
  · let hC := component_finite_sampleEnv (1, 1)
    have hseedFill : seed ∈ dualFill (normalizedHeight (sampleEnv (1, 1))) seed hC :=
      complementComponent_subset_dualFill odd_seed hC
        (seed_mem_complementComponent _ _)
    have hfar : (1, -2) ∈ complementComponent
        (normalizedHeight (sampleEnv (1, 1))) seed := by
      rw [complementComponent_sampleEnv_one_one]
      simp +decide
    have hd := dist_le_dualRadius_sub_one hC hseedFill
      (complementComponent_subset_dualFill odd_seed hC hfar)
    rw [dist_integerToPlane] at hd
    norm_num [lInfinityDist, seed] at hd
    simp only [seed] at hd ⊢
    linarith
  · let hC := component_finite_sampleEnv (1, 3)
    have hseedFill : seed ∈ dualFill (normalizedHeight (sampleEnv (1, 3))) seed hC :=
      complementComponent_subset_dualFill odd_seed hC
        (seed_mem_complementComponent _ _)
    have hfar : (1, 2) ∈ complementComponent
        (normalizedHeight (sampleEnv (1, 3))) seed := by
      rw [complementComponent_sampleEnv_one_three]
      simp +decide
    have hd := dist_le_dualRadius_sub_one hC hseedFill
      (complementComponent_subset_dualFill odd_seed hC hfar)
    rw [dist_integerToPlane] at hd
    norm_num [lInfinityDist, seed] at hd
    simp only [seed] at hd ⊢
    linarith
  · let hC := component_finite_sampleEnv (2, 0)
    have hseedFill : seed ∈ dualFill (normalizedHeight (sampleEnv (2, 0))) seed hC :=
      complementComponent_subset_dualFill odd_seed hC
        (seed_mem_complementComponent _ _)
    have hfar : (-1, 0) ∈ complementComponent
        (normalizedHeight (sampleEnv (2, 0))) seed := by
      rw [complementComponent_sampleEnv_two_zero]
      simp +decide
    have hd := dist_le_dualRadius_sub_one hC hseedFill
      (complementComponent_subset_dualFill odd_seed hC hfar)
    rw [dist_integerToPlane] at hd
    norm_num [lInfinityDist, seed] at hd
    simp only [seed] at hd ⊢
    linarith

/-- Every marked component on the actual orbit is either a singleton of radius
one or a non-singleton of radius at least three. -/
theorem dualRadius_sampleEnv_eq_one_or_three_le {z : Vertex 4}
    (i : OddFaceIndex) (hC : FiniteComponentAt i.1 (sampleEnv z)) :
    dualRadius (normalizedHeight (sampleEnv z)) i.1 hC = 1 ∨
      3 ≤ dualRadius (normalizedHeight (sampleEnv z)) i.1 hC := by
  let w := i.1 - seed
  have hw : EvenFace w := evenFace_sub_of_oddFace i.2 odd_seed
  let z' := vertexMod 4 w + z
  have htr : translate w (sampleEnv z) = sampleEnv z' := translate_sampleEnv w z
  let hCi : FiniteComponentAt (seed + w) (sampleEnv z) := by
    simpa only [w, add_sub_cancel] using hC
  let hCz' := component_finite_sampleEnv z'
  let hCt : FiniteComponentAt seed (translate w (sampleEnv z)) := by
    rw [htr]
    exact hCz'
  have hr := ComponentTranslation.dualRadius_normalizedHeight_translate
    (sampleEnv z) hw seed hCi hCt
  have hr' : dualRadius (normalizedHeight (sampleEnv z')) seed hCz' =
      dualRadius (normalizedHeight (sampleEnv z)) i.1 hC := by
    simpa only [htr, w, add_sub_cancel] using hr
  by_cases hn : nonSingleton z'
  · right
    have hlarge := three_le_dualRadius_sampleEnv_of_nonSingleton hn
    rw [← hr']
    exact hlarge
  · left
    have hcomp : complementComponent (normalizedHeight (sampleEnv z')) seed = {seed} := by
      rw [normalizedHeight_sampleEnv]
      exact component_eq_singleton_of_not_nonSingleton hn
    have hone := SingletonComponent.dualRadius_singleton odd_seed hcomp hCz'
    rw [← hr', hone]

/-- No component can be active in native dyadic level one, regardless of its
potential or face: radius one fails the strict lower endpoint and radius at
least three fails the upper endpoint. -/
theorem not_isActiveAt_dyadic_one_sampleEnv {z : Vertex 4}
    (i : OddFaceIndex) (x : Lattice) :
    ¬ (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 1).IsActiveAt
      i x (sampleEnv z) := by
  rintro ⟨hC, hp, hl, hu⟩
  change dyadicScale 1 < dualRadius (normalizedHeight (sampleEnv z)) i.1 hC at hl
  change dualRadius (normalizedHeight (sampleEnv z)) i.1 hC ≤ 2 * dyadicScale 1 at hu
  rcases dualRadius_sampleEnv_eq_one_or_three_le i hC with hr | hr
  · rw [hr, dyadicScale_succ] at hl
    norm_num at hl
  · rw [dyadicScale_succ] at hu
    norm_num at hu
    linarith

/-- The normalized level-one scalar value vanishes at every face and sample. -/
theorem normalizedValue_dyadic_one_sampleEnv (z : Vertex 4) (x : Lattice) :
    AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 1)
      x (sampleEnv z) = 0 := by
  unfold AEActualBandData.normalizedValue
  apply Finset.sum_eq_zero
  intro i hi
  exact (not_isActiveAt_dyadic_one_sampleEnv i x
    ((AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 1).mem_components.mp hi)).elim

/-- Phase anchoring does not create a level-one contribution. -/
theorem normalizedPhaseValue_dyadic_one_sampleEnv (σ : Phase) (z : Vertex 4)
    (x : Lattice) :
    normalizedPhaseValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 1)
      σ x (sampleEnv z) = 0 := by
  unfold normalizedPhaseValue
  rw [translate_sampleEnv]
  exact normalizedValue_dyadic_one_sampleEnv _ _

/-- Literal cumulative stability from cutoff zero to cutoff one on every sample
of the actual orbit and in both phases. -/
theorem cumulativeOrbit_one_eq_zero (σ : Phase) (z : Vertex 4) (x : Lattice) :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1).toFun
        σ (sampleEnv z) x =
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        σ (sampleEnv z) x := by
  change (∑ n ∈ Finset.range (1 + 1), normalizedPhaseValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField n)
      σ x (sampleEnv z)) =
    ∑ n ∈ Finset.range (0 + 1), normalizedPhaseValue
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField n)
      σ x (sampleEnv z)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    normalizedPhaseValue_dyadic_one_sampleEnv, add_zero]

/-- **Positive-cutoff nonzero cumulative client.**  The old charged value
persists at `N=1`; the new input is the proof that the entire next shell is
empty, not a repetition of the level-zero activity calculation. -/
theorem cumulativeOrbit_phaseOne_origin_ne_zero_levelOne :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1).toFun
      1 (sampleEnv goodOrbitSample) 0 ≠ 0 := by
  rw [cumulativeOrbit_one_eq_zero]
  exact cumulativeOrbit_onePhase_origin_ne_zero

/-- Phase zero remains zero at the origin at positive cutoff one. -/
theorem cumulativeOrbit_phaseZero_origin_levelOne :
    (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1).toFun
      0 (sampleEnv goodOrbitSample) 0 = 0 := by
  rw [cumulativeOrbit_one_eq_zero]
  exact cumulativeOrbit_zeroPhase_origin _

/-- The new scalar mean is nonzero at positive cutoff, so this is not merely a
one-sided tail or an empty-band test. -/
theorem cumulativeOrbit_phaseMean_origin_ne_zero_levelOne :
    (phaseMeanField
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1)).toFun
      (sampleEnv goodOrbitSample) 0 ≠ 0 := by
  rw [phaseMeanField_apply, cumulativeOrbit_phaseZero_origin_levelOne]
  intro hzero
  apply cumulativeOrbit_phaseOne_origin_ne_zero_levelOne
  have h := hzero
  linarith

/-- The odd channel is nonzero as well: phase averaging has not concealed the
sign information. -/
theorem cumulativeOrbit_phaseOdd_origin_ne_zero_levelOne :
    (phaseOddField
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1)).toFun
      (sampleEnv goodOrbitSample) 0 ≠ 0 := by
  rw [phaseOddField_apply, cumulativeOrbit_phaseZero_origin_levelOne]
  intro hzero
  apply cumulativeOrbit_phaseOne_origin_ne_zero_levelOne
  have h := hzero
  linarith

/-- The charged atom has positive mass. -/
private theorem orbitUniform_goodOrbitSample_ne_zero :
    orbitUniform {goodOrbitSample} ≠ 0 := by
  rw [orbitUniform, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp [PMF.uniformOfFintype_apply]

/-- The phase-one/phase-zero origin disagreement persists almost-everywhere
strictly at positive cutoff one. -/
theorem not_ae_cumulativeOrbit_phaseOne_eq_phaseZero_origin_levelOne :
    ¬ (∀ᵐ ω ∂FiniteOrbitExample.model.π,
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1).toFun
        1 ω 0 =
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1).toFun
        0 ω 0) := by
  let F := cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1
  have hms : MeasurableSet {ω | F.toFun 1 ω 0 = F.toFun 0 ω 0} :=
    measurableSet_eq_fun (F.measurable_toFun 1 0) (F.measurable_toFun 0 0)
  intro h
  change ∀ᵐ ω ∂orbitMeasure, F.toFun 1 ω 0 = F.toFun 0 ω 0 at h
  rw [orbitMeasure, ae_map_iff measurable_sampleEnv.aemeasurable hms] at h
  have heq := (ae_iff_of_countable.mp h) goodOrbitSample
    orbitUniform_goodOrbitSample_ne_zero
  apply cumulativeOrbit_phaseOne_ne_phaseZero_origin
  rw [← cumulativeOrbit_one_eq_zero (σ := 1) goodOrbitSample 0,
    ← cumulativeOrbit_one_eq_zero (σ := 0) goodOrbitSample 0]
  exact heq

/-- The old scalar four-face interface is therefore still unavailable at
positive cutoff one, even though the two-channel scalar mean is nonzero. -/
theorem no_orbitOddFiniteField_scalarFaceAgreement_levelOne
    (G : FiniteRangeFaceField) :
    IsEmpty (PhaseZeroScalarFaceAgreement FiniteOrbitExample.model G
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1)) where
  false A := not_ae_cumulativeOrbit_phaseOne_eq_phaseZero_origin_levelOne
    (native_phaseOne_origin_eq_phaseZero_of_origin_negX
      FiniteOrbitExample.model G _ A.origin A.negX)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client.dualRadius_sampleEnv_eq_one_or_three_le
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client.not_isActiveAt_dyadic_one_sampleEnv
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client.cumulativeOrbit_one_eq_zero
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client.cumulativeOrbit_phaseOne_origin_ne_zero_levelOne
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client.cumulativeOrbit_phaseMean_origin_ne_zero_levelOne
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client.cumulativeOrbit_phaseOdd_origin_ne_zero_levelOne
