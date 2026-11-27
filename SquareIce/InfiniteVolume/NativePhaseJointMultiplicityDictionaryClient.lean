/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseJointMultiplicityDictionary
import SquareIce.InfiniteVolume.NativeCumulativePhaseBlindnessClient
import SquareIce.Components.ActualFullPlaneComponentStatisticsClient

/-!
# Concrete raw/normalized fidelity checks

The genuine finite square-ice orbit supplies both sides of the level-zero
dictionary.  On the charged good sample, the all-odd dyadic band is active at
the marked face and its raw value is nonzero.  The general level-zero theorem
identifies this with the native one-copy value, so the compatible client is
not vacuous.

Separately, the four-point defect sample has marked multiplicity four.  Its
raw complete component is four times its normalized complete component, and
these objects are not equal.  This is a counterexample to silently replacing
raw saturated summands by normalized summands.  It is deliberately not
claimed to be a counterexample at a particular dyadic cutoff or to the new
fair residual estimate.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseJointFidelity.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseJointFidelity
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.FiniteOrbitExample
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- The marked face is active in the actual all-odd level-zero dyadic band on
the charged good orbit sample. -/
theorem orbitGoodSample_dyadicZero_active :
    (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0).IsActiveAt
      ⟨FiniteOrbitExample.seed, odd_seed⟩ FiniteOrbitExample.seed
        (sampleEnv goodOrbitSample) :=
  isActiveAt_orbitOddFiniteField_zero_of_not_nonSingleton goodOrbitSample_not_nonSingleton

/-- The exact raw/native normalization bridge instantiated on the actual
sixteen-environment orbit, with no symmetrized replacement law. -/
theorem orbit_dyadicZero_raw_eq_normalized (z : Vertex 4) (x : Lattice) :
    (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0).value
        x (sampleEnv z) =
      AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0)
        x (sampleEnv z) :=
  value_dyadic_zero_eq_normalizedValue FiniteOrbitExample.model orbitOddFiniteField x _

/-- The raw level-zero field whose fair cell data was identified with the
native cumulative field is genuinely nonzero on the charged sample. -/
theorem orbitGoodSample_raw_dyadicZero_ne_zero :
    (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0).value
      FiniteOrbitExample.seed (sampleEnv goodOrbitSample) ≠ 0 := by
  rw [orbit_dyadicZero_raw_eq_normalized]
  exact normalizedValue_dyadic_zero_ne_zero_of_isActiveAt odd_seed
    orbitGoodSample_dyadicZero_active

/-- The nonzero active witness and both sides of the raw/normalized identity
are simultaneously available on the same actual model and band. -/
theorem orbitGoodSample_compatible_nonzero_client :
    Nonempty OddFaceIndex ∧
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0).IsActiveAt
        ⟨FiniteOrbitExample.seed, odd_seed⟩ FiniteOrbitExample.seed
          (sampleEnv goodOrbitSample) ∧
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0).value
          FiniteOrbitExample.seed (sampleEnv goodOrbitSample) =
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0)
          FiniteOrbitExample.seed (sampleEnv goodOrbitSample) ∧
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0).value
          FiniteOrbitExample.seed (sampleEnv goodOrbitSample) ≠ 0 := by
  exact ⟨(show Nonempty OddFaceIndex from
      ⟨⟨FiniteOrbitExample.seed, odd_seed⟩⟩),
    orbitGoodSample_dyadicZero_active,
    orbit_dyadicZero_raw_eq_normalized goodOrbitSample FiniteOrbitExample.seed,
    orbitGoodSample_raw_dyadicZero_ne_zero⟩

/-- The physical signed summand at the marked face of the explicit defect
sample is nonzero; multiplicity normalization does not make it vanish. -/
theorem defectSample_saturatedSummand_ne_zero :
    AEActualBandData.saturatedSummand ⟨FiniteOrbitExample.seed, odd_seed⟩
      FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) ≠ 0 := by
  let hC := finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder
  have hp : componentPotential (normalizedHeight (sampleEnv (0 : Vertex 4)))
      FiniteOrbitExample.seed hC FiniteOrbitExample.seed ≠ 0 := by
    have ho := odd_componentPotential_of_mem
      (normalizedHeight (sampleEnv (0 : Vertex 4))) odd_seed hC
      (seed_mem_complementComponent _ _)
    intro hz
    rw [hz] at ho
    norm_num at ho
  unfold AEActualBandData.saturatedSummand
  rw [FiniteOrbitExample.oddSpin_eq_neg_one_of_mem_defectCylinder
    sampleEnv_zero_mem_defectCylinder (seed_mem_complementComponent _ _),
    componentPotentialOrZero_of_finite hC]
  have hpR : ((componentPotential (normalizedHeight (sampleEnv (0 : Vertex 4)))
      FiniteOrbitExample.seed hC FiniteOrbitExample.seed : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast hp
  simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_ne_zero] using hpR

/-- One-copy normalization evaluates the nonzero defect summand with exact
factor `1/4`. -/
theorem defectSample_normalizedSummand_eq_quarter_saturatedSummand :
    normalizedSummand ⟨FiniteOrbitExample.seed, odd_seed⟩
        FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) =
      (1 / 4 : ℝ) * AEActualBandData.saturatedSummand
        ⟨FiniteOrbitExample.seed, odd_seed⟩ FiniteOrbitExample.seed
          (sampleEnv (0 : Vertex 4)) := by
  unfold normalizedSummand
  rw [defect_sample_componentMultiplicity_eq_four]
  norm_num

/-- Raw and normalized summands cannot be identified on the actual
four-mark sample. -/
theorem defectSample_normalizedSummand_ne_saturatedSummand :
    normalizedSummand ⟨FiniteOrbitExample.seed, odd_seed⟩
        FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) ≠
      AEActualBandData.saturatedSummand ⟨FiniteOrbitExample.seed, odd_seed⟩
        FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) := by
  rw [defectSample_normalizedSummand_eq_quarter_saturatedSummand]
  intro h
  apply defectSample_saturatedSummand_ne_zero
  linarith

/-- The complete defect component has exactly four odd marks. -/
theorem defectSample_componentSeeds_card :
    (SaturatedActualPhase.componentSeeds odd_seed
      (finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder)).card = 4 := by
  let hC := finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder
  change (SaturatedActualPhase.componentSeeds odd_seed hC).card = 4
  calc
    _ = componentMultiplicity (normalizedHeight (sampleEnv (0 : Vertex 4)))
        FiniteOrbitExample.seed := componentSeeds_card_eq_componentMultiplicity odd_seed hC
    _ = 4 := defect_sample_componentMultiplicity_eq_four

/-- At the level of the literal complete physical component, normalization is
division by four, not a change of names. -/
theorem defectSample_normalizedComplete_eq_quarter_rawComplete :
    normalizedCompleteCylinder
        (SaturatedActualPhase.componentSeeds odd_seed
          (finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder))
        FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) =
      (1 / 4 : ℝ) * AEActualBandData.completeCylinder
        (SaturatedActualPhase.componentSeeds odd_seed
          (finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder))
        FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) := by
  let hC := finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder
  change normalizedCompleteCylinder (SaturatedActualPhase.componentSeeds odd_seed hC)
      FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) =
    (1 / 4 : ℝ) * AEActualBandData.completeCylinder
      (SaturatedActualPhase.componentSeeds odd_seed hC)
      FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4))
  have hn := normalizedCompleteCylinder_componentSeeds
    (ω := sampleEnv (0 : Vertex 4)) odd_seed hC FiniteOrbitExample.seed
  have hr := SaturatedActualPhase.completeCylinder_componentSeeds
    (ω := sampleEnv (0 : Vertex 4)) odd_seed hC FiniteOrbitExample.seed
  have hc : (SaturatedActualPhase.componentSeeds odd_seed hC).card = 4 := by
    exact defectSample_componentSeeds_card
  rw [hn, hr, hc]
  push_cast
  ring

/-- In particular, the complete raw and normalized components are unequal.
This theorem makes no assertion about a chosen dyadic radius shell. -/
theorem defectSample_rawComplete_ne_normalizedComplete :
    AEActualBandData.completeCylinder
        (SaturatedActualPhase.componentSeeds odd_seed
          (finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder))
        FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) ≠
      normalizedCompleteCylinder
        (SaturatedActualPhase.componentSeeds odd_seed
          (finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder))
        FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) := by
  rw [defectSample_normalizedComplete_eq_quarter_rawComplete]
  intro h
  have hone : AEActualBandData.completeCylinder
      (SaturatedActualPhase.componentSeeds odd_seed
        (finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder))
      FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) = 0 := by linarith
  let hC := finiteComponent_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder
  change AEActualBandData.completeCylinder (SaturatedActualPhase.componentSeeds odd_seed hC)
      FiniteOrbitExample.seed (sampleEnv (0 : Vertex 4)) = 0 at hone
  have hr := SaturatedActualPhase.completeCylinder_componentSeeds
    (ω := sampleEnv (0 : Vertex 4)) odd_seed hC FiniteOrbitExample.seed
  have hc : (SaturatedActualPhase.componentSeeds odd_seed hC).card = 4 := by
    exact defectSample_componentSeeds_card
  rw [hr, hc] at hone
  apply defectSample_saturatedSummand_ne_zero
  norm_num at hone ⊢
  exact hone

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseJointFidelity.Client
