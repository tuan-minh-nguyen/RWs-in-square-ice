/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeBoundedCumulativeCutoffBridge
import SquareIce.Probability.BoundedCovariantFiniteRangeBridgeClient
import SquareIce.Analysis.CumulativeNormalizedQhtailClient
import SquareIce.Analysis.CumulativeNonperiodicSpectralClient
import SquareIce.Components.NativeNormalizedOmittedL2TailClient

/-!
# Native clients of the bounded cumulative-cutoff interfaces

The east-arrow perturbation, which has no finite-range whole-function
representative, is evaluated through the new bounded cutoff stream at its
literal vertical fold.  Separately, the actual one-copy normalized band on the
sixteen-environment square-ice orbit distinguishes its checkerboard-phased
endpoint increment from its unphased native path sum.  This is a concrete
obstruction to silently substituting one for the other; it is not a claim that
no bounded covariant representative exists.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.FiniteOrbitExample
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.Analysis.CumulativeNormalizedQhtailClient
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- The new cutoff stream accepts the actual bounded east-arrow field that is
known not to have a finite-range representative. -/
noncomputable def eastArrowBoundedCutoffFace : StreamBoundedFace model :=
  boundedCutoffFace eastArrowStreamPerturbation

/-- Its value on the folded native square-ice environment is the same `-1` as
the physical field; the construction is not vacuous. -/
theorem eastArrowBoundedCutoffFace_verticalFold :
    eastArrowBoundedCutoffFace.toFun verticalFoldEnvironment = -1 := by
  exact eastArrowStreamPerturbation_verticalFold_zero

/-- Translation of an environment sample by its own marked phase anchor lands
on the exceptional `(1,1)` sample. -/
theorem translate_phaseAnchor_goodOrbitSample :
    translate phaseOneAnchor (sampleEnv goodOrbitSample) = sampleEnv (1, 1) := by
  have hpoint (z : Vertex 4) (w : Lattice) :
      translate w (sampleEnv z) = sampleEnv (vertexMod 4 w + z) := by
    simpa only [sampleEnv, add_vadd] using
      (periodicLift_translate 4
        (z +ᵥ torusHeightIceEnvironment 4 defectHeight) w).symm
  rw [hpoint]
  congr 1

/-- At the marked odd face, phase-one evaluation of the native one-copy band
vanishes on the charged sample because it probes the shifted exceptional
sample, not the original unphased value. -/
theorem actualBand_phaseValue_seed_goodOrbitSample :
    normalizedPhaseValueAny actualBand 1 seed (sampleEnv goodOrbitSample) = 0 := by
  unfold normalizedPhaseValueAny
  rw [phaseAnchor_one]
  have hsub : seed - phaseOneAnchor = (0 : Lattice) := by
    rfl
  rw [hsub, translate_phaseAnchor_goodOrbitSample]
  exact NativeOmittedL2.Client.normalizedValue_sample_zero_of_nonSingleton
    (by decide +kernel) 0

/-- The phase-zero origin value vanishes on the same charged sample. -/
theorem actualBand_phaseValue_origin_goodOrbitSample :
    normalizedPhaseValueAny actualBand 0 0 (sampleEnv goodOrbitSample) = 0 := by
  simp only [normalizedPhaseValueAny, phaseAnchor_zero, sub_zero, translate_zero]
  exact ProtectiveTailClient.normalizedValue_sample_origin
    goodOrbitSample_not_nonSingleton

/-- The literal phased endpoint increment at the marked odd face is zero. -/
theorem actualBand_phasedEndpointIncrement_goodOrbitSample :
    normalizedPhaseValueAny actualBand (phaseIncrement seed) seed
        (sampleEnv goodOrbitSample) -
      normalizedPhaseValueAny actualBand 0 0 (sampleEnv goodOrbitSample) = 0 := by
  rw [phaseIncrement_eq_one_of_odd odd_seed,
    actualBand_phaseValue_seed_goodOrbitSample,
    actualBand_phaseValue_origin_goodOrbitSample]
  norm_num

/-- The corresponding unphased native path sum is nonzero.  Hence the phased
field cannot be identified with the unphased path dictionary by a trivial
rewrite; the odd translation genuinely changes the sampled component. -/
theorem actualBand_phasedEndpointIncrement_ne_unphasedPath :
    normalizedPhaseValueAny actualBand (phaseIncrement seed) seed
        (sampleEnv goodOrbitSample) -
      normalizedPhaseValueAny actualBand 0 0 (sampleEnv goodOrbitSample) ≠
        normalizedBandPathSum actualBand (sampleEnv goodOrbitSample) originSeedPath := by
  rw [actualBand_phasedEndpointIncrement_goodOrbitSample]
  exact Ne.symm normalizedBandPathSum_originSeed_sample_ne_zero

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
