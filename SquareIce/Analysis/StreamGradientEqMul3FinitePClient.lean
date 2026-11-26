import SquareIce.Analysis.StreamGradientEqMul3FiniteP
import SquareIce.Analysis.AugmentedCutoffSpectralClient

/-!
# A nonconstant `L⁴` client of finite-`p` `eq:mul3`

The fair checkerboard sign is a unit, nonzero observable in `L⁴` for every
actual stationary model.  We specialize the new first-corrector estimate to
that observable on the lifted two-torus law at exponent four and unit mass.
This checks that the theorem accepts a genuine nonconstant augmented-phase
object; it is not a claim of a square-ice cell statistic.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.MassiveHeat
open SquareIce.TorusLimit
open SquareIce.Analysis.AugmentedCutoffSpectral

noncomputable section

local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_coe_four : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 800000

/-- The bounded fair checkerboard sign belongs to `L⁴` of the actual law. -/
lemma memLp_phaseSign_four (D : StationaryModel) :
    MemLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 4
      (PhaseAugmented.law D) := by
  apply MemLp.of_bound
    SquareIce.Analysis.AugmentedCutoffSpectral.measurable_phaseSign.aestronglyMeasurable 1
  exact ae_of_all _ fun a => by
    rw [SquareIce.Analysis.AugmentedCutoffSpectral.norm_phaseSign]

/-- The nonconstant fair checkerboard observable as an actual `L⁴` vector. -/
noncomputable def phaseObservableFour (D : StationaryModel) :
    Lp ℂ 4 (PhaseAugmented.law D) :=
  (memLp_phaseSign_four D).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign

lemma coeFn_phaseObservableFour (D : StationaryModel) :
    phaseObservableFour D =ᵐ[PhaseAugmented.law D]
      SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign := by
  exact MemLp.coeFn_toLp _

/-- The `L⁴` normalization of the checkerboard client is exactly one. -/
@[simp] lemma norm_phaseObservableFour (D : StationaryModel) :
    ‖phaseObservableFour D‖ = 1 := by
  unfold phaseObservableFour
  rw [Lp.norm_toLp]
  have he : eLpNorm SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 4
      (PhaseAugmented.law D) = 1 := by
    calc
      eLpNorm SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 4
          (PhaseAugmented.law D) =
          eLpNorm (fun _ : PhaseAugmented.Ω => (1 : ℂ)) 4
            (PhaseAugmented.law D) := by
        apply eLpNorm_congr_norm_ae
        exact ae_of_all _ fun a => by
          simp [SquareIce.Analysis.AugmentedCutoffSpectral.norm_phaseSign]
      _ = 1 := by
        rw [eLpNorm_const (1 : ℂ) (by norm_num : (4 : ℝ≥0∞) ≠ 0)
          (NeZero.ne (PhaseAugmented.law D))]
        simp [measure_univ]
  rw [he]
  exact ENNReal.toReal_one

/-- Non-vacuity: the `L⁴` client is a nonzero vector. -/
theorem phaseObservableFour_ne_zero (D : StationaryModel) :
    phaseObservableFour D ≠ 0 := by
  intro h
  have hn := norm_phaseObservableFour D
  rw [h] at hn
  simp at hn

/-- A genuine finite-`p` `eq:mul3` client: the lifted two-torus stationary
law, the nonconstant checkerboard `L⁴` observable, and unit mass. -/
theorem twoTorus_phaseObservableFour_eqMul3One :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp (finiteVolumeStationaryModel 2) 4
        (directionVector a)
        (phaseFaceMapLp (finiteVolumeStationaryModel 2) 4
          (streamCorrectorOne (finiteVolumeStationaryModel 2) 4 1
            (phaseObservableFour (finiteVolumeStationaryModel 2))))‖) ≤
      streamGradientMassUniformConstant 4 *
        nearestNeighbourInputSeminorm (finiteVolumeStationaryModel 2) 4
          (phaseObservableFour (finiteVolumeStationaryModel 2)) := by
  exact streamGradientEqMul3OneFiniteP (finiteVolumeStationaryModel 2) 4
    (by norm_num) (by norm_num) (phaseObservableFour (finiteVolumeStationaryModel 2))

/-- The zero-input specialization also normalizes both the input seminorm and
the mass-independent right-hand side to zero. -/
theorem twoTorus_eqMul3_zero_input :
    nearestNeighbourInputSeminorm (finiteVolumeStationaryModel 2) 4
        (0 : Lp ℂ 4 (law (finiteVolumeStationaryModel 2))) = 0 ∧
      streamGradientMassUniformConstant 4 * 0 = 0 := by
  exact ⟨nearestNeighbourInputSeminorm_zero _ _, mul_zero _⟩

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3.Client
