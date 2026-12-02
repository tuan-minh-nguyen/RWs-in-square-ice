import SquareIce.Analysis.O2MassZeroFaceEqMul3Lp
import SquareIce.Analysis.StreamGradientEqMul3FinitePClient

set_option warningAsError true

/-!
# Nonconstant native client of mass-zero `eq:mul3`

The lifted period-two stationary law and its fair checkerboard sign give a
nonzero, unit-`L²` source also belonging to `L⁴`.  The client exercises both
the strong full-face convergence and the finite-exponent physical estimate.
It is not a claim about cell statistics, QIP, `MainMomentStatement` or
`thm:main`.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2PhysicalFaceLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3.Client
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit
open SquareIce.MassiveHeat

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

local notation "D₂" => finiteVolumeStationaryModel 2
local instance fact_one_le_coe_four_client : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- The standard positive mass sequence used in the concrete approximation. -/
def clientMass (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma clientMass_pos (n : ℕ) : 0 < clientMass n := by
  unfold clientMass
  positivity

lemma tendsto_clientMass : Tendsto clientMass atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The client's source is genuinely nonzero and has unit physical `L²` norm. -/
theorem twoTorus_client_source_nonzero :
    phaseObservable D₂ ≠ 0 ∧ ‖phaseObservable D₂‖ = 1 := by
  exact ⟨phaseObservable_ne_zero D₂, norm_phaseObservable D₂⟩

/-- Strong full-face convergence at the actual nonconstant two-torus source. -/
theorem twoTorus_strong_massZeroFaceOne :
    Tendsto (fun n => phaseFaceMap D₂
      (streamCorrectorOne D₂ 2 (clientMass n) (phaseObservable D₂))) atTop
      (𝓝 (massZeroFaceOne D₂ (phaseObservable D₂))) := by
  exact tendsto_massZeroFaceOne D₂ clientMass clientMass_pos tendsto_clientMass
    (phaseObservable D₂)

/-- Literal finite-`p` mass-zero `eq:mul3` at `p = 4`, evaluated on the
nonconstant checkerboard source on the lifted two-torus law. -/
theorem twoTorus_massZeroFaceEqMul3One_L4 :
    (∑ a ∈ cardinalDirectionFinset, (eLpNorm (faceLength D₂ 2
      (phaseFaceDifferenceLp D₂ 2 (directionVector a)
        (massZeroFaceOne D₂ ((memLp_phaseSign D₂).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign)))) 4 (law D₂)).toReal) ≤
      (4 * streamGradientMassUniformConstant 4) *
        (∑ a ∈ cardinalDirectionFinset,
          (eLpNorm (fun x => SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (augTranslate (directionVector a) x) - SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign x)
            4 (law D₂)).toReal) := by
  exact massZeroFaceEqMul3One_onL2 D₂ 4 (by norm_num)
    clientMass clientMass_pos tendsto_clientMass SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign
    (memLp_phaseSign D₂) (memLp_phaseSign_four D₂)

/-- The second source also accepts the same nonconstant native observable. -/
theorem twoTorus_massZeroFaceEqMul3Two_L4 :
    (∑ a ∈ cardinalDirectionFinset, (eLpNorm (faceLength D₂ 2
      (phaseFaceDifferenceLp D₂ 2 (directionVector a)
        (massZeroFaceTwo D₂ ((memLp_phaseSign D₂).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign)))) 4 (law D₂)).toReal) ≤
      (4 * streamGradientMassUniformConstant 4) *
        (∑ a ∈ cardinalDirectionFinset,
          (eLpNorm (fun x => SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (augTranslate (directionVector a) x) - SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign x)
            4 (law D₂)).toReal) := by
  exact massZeroFaceEqMul3Two_onL2 D₂ 4 (by norm_num)
    clientMass clientMass_pos tendsto_clientMass SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign
    (memLp_phaseSign D₂) (memLp_phaseSign_four D₂)

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceClient
