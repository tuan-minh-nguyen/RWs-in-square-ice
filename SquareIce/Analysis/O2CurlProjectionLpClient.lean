import SquareIce.Analysis.O2CurlProjectionLp
import SquareIce.Analysis.StreamGradientEqMul3FinitePClient
import SquareIce.TorusLimit.BalancedPlaneE1

set_option warningAsError true

/-!
# Balanced-plane clients of the backward-curl projection bounds

The source is the nonconstant checkerboard sign on an arbitrary balanced
full-plane limit.  Both clients use the literal native curl matrix and the
original checkerboard-augmented action at exponent four.  No new model or
mass-zero convolution kernel is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2CellProjectionLp
open InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3.Client
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit

noncomputable section

local instance fact_one_le_coe_four_curlClient : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- The standard positive mass sequence used by both clients. -/
def curlClientMass (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma curlClientMass_pos (n : ℕ) : 0 < curlClientMass n := by
  unfold curlClientMass
  positivity

lemma tendsto_curlClientMass : Tendsto curlClientMass atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The positive-mass backward-curl matrix itself, evaluated on the genuine
nonconstant balanced-plane source at `μ = 1/8`. -/
theorem balancedPlane_curlApproximant_L4
    (E : TorusLimit.E1.BalancedPlaneLimit) (k : Fin 2) :
    eLpNorm (curlGradient E.model (walkResolvent E.model 2 (1 / 8 : ℝ)
      ((curlGradient E.model).adjoint
        (streamCurrent E.model ((memLp_phaseSign E.model).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign) 1 1))) k)
      4 (law E.model) ≤ ENNReal.ofReal (curlRowBudget E.model 4 SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 1 1) := by
  exact eLpNorm_curlApproximant_onL2 E.model 4 (by norm_num) (by norm_num)
    SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (memLp_phaseSign E.model) (memLp_phaseSign_four E.model) 1 1 k

/-- The actual backward-curl orthogonal projection on the same balanced-plane
source: finite `L⁴` membership, its explicit two-row bound, and a nonzero
input. -/
theorem balancedPlane_curlProjection_L4
    (E : TorusLimit.E1.BalancedPlaneLimit) :
    let Q := (curlGradient E.model).range.topologicalClosure.starProjection
      (streamCurrent E.model ((memLp_phaseSign E.model).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign) 1 1)
    MemLp (forwardField E.model Q) 4 (law E.model) ∧
      eLpNorm (forwardField E.model Q) 4 (law E.model) ≤
        2 * ENNReal.ofReal (curlRowBudget E.model 4 SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign 1 1) ∧
      phaseObservable E.model ≠ 0 := by
  dsimp only
  obtain ⟨hmem, hbound⟩ := memLp_curlProjectionStream E.model 4 (by norm_num)
    curlClientMass curlClientMass_pos tendsto_curlClientMass
    SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (memLp_phaseSign E.model)
    (memLp_phaseSign_four E.model) 1 1
  exact ⟨hmem, hbound, phaseObservable_ne_zero E.model⟩

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp.Client
