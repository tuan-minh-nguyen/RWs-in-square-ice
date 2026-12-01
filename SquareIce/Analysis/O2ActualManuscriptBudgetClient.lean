import SquareIce.Analysis.O2ActualManuscriptBudget

/-! Literal clients of the finite budget and manuscript-log occupation bridge. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualManuscriptBudgetClient

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.Analysis.O2ActualPhaseCurrent
open SquareIce.Analysis.O2ActualScalarOccupation
open SquareIce.Analysis.O2ActualJointOccupation
open SquareIce.Analysis.O2ActualManuscriptBudget
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2QLowEight
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

#check @norm_toLp_pow_eight
#check @integral_phaseScalarRep_pow_eight_le
#check @integral_phaseCurrentBudget_pow_eight_le
#check @exists_actual_summed_lowFrequency_manuscript_joint_occupation_bounds

example (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (∫ x, phaseScalarRep D w x ^ 8 ∂law D) ≤ ‖w‖ ^ 8 :=
  integral_phaseScalarRep_pow_eight_le D w

example (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) ≤
      (2 * (4 : ℝ) ^ 7) * ∑ i : Axis,
        ‖translateLp D 8 (step i) w - w‖ ^ 8 :=
  integral_phaseCurrentBudget_pow_eight_le D w

example
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) :
    ∃ N₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ N₀, ∀ i : Fin 2,
      ∀ T : ℝ, 1 ≤ T →
      (((a + 3 : ℕ) / Real.log 2 + 2 : ℝ) ^ a ≤ (1 + Real.log T)^2) →
      ∀ start : Lattice,
      let f := fun k : ℕ => nativeForcing D i
        (regularizedNativeBandLp D hfinite a (N+k) 8)
      let v := ∑' k, f k
      let w := (2 : ℂ) • walkResolvent D 8 (2 / T) v
      Summable f ∧
        ((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D 8 w = v ∧
        ‖w‖ ≤ K * Real.sqrt T * manuscriptEll N T ∧
        (∀ k : Fin 2, ‖translateLp D 8 (step k) w-w‖ ≤ K * manuscriptEll N T) ∧
        (fun x => (v x).re) =ᵐ[law D] massiveDirichletPhaseRep D w T ∧
        (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
          ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
            (qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
              q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
        ENNReal.ofReal (C * (T ^ 4 * manuscriptEll N T ^ 8)) :=
  exists_actual_summed_lowFrequency_manuscript_joint_occupation_bounds
    D hrev S E hcross hfinite a

end

end SquareIce.Analysis.O2ActualManuscriptBudgetClient
