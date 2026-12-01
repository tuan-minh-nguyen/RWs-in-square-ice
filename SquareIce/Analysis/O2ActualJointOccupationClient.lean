import SquareIce.Analysis.O2ActualJointOccupation

/-! Literal clients of the common-representative joint occupation bridge. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualJointOccupationClient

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
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2QLowEight
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

#check @O2ActualPhaseCurrent.potentialRep
#check @O2ActualPhaseCurrent.phaseDirichletRep
#check @O2ActualPhaseCurrent.phaseCurrentBudget
#check @massiveDirichletPhaseRep
#check @massiveDirichletPhaseObservable
#check @ae_massiveDirichletPhaseRep_eq_real
#check @exists_massiveDirichletPhase_occupation_eighth_moment_le
#check @exists_actual_summed_lowFrequency_joint_occupation_bounds

example (D : StationaryModel) (w : Lp ℂ 8 (law D)) (T : ℝ)
    (a : Environment × GridOffset phaseRect) :
    massiveDirichletPhaseObservable D w T a =
      massivePhaseScalar D w T a +
        (1 / 2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a) := rfl

example (D : StationaryModel) (v w : Lp ℂ 8 (law D)) (T : ℝ)
    (hv : ((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D 8 w = v) :
    (fun x => (v x).re) =ᵐ[law D] massiveDirichletPhaseRep D w T :=
  ae_massiveDirichletPhaseRep_eq_real D v w T hv

example (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Lp ℂ 8 (law D))
      (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
          (qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (C * (T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) +
        ∫ x, phaseScalarRep D w x ^ 8 ∂law D)) :=
  exists_massiveDirichletPhase_occupation_eighth_moment_le D hrev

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
        ENNReal.ofReal (C * (T ^ 4 * (∫ x, phaseCurrentBudget D w x ^ 8 ∂law D) +
          ∫ x, phaseScalarRep D w x ^ 8 ∂law D)) :=
  exists_actual_summed_lowFrequency_joint_occupation_bounds D hrev S E hcross hfinite a

end

end SquareIce.Analysis.O2ActualJointOccupationClient
