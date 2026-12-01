import SquareIce.Analysis.O2ActualScalarOccupation

/-! Literal client of the actual phase-corrector scalar statement. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualScalarOccupationClient

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.Analysis.O2ActualScalarOccupation

noncomputable section

#check @lintegral_qfbCurrentOccupation_ofReal_annealed
#check @lintegral_iSup_qfbCurrentOccupation_pow_eight_le
#check @lintegral_iSup_qfbCurrentOccupation_pow_eight_le_of_integrable
#check @phaseScalarRep
#check @massivePhaseScalar
#check @massivePhaseScalar_occupation_eighth_moment_le
#check @exists_phaseScalar_occupation_eighth_moment_le

example (D : StationaryModel) (w : Lp ℂ 8 (law D)) (start : Lattice)
    {T : ℝ} (hT : 0 < T) :
    (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation phaseRect (massivePhaseScalar D w T)
          q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (∫ x, phaseScalarRep D w x ^ 8 ∂law D) :=
  massivePhaseScalar_occupation_eighth_moment_le D w start hT

example (D : StationaryModel) (U : Rect) (Φ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (hΦ0 : ∀ a, 0 ≤ Φ a)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ENNReal.ofReal (qfbCurrentOccupation U Φ q.1 start T q.2)
      ∂tiledAugmentedQuenchedLaw D U start) =
      ENNReal.ofReal T * ∫⁻ a, ENNReal.ofReal (Φ a) ∂jointLaw D U :=
  lintegral_qfbCurrentOccupation_ofReal_annealed D U Φ hΦ hΦ0 start hT

end

end SquareIce.Analysis.O2ActualScalarOccupationClient
