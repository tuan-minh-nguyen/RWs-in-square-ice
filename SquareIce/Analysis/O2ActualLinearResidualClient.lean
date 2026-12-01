/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ActualLinearResidual

/-!
# Literal client of the actual residual-current second-moment estimate

This module checks the estimate against the unchanged tiled quenched current.
No bounded-current surrogate, changed clock, changed choice path, divergence
`qlow8` budget, or full `qcur` conclusion is introduced.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualLinearResidualClient

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.Analysis.O2ActualLinearResidual

noncomputable section

#check @exists_divergence_occupation_second_moment_le_eighth_budget
#check @exists_tiledDivergenceCurrent_second_moment_le_eighth_budget

/-- Standalone literal application to the actual tiled quenched divergence
current. -/
theorem tiledDivergenceCurrent_second_moment_client
    (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (G : FiniteRangeFaceField) (ν : ℝ) (hν : 0 < ν)
      (P : Datum2) (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
          ((tiledQuenchedDivergenceCurrentIntegral G U ν hν P
            q.1 start t.val q.2) ^ 2) ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (C ^ (1 / 4 : ℝ) * T *
        (∫ a, currentBudget (tiledArrowWeightedOriginCurrent G U ν hν P) a ^ 8
          ∂jointLaw D U) ^ (1 / 4 : ℝ)) :=
  exists_tiledDivergenceCurrent_second_moment_le_eighth_budget D U hrev

end

end SquareIce.Analysis.O2ActualLinearResidualClient
