import SquareIce
import SquareIce.Probability.WhittCompactBracketWindow

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory Interval

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

open InfiniteVolume SquareIce.FullPlaneWalk
open RealizedTrajectory RealizedTrajectory.Canonical

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.tendstoInMeasure_of_tendstoInDistribution_const_real
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.tendstoInMeasure_of_tendstoInDistribution_const_real

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.exists_nat_grid_neighbours
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.exists_nat_grid_neighbours

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.dist_le_grid_errors_of_monotone
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.dist_le_grid_errors_of_monotone

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.tendsto_measureReal_window_error_of_monotone
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.tendsto_measureReal_window_error_of_monotone

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.correctedDiagonalBracketConvergence_window_of_monotone
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.correctedDiagonalBracketConvergence_window_of_monotone

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.realPathWindowError
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.realPathWindowError

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.correctedDiagonalBracketConvergence_sup_of_monotone
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.correctedDiagonalBracketConvergence_sup_of_monotone

/-- The identity predictable covariance satisfies the complete compact-window
conclusion for every axis, positive horizon and threshold. This is only a
nonvacuity client: it proves no physical square-ice statistical statement. -/
example
    (P : Measure (RateTwoClockSpace × (ℕ → Choice))) [IsProbabilityMeasure P] :
    ∀ (i : InfiniteVolume.Axis) (T : ℝ≥0), 0 < T → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun _n : ℕ => P.real {_z |
        ε < realPathWindowError (fun t =>
          (if i = i then (t : ℝ) else 0)) T}) atTop (𝓝 0) := by
  apply correctedDiagonalBracketConvergence_sup_of_monotone
    (fun _n i j t _z => if i = j then (t : ℝ) else 0) P
  · intro n i z
    simp
  · intro n i z s t hst
    simp only [ite_true]
    exact_mod_cast hst
  · intro i j t ht
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      refine ⟨fun _ => by fun_prop, by fun_prop, ?_⟩
      simp only [Measure.map_const, measure_univ, one_smul]
      exact tendsto_const_nhds
    · simp only [if_neg hij]
      refine ⟨fun _ => by fun_prop, by fun_prop, ?_⟩
      simp only [Measure.map_const, measure_univ, one_smul]
      exact tendsto_const_nhds

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
