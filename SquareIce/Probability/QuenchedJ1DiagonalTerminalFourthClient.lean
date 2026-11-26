import SquareIce.Probability.QuenchedJ1DiagonalTerminalFourth

/-! Independent client: one diagonal trace budget gives terminal-product UI. -/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge

noncomputable section

/-- The trace fourth-moment budget is also sufficient for the `L¹` uniform
integrability of every actual terminal-product entry.  Finite fourth moments
at each fixed time are supplied separately by the existing theory; the trace
budget is precisely the additional uniform hypothesis. -/
theorem uniformIntegrable_annealedTerminalCross_of_diagonal_trace
    (D : StationaryModel) (sbar : ℝ → ℝ) (U : ℝ≥0) (i j : Axis) {S : ℝ}
    (htrace : ∀ T : ℝ≥0,
      (∫ z, ‖annealedTerminalCross sbar U T 0 0 z‖ ^ 2
        ∂independentAnnealedLaw D 0) +
      (∫ z, ‖annealedTerminalCross sbar U T 1 1 z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤ S) :
    UniformIntegrable (fun T z => annealedTerminalCross sbar U T i j z) 1
      (independentAnnealedLaw D 0) := by
  have hnonneg (k : Axis) (T : ℝ≥0) :
      0 ≤ ∫ z, ‖annealedTerminalCross sbar U T k k z‖ ^ 2
        ∂independentAnnealedLaw D 0 :=
    integral_nonneg (fun z => sq_nonneg _)
  have hS : 0 ≤ S :=
    (add_nonneg (hnonneg 0 0) (hnonneg 1 0)).trans (htrace 0)
  exact uniformIntegrable_annealedTerminalCross_of_integral_norm_sq_le
    D sbar U i j hS
    (fun T => integrable_annealedTerminalCross_norm_sq D sbar U T i j)
    (terminal_product_sq_bounds_of_diagonal_trace D sbar U htrace i j)

end
end SquareIce.FullPlaneWalk.QuenchedJ1
