import SquareIce.Probability.RaySpinkaTailTriviality

set_option warningAsError true
set_option autoImplicit false

/-! # Client checks for locally mixing tail triviality -/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace SquareIce.RaySpinka.TailTriviality.Client

open SquareIce SquareIce.InfiniteVolume
open SquareIce.RaySpinka
open SquareIce.RaySpinka.M7
open SquareIce.RaySpinka.VisibleRestriction
open SquareIce.RaySpinka.TailTriviality
open SquareIce.RaySpinka.ProtectedHistoryTranslation

/-- Source-fidelity check: the event is quantified after the actual raw
large-diamond limit and must be measurable outside every finite vertex box.
This is a client theorem only, not a second mathematical result. -/
theorem largeDiamond_tail_zero_one_client {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π))
    {T : Set (Lattice → ZMod 3)}
    (hT : TailAcross (vertexBox 0) T) :
    (π : Measure (Lattice → ZMod 3)).real T = 0 ∨
      (π : Measure (Lattice → ZMod 3)).real T = 1 :=
  largeDiamond_measureReal_eq_zero_or_one_tail S a₀ hπ hT

end SquareIce.RaySpinka.TailTriviality.Client
