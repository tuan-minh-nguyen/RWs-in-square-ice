import SquareIce.TorusLimit.VerticalPathListProbabilityObstruction

set_option warningAsError true

/-!
# Concrete client for the path-list probability obstruction

Two displayed lists are enough to see the syndrome: they are distinct actual
positive crossings on the normalized state, satisfy the vertical-maximality
specification, and have exactly the same footprint.  Iterating the same
construction gives the infinite family used by the obstruction theorem.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.PathListProbability.Client

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Client
open SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.PathListProbability

/-- The zero-th and first iterates are different actual histories with the
same selected geometric footprint on the normalized square-ice client. -/
theorem client_distinct_zero_one_same_normalized_footprint :
    clientHighLoopFamily 0 ≠ clientHighLoopFamily 1 ∧
      PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative
        (clientHighLoopFamily 0) ∧
      PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative
        (clientHighLoopFamily 1) ∧
      pathFootprint (clientHighLoopFamily 0) = pathFootprint (clientHighLoopFamily 1) := by
  refine ⟨?_, clientHighLoopFamily_positiveCrossingBelow 0,
    clientHighLoopFamily_positiveCrossingBelow 1, ?_⟩
  · intro h
    have hn := clientHighLoopFamily_injective h
    omega
  · rw [pathFootprint_clientHighLoopFamily, pathFootprint_clientHighLoopFamily]

/-- They also both satisfy the actual selector's maximality specification. -/
theorem client_zero_one_verticalMaximal {δ : List Lattice}
    (hδ : PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative δ)
    (hzero : VerticalDominated (clientHighLoopFamily 0) δ)
    (hone : VerticalDominated (clientHighLoopFamily 1) δ) :
    VerticalDominated δ (clientHighLoopFamily 0) ∧
      VerticalDominated δ (clientHighLoopFamily 1) :=
  ⟨clientHighLoopFamily_verticalMaximal 0 hδ hzero,
    clientHighLoopFamily_verticalMaximal 1 hδ hone⟩

/-- The probability obstruction discharges the proposed common-mass law for
an arbitrary PMF and arbitrary common atomic mass, including zero. -/
theorem client_no_constant_atomic_masses (p : PMF HighFootprintRepresentative)
    (c : ENNReal) (hc : ∀ γ, p γ = c) : False :=
  unweightedPathHistoryRecursion_false ⟨p, c, hc⟩

/-- Lengths expose the successive overcount explicitly: every appended round
trip adds two entries without adding a footprint vertex. -/
theorem client_length_two_round_trips :
    (clientHighLoopFamily 2).length = clientHigh.length + 4 ∧
      pathFootprint (clientHighLoopFamily 2) = pathFootprint clientHigh := by
  refine ⟨?_, pathFootprint_clientHighLoopFamily 2⟩
  rw [clientHighLoopFamily_length]

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.PathListProbability.Client
