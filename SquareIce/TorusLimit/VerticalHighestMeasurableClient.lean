import SquareIce.TorusLimit.VerticalHighestMeasurable
import SquareIce.TorusLimit.VerticalHighestBelowClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Actual-model client of canonical vertical footprint measurability

The candidate class is nonempty in the existing normalized-height model, and
its greatest witness genuinely backtracks.  The canonical selector therefore
returns the footprint of an actual vertical-maximal crossing.  Its selected
region has the original arbitrary-backtracking lower-envelope representation
and is nested below the supplied negative crossing.
-/

open SquareIce Environment.Torus MeasureTheory Set Topology

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.MeasurableClient

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Client
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope

noncomputable section

/-- The canonical footprint is nonempty and realized by an original crossing
vertically equivalent to the explicit arbitrary-backtracking greatest path. -/
theorem clientCanonicalFootprint_genuine_and_vertical_eq_high :
    ∃ s, canonicalVerticalHighestFootprint (normalizedHeight clientState) 0 2
        clientNegative = some s ∧
      ∃ γ, PositiveCrossingBelow (normalizedHeight clientState) 0 2
        clientNegative γ ∧ pathFootprint γ = s ∧
        VerticalDominated clientHigh γ ∧ VerticalDominated γ clientHigh := by
  obtain ⟨s, hs, γ, hγ, hγs, hmax⟩ :=
    canonicalVerticalHighestFootprint_spec clientHigh_positiveCrossingBelow_normalized
  refine ⟨s, hs, γ, hγ, hγs, ?_, ?_⟩
  · apply hmax clientHigh clientHigh_positiveCrossingBelow_normalized
    have hγ' : PositiveCrossingBelow clientHeight 0 2 clientNegative γ := by
      rw [← normalizedHeight_clientState]
      exact hγ
    exact verticalDominated_clientHigh hγ'
  · have hγ' : PositiveCrossingBelow clientHeight 0 2 clientNegative γ := by
      rw [← normalizedHeight_clientState]
      exact hγ
    exact verticalDominated_clientHigh hγ'

/-- Actual-model realization and nesting of the measurable selected region. -/
theorem clientCanonicalRegion_genuine_and_nested :
    ∃ γ, PositiveCrossingBelow (normalizedHeight clientState) 0 2
        clientNegative γ ∧
      (∀ δ, PositiveCrossingBelow (normalizedHeight clientState) 0 2
        clientNegative δ → VerticalDominated γ δ → VerticalDominated δ γ) ∧
      canonicalBelowFootprintRegion (normalizedHeight clientState) 0 2
        clientNegative = belowBacktrackingPathRegion ((0 : Lattice).1 + (2 : ℕ),
        (0 : Lattice).2 - 24 * (2 : ℕ)) 2 (48 * 2) γ ∧
      canonicalBelowFootprintRegion (normalizedHeight clientState) 0 2
        clientNegative ⊆ belowBacktrackingPathRegion ((0 : Lattice).1 + (2 : ℕ),
        (0 : Lattice).2 - 24 * (2 : ℕ)) 2 (48 * 2) clientNegative := by
  exact canonicalBelowFootprintRegion_spec clientHigh_positiveCrossingBelow_normalized

/-- The selector is a measurable function on the actual square-ice environment
space, not merely a property of each fixed path. -/
theorem clientMeasurableSelection :
    @Measurable Environment (Option VerticalFootprint) inferInstance ⊤
      (fun ω => canonicalVerticalHighestFootprint (normalizedHeight ω) 0 2
        clientNegative) :=
  measurable_canonicalVerticalHighestFootprint 0 2 clientNegative

/-- The selected resampling region is likewise a measurable finite-set-valued
observation. -/
theorem clientMeasurableRegion :
    @Measurable Environment (Finset Lattice) inferInstance ⊤
      (fun ω => canonicalBelowFootprintRegion (normalizedHeight ω) 0 2
        clientNegative) :=
  measurable_canonicalBelowFootprintRegion 0 2 clientNegative

end
end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.MeasurableClient
