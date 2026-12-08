import SquareIce.TorusLimit.DKKLMSmallWidthGeometry

set_option autoImplicit false
set_option warningAsError true

/-!
# Explicit boundary and maximal-scale small-width clients

A nonflat three-column trace checks that the geometric set contains even faces
on both horizontal rectangle boundaries, while excluding the point on the
trace itself.  A second client fixes the maximal closed strip `w = 1000` and
`h = 1000 * ρ`: the uniform all-plus estimate retains every reduced site with
no small numerical truncation.  These instantiate the general theorem; they
are not a highest-path construction or a full-plane probability statement.
-/

open scoped BigOperators ENNReal NNReal Classical
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.AdaptiveSmallWidth
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

noncomputable section

/-- A deliberately nonflat height function on columns zero, one and two. -/
def boundaryHeights : Fin (2 + 1) → ℤ := fun i => 6 - 2 * (i : ℤ)

/-- The upper horizontal boundary is retained rather than discarded. -/
theorem top_boundary_mem_belowTraceRegion :
    (0, 4) ∈ belowTraceRegion (0, 0) (0, 0) 2 4 boundaryHeights := by
  apply mem_belowTraceRegion.mpr
  refine ⟨?_, ?_, ⟨0, ?_⟩⟩
  · norm_num [mem_closedStrip]
  · norm_num [EvenFace, Int.even_iff]
  · norm_num [boundaryHeights]

/-- A nonflat intermediate column contributes its own below-trace faces. -/
theorem intermediate_column_mem_belowTraceRegion :
    (1, 3) ∈ belowTraceRegion (0, 0) (0, 0) 2 4 boundaryHeights := by
  apply mem_belowTraceRegion.mpr
  refine ⟨?_, ?_, ⟨1, ?_⟩⟩
  · norm_num [mem_closedStrip]
  · norm_num [EvenFace, Int.even_iff]
  · norm_num [boundaryHeights]

/-- The bottom and right boundaries are both retained. -/
theorem bottom_right_boundary_mem_belowTraceRegion :
    (2, 0) ∈ belowTraceRegion (0, 0) (0, 0) 2 4 boundaryHeights := by
  apply mem_belowTraceRegion.mpr
  refine ⟨?_, ?_, ⟨2, ?_⟩⟩
  · norm_num [mem_closedStrip]
  · norm_num [EvenFace, Int.even_iff]
  · norm_num [boundaryHeights]

/-- The last trace point `(2,2)` is not below itself. -/
theorem last_trace_point_notMem_belowTraceRegion :
    (2, 2) ∉ belowTraceRegion (0, 0) (0, 0) 2 4 boundaryHeights := by
  exact trace_vertex_notMem_belowTraceRegion
    (0, 0) (0, 0) 2 4 boundaryHeights (2 : Fin (2 + 1))

/-- The corresponding torus target is nonempty at every period, so the
geometric client does not disappear under reduction. -/
theorem torus_boundary_belowTraceRegion_nonempty (L : ℕ) :
    (torusBelowTraceRegion L (0, 0) (0, 0) 2 4 boundaryHeights).Nonempty := by
  refine ⟨vertexMod L (0, 4), ?_⟩
  exact vertexMod_mem_torusBelowTraceRegion top_boundary_mem_belowTraceRegion

/-- The maximal DKKLM-scale closed strip still has the exact uniform
conditional all-plus bound for every adaptive height function. -/
theorem maximal_closedStrip_allPlus_lower_bound
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R Q : EvenSpinReveal L) (hRQ : EvenSpinReveal.Compatible R Q)
    (hsupp : ∃ s ∈ R.event ∩ Q.event, s ∈ (spinPMF L c hc).support)
    (x z : Lattice) (ρ : ℕ) (y : Fin (1000 + 1) → ℤ) (hρ : 1 ≤ ρ)
    (hSR : ∀ q ∈ torusBelowTraceRegion L x z 1000 (1000 * ρ) y,
      q ∉ R.spinSupport)
    (hSQ : ∀ q ∈ torusBelowTraceRegion L x z 1000 (1000 * ρ) y,
      q ∉ Q.spinSupport) :
    ((32 * (c : ℝ) ^ 4) ^ (4000000 * ρ))⁻¹ ≤
      (((spinPMF L c hc).filter (R.event ∩ Q.event) hsupp).map
        toSignedState).toMeasure.real
          (signedPositiveSetEvent
            (torusBelowTraceRegion L x z 1000 (1000 * ρ) y)) := by
  exact inv_mul_le_map_filter_inter_measureReal_torusBelowTraceRegion
    hL c hc R Q hRQ hsupp x z 1000 (1000 * ρ) ρ y
      (by norm_num) (by norm_num) hρ le_rfl hSR hSQ

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry.Client
