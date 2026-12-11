import SquareIce.TorusLimit.AgreementPlanarGeometry

/-! # The external agreement edges of a bounded planar component -/

open Set Metric

namespace SquareIce.TorusLimit

open InfiniteVolume

/-- The agreement edges incident to both the closure of the component and the
closure of its unbounded exterior. We retain both orientations of each edge. -/
def planarExternalBoundaryEdges (h : Lattice → ℤ) (C : Set (ℝ × ℝ)) :
    Set (Lattice × Lattice) :=
  {e | AgreementDiagonal h e.1 e.2 ∧
    segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) ⊆
      closure C ∩ closure (filledPlanarRegion C)ᶜ}

theorem planarExternalBoundaryEdges_eq_of_exteriorPoint
    {h : Lattice → ℤ} {C : Set (ℝ × ℝ)} {c p : ℝ × ℝ} {r : ℝ}
    (hC : C ⊆ closedBall c r) (hp : p ∈ (closedBall c r)ᶜ) :
    planarExternalBoundaryEdges h C =
      {e | AgreementDiagonal h e.1 e.2 ∧
        segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) ⊆
          closure C ∩ closure (connectedComponentIn (closure C)ᶜ p)} := by
  rw [planarExternalBoundaryEdges, filledPlanarRegion_eq_compl_exterior hC hp, compl_compl]

theorem planarExternalBoundaryEdges_swap {h : Lattice → ℤ} {C : Set (ℝ × ℝ)}
    {e : Lattice × Lattice} (he : e ∈ planarExternalBoundaryEdges h C) :
    e.swap ∈ planarExternalBoundaryEdges h C := by
  refine ⟨agreementDiagonal_symm he.1, ?_⟩
  change segment ℝ (Pick.toReal e.2) (Pick.toReal e.1) ⊆
    closure C ∩ closure (filledPlanarRegion C)ᶜ
  rw [segment_symm ℝ (Pick.toReal e.2) (Pick.toReal e.1)]
  exact he.2

/-- A bounded planar component has a finite set of external agreement edges. -/
theorem planarExternalBoundaryEdges_finite {h : Lattice → ℤ} {C : Set (ℝ × ℝ)}
    (hC : Bornology.IsBounded C) : (planarExternalBoundaryEdges h C).Finite := by
  have hi : Isometry Pick.toReal := Real.isometry_intCast.prodMap Real.isometry_intCast
  have hcompact : IsCompact (closure C) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hC.closure⟩
  have hf : (Pick.toReal ⁻¹' closure C).Finite :=
    (hi.isClosedEmbedding.isCompact_preimage hcompact).finite_of_discrete
  apply (hf.prod hf).subset
  intro e he
  exact ⟨(he.2 (left_mem_segment ℝ _ _)).1, (he.2 (right_mem_segment ℝ _ _)).1⟩

end SquareIce.TorusLimit
