import SquareIce.Probability.RaySpinkaPlanarDualityM2

/-!
# Corrected level-(2,1) blocking through a Jordan circuit

Primary source: Duminil-Copin--Harel--Laslier--Raoufi--Ray,
`arXiv:1911.00092v2`, page 8, Lemma 2.4(i).  This module supplies a global
polyline/winding step for the corrected `h > 1` diagonal versus `h ≤ 1`
ordinary duality.  It deliberately does not assert the still-missing
arc-completion theorem for an arbitrary source quad.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.PlanarDuality

open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SymmetricQuad

@[simp] lemma pathTrace_nil : PathTrace ([] : List Vertex) = ∅ := by
  ext p
  simp [PathTrace, Consecutive]

@[simp] lemma pathTrace_singleton (a : Vertex) : PathTrace [a] = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨u, v, ⟨pre, post, hcat⟩, hp⟩
  cases pre <;> simp at hcat

/-- Both endpoints of an actual list edge belong to its polyline trace. -/
lemma mem_pathTrace_of_consecutive {γ : List Vertex} {u v : Vertex}
    (h : Consecutive γ u v) :
    toPlane u ∈ PathTrace γ ∧ toPlane v ∈ PathTrace γ := by
  constructor <;> refine ⟨u, v, h, ?_⟩
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

/-- Reversing a list reverses every consecutive ordered pair. -/
lemma Consecutive.reverse {V : Type*} {γ : List V} {u v : V}
    (h : Consecutive γ u v) : Consecutive γ.reverse v u := by
  obtain ⟨pre, post, rfl⟩ := h
  refine ⟨post.reverse, pre.reverse, ?_⟩
  simp [List.append_assoc]

/-- Reversing a polyline does not change its geometric trace. -/
theorem pathTrace_reverse (γ : List Vertex) :
    PathTrace γ.reverse = PathTrace γ := by
  ext p
  constructor
  · rintro ⟨u, v, h, hp⟩
    refine ⟨v, u, ?_, ?_⟩
    · simpa using h.reverse
    · rwa [segment_symm]
  · rintro ⟨u, v, h, hp⟩
    refine ⟨v, u, h.reverse, ?_⟩
    rwa [segment_symm]

/-- The trace after a genuine first edge is that edge union the remaining
trace.  In particular, the convention that a singleton has empty trace is
preserved exactly. -/
lemma pathTrace_cons_cons (a b : Vertex) (tail : List Vertex) :
    PathTrace (a :: b :: tail) =
      segment ℝ (toPlane a) (toPlane b) ∪ PathTrace (b :: tail) := by
  ext p
  constructor
  · rintro ⟨u, v, ⟨pre, post, hcat⟩, hp⟩
    cases pre with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcat
        obtain ⟨rfl, rfl, rfl⟩ := hcat
        exact Or.inl hp
    | cons c pre =>
        right
        refine ⟨u, v, ⟨pre, post, ?_⟩, hp⟩
        have hcat' : a = c ∧ b :: tail = pre ++ u :: v :: post := by
          simpa only [List.cons_append, List.cons.injEq] using hcat
        exact hcat'.2
  · intro hp
    rcases hp with hp | hp
    · exact ⟨a, b, ⟨[], tail, rfl⟩, hp⟩
    · obtain ⟨u, v, ⟨pre, post, hcat⟩, hp⟩ := hp
      exact ⟨u, v, ⟨a :: pre, post, by simp [hcat]⟩, hp⟩

/-- Every polyline trace is preconnected, with no simplicity,
non-self-intersection, or endpoint-order assumption. -/
theorem isPreconnected_pathTrace (γ : List Vertex) :
    IsPreconnected (PathTrace γ) := by
  induction γ with
  | nil =>
      rw [pathTrace_nil]
      exact isPreconnected_empty
  | cons a tail ih =>
      cases tail with
      | nil =>
          rw [pathTrace_singleton]
          exact isPreconnected_empty
      | cons b tail =>
          cases tail with
          | nil =>
              rw [pathTrace_cons_cons, pathTrace_singleton, Set.union_empty]
              exact (convex_segment (toPlane a) (toPlane b)).isPreconnected
          | cons c tail =>
              rw [pathTrace_cons_cons]
              apply IsPreconnected.union'
                (s := segment ℝ (toPlane a) (toPlane b))
                (t := PathTrace (b :: c :: tail)) ?_
                (convex_segment (toPlane a) (toPlane b)).isPreconnected ih
              refine ⟨toPlane b, right_mem_segment ℝ _ _, ?_⟩
              exact (mem_pathTrace_of_consecutive
                (γ := b :: c :: tail) (u := b) (v := c) ⟨[], tail, rfl⟩).1

/-- Winding is constant along any polyline which avoids a polygon boundary.
No simplicity assumption on the polyline is needed. -/
theorem winding_eq_of_mem_pathTrace (P : Pick.LatticePolygon)
    {γ : List Vertex} (hsub : PathTrace γ ⊆ P.boundaryᶜ)
    {p q : ℝ × ℝ} (hp : p ∈ PathTrace γ) (hq : q ∈ PathTrace γ) :
    P.winding p = P.winding q :=
  Pick.winding_const_of_isPreconnected P hsub (isPreconnected_pathTrace γ) hp hq

/-- If two points of a polyline have different winding numbers, its trace
meets the polygon boundary. -/
theorem nonempty_inter_pathTrace_boundary_of_winding_ne
    (P : Pick.LatticePolygon) {γ : List Vertex} {p q : ℝ × ℝ}
    (hp : p ∈ PathTrace γ) (hq : q ∈ PathTrace γ)
    (hw : P.winding p ≠ P.winding q) :
    (PathTrace γ ∩ P.boundary).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : PathTrace γ ⊆ P.boundaryᶜ := by
    intro z hz hzb
    have hne : (PathTrace γ ∩ P.boundary).Nonempty := ⟨z, hz, hzb⟩
    rw [hempty] at hne
    simp at hne
  exact hw (winding_eq_of_mem_pathTrace P hsub hp hq)

/-- A global topological separator implies a common vertex of the source
ordinary and diagonal polylines. -/
theorem exists_common_vertex_of_winding_ne_of_boundary_subset
    (P : Pick.LatticePolygon) {γ δ : List Vertex}
    (hγ : γ.IsChain OrdinaryAdjacent) (hδ : δ.IsChain CrossAdjacent)
    {p q : ℝ × ℝ} (hp : p ∈ PathTrace γ) (hq : q ∈ PathTrace γ)
    (hw : P.winding p ≠ P.winding q)
    (hboundary : P.boundary ⊆ PathTrace δ) :
    ∃ z : Vertex, z ∈ γ ∧ z ∈ δ := by
  obtain ⟨x, hxγ, hxP⟩ := nonempty_inter_pathTrace_boundary_of_winding_ne
    P hp hq hw
  exact exists_common_vertex_of_ordinary_cross_trace_intersection
    hγ hδ ⟨hxγ, hboundary hxP⟩

/-- **Corrected level-(2,1) global circuit blocking.** A diagonal `h > 1`
trace containing a polygon boundary meets every ordinary `h ≤ 1` polyline on
which the polygon has unequal endpoint windings.  Both polylines may self-touch
or self-cross and either may be traversed in reverse. -/
theorem nonempty_inter_pathTrace_of_ordinary_le_cross_gt_of_winding_ne
    (P : Pick.LatticePolygon) {γ δ : List Vertex}
    (hγ : γ.IsChain OrdinaryAdjacent) (hδ : δ.IsChain CrossAdjacent)
    (h : Vertex → ℤ)
    (hγle : ∀ z ∈ γ, h z ≤ 1) (hδgt : ∀ z ∈ δ, 1 < h z)
    {p q : ℝ × ℝ} (hp : p ∈ PathTrace γ) (hq : q ∈ PathTrace γ)
    (hboundary : P.boundary ⊆ PathTrace δ) :
    P.winding p = P.winding q := by
  by_contra hw
  obtain ⟨z, hzγ, hzδ⟩ := exists_common_vertex_of_winding_ne_of_boundary_subset
    P hγ hδ hp hq hw hboundary
  exact (not_lt_of_ge (hγle z hzγ)) (hδgt z hzδ)

/-- Set-intersection form of the global topological circuit blocker. -/
theorem nonempty_inter_pathTrace_of_winding_ne_of_boundary_subset
    (P : Pick.LatticePolygon) {γ δ : List Vertex}
    {p q : ℝ × ℝ} (hp : p ∈ PathTrace γ) (hq : q ∈ PathTrace γ)
    (hw : P.winding p ≠ P.winding q)
    (hboundary : P.boundary ⊆ PathTrace δ) :
    (PathTrace γ ∩ PathTrace δ).Nonempty := by
  obtain ⟨x, hxγ, hxP⟩ := nonempty_inter_pathTrace_boundary_of_winding_ne
    P hp hq hw
  exact ⟨x, hxγ, hboundary hxP⟩

end SquareIce.RaySpinka.PlanarDuality
