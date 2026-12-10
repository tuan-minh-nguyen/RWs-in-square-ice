import SquareIce.Probability.DCKMOReflectedSlit
import SquareIce.Probability.DCKMOStripBetween

/-!
# The boundary of the reflected slit enlargement

At a shared portion of two simple lattice cycles, incident sides
determine the changes of membership of the four primal corners.
Agreement at one corner propagates along the path. In the slit
construction the fixed bottom row supplies that agreement, so the
stopped path remains on the boundary after adjoining its reflected
region, as in DCKMO Lemma 3.5 (DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem Walk.edges_incident_start_of_isPath {α : Type*} {G : SimpleGraph α}
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) {e : Sym2 α}
    (he : e ∈ p.edges) (ha : a ∈ e) : e = s(a, p.snd) := by
  cases p with
  | nil => simp at he
  | cons hab q =>
    rcases List.mem_cons.mp he with h | h
    · simpa only [Dart.edge, Walk.snd_cons] using h
    · have hnot := (List.nodup_cons.mp hp.support_nodup).1
      exact (hnot (q.mem_support_of_mem_edges h ha)).elim

private theorem cycle_incident_edges_at_start {α : Type*} {G : SimpleGraph α}
    {x : α} (c : G.Walk x x) (hc : c.IsCycle) :
    ∃ f g : Sym2 α, ∀ e ∈ c.edges, x ∈ e → e = f ∨ e = g := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ y _ h q =>
    have hq := ((Walk.cons_isCycle_iff q h).mp hc).1
    refine ⟨s(x, y), s(x, q.reverse.snd), ?_⟩
    intro e he hxe
    rcases List.mem_cons.mp he with he | he
    · exact Or.inl he
    · apply Or.inr
      apply Walk.edges_incident_start_of_isPath q.reverse ((Walk.isPath_reverse_iff q).mpr hq) _ hxe
      rw [Walk.edges_reverse, List.mem_reverse]
      exact he

private theorem cycle_incident_edges {α : Type*} {G : SimpleGraph α}
    {a x : α} (γ : G.Walk a a) (hγ : γ.IsCycle) (hx : x ∈ γ.support) :
    ∃ f g : Sym2 α, ∀ e ∈ γ.edges, x ∈ e → e = f ∨ e = g := by
  classical
  obtain ⟨f, g, h⟩ := cycle_incident_edges_at_start (γ.rotate x hx) (hγ.rotate hx)
  exact ⟨f, g, fun e he => h e ((γ.rotate_edges x hx).perm.mem_iff.mpr he)⟩

private theorem cycle_incident_edges_of_two {α : Type*} {G : SimpleGraph α}
    {a x : α} (γ : G.Walk a a) (hγ : γ.IsCycle) {f g : Sym2 α}
    (hfg : f ≠ g) (hf : f ∈ γ.edges) (hg : g ∈ γ.edges)
    (hxf : x ∈ f) (hxg : x ∈ g) :
    ∀ e ∈ γ.edges, x ∈ e → e = f ∨ e = g := by
  obtain ⟨f', g', h⟩ := cycle_incident_edges γ hγ (γ.mem_support_of_mem_edges hf hxf)
  rcases h f hf hxf with rfl | rfl
  · have hg' := (h g hg hxg).resolve_left (Ne.symm hfg)
    intro e he hx
    simpa only [← hg'] using h e he hx
  · have hf' := (h g hg hxg).resolve_right (Ne.symm hfg)
    intro e he hx
    exact (h e he hx).elim (fun hh => Or.inr (hh.trans hf'.symm)) Or.inl

private theorem agree_across_side {A B C D : Prop}
    (h : (A ∧ ¬ B ∨ ¬ A ∧ B) ↔ (C ∧ ¬ D ∨ ¬ C ∧ D)) :
    (A ↔ C) ∨ (B ↔ D) → (A ↔ C) ∧ (B ↔ D) := by
  tauto

private theorem faceCorners_agree_of_incident_edges {V W : Set Lattice} [Fintype V] [Fintype W]
    (x : Lattice) (h : ∀ e : Sym2 Lattice, x ∈ e →
      (e ∈ ambientGeneratedFaceBoundaryEdges V ↔ e ∈ ambientGeneratedFaceBoundaryEdges W))
    (hseed : ∃ z ∈ faceCorners x, z ∈ V ↔ z ∈ W) :
    ∀ z ∈ faceCorners x, z ∈ V ↔ z ∈ W := by
  have hS := h (rightDualSide x) (Sym2.mem_iff.mpr (.inr rfl))
  have hW := h (upperDualSide x) (Sym2.mem_iff.mpr (.inr rfl))
  have hN := h (rightDualSide (north x))
    (Sym2.mem_iff.mpr (.inl (by change x = (x.1, x.2 + 1 - 1); simp)))
  have hE := h (upperDualSide (east x))
    (Sym2.mem_iff.mpr (.inl (by change x = (x.1 + 1 - 1, x.2); simp)))
  have hcomm : east (north x) = north (east x) := rfl
  rw [ambient_boundary_rightSide_iff, ambient_boundary_rightSide_iff] at hS
  rw [ambient_boundary_upperSide_iff, ambient_boundary_upperSide_iff] at hW
  rw [ambient_boundary_rightSide_iff, ambient_boundary_rightSide_iff, hcomm] at hN
  rw [ambient_boundary_upperSide_iff, ambient_boundary_upperSide_iff] at hE
  have hStart : x ∈ V ↔ x ∈ W := by
    obtain ⟨z, hz, hZ⟩ := hseed
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hZ
    · exact (agree_across_side hS (.inr hZ)).1
    · exact (agree_across_side hW (.inr hZ)).1
    · exact (agree_across_side hW
        (.inr ((agree_across_side hN (.inr hZ)).1))).1
  have hEast := (agree_across_side hS (.inl hStart)).2
  have hNorth := (agree_across_side hW (.inl hStart)).2
  have hNorthEast := (agree_across_side hE (.inl hEast)).2
  intro z hz
  simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hStart
  · exact hEast
  · exact hNorth
  · exact hNorthEast

private theorem exposed_side_union_of_corners_agree {V W : Set Lattice}
    [Fintype V] [Fintype W] [Fintype (V ∪ W : Set Lattice)] {x y : Lattice}
    (hxy : ColoringAdjacent x y) (h : ∀ z ∈ faceCorners x, z ∈ V ↔ z ∈ W)
    (he : s(x, y) ∈ ambientGeneratedFaceBoundaryEdges V) :
    s(x, y) ∈ ambientGeneratedFaceBoundaryEdges (V ∪ W) := by
  have hside {a b : Lattice} (ha : a ∈ faceCorners x) (hb : b ∈ faceCorners x)
      (he : a ∈ V ∧ b ∉ V ∨ a ∉ V ∧ b ∈ V) :
      a ∈ V ∪ W ∧ b ∉ V ∪ W ∨ a ∉ V ∪ W ∧ b ∈ V ∪ W := by
    simpa only [Set.mem_union, ← h a ha, ← h b hb, or_self] using he
  rcases hxy with rfl | h' | rfl | h'
  · have hEq : s(x, east x) = upperDualSide (east x) := by simp [upperDualSide, east]
    rw [hEq, ambient_boundary_upperSide_iff] at he ⊢
    exact hside (by simp [faceCorners]) (by simp [faceCorners]) he
  · have hEq : s(x, y) = upperDualSide x := by rw [← h', Sym2.eq_swap]; simp [upperDualSide, east]
    rw [hEq, ambient_boundary_upperSide_iff] at he ⊢
    exact hside (by simp [faceCorners]) (by simp [faceCorners]) he
  · have hEq : s(x, north x) = rightDualSide (north x) := by simp [rightDualSide, north]
    rw [hEq, ambient_boundary_rightSide_iff] at he ⊢
    exact hside (by simp [faceCorners]) (by simp [faceCorners, east, north]) he
  · have hEq : s(x, y) = rightDualSide x := by rw [← h', Sym2.eq_swap]; simp [rightDualSide, north]
    rw [hEq, ambient_boundary_rightSide_iff] at he ⊢
    exact hside (by simp [faceCorners]) (by simp [faceCorners]) he

private theorem exists_common_faceCorner {x y : Lattice} (h : ColoringAdjacent x y) :
    ∃ z, z ∈ faceCorners x ∧ z ∈ faceCorners y := by
  rcases h with rfl | h | rfl | h
  · exact ⟨east x, by simp [faceCorners], by simp [faceCorners]⟩
  · rw [← h]
    exact ⟨east y, by simp [faceCorners], by simp [faceCorners]⟩
  · exact ⟨north x, by simp [faceCorners], by simp [faceCorners]⟩
  · rw [← h]
    exact ⟨north y, by simp [faceCorners], by simp [faceCorners]⟩

/-- An initial agreement at one corner propagates along a path shared
by two simple cycles with the same incoming step. Each side of this
path is exposed in their union. -/
theorem sharedPath_edges_on_union_boundary {c d a b : Lattice}
    (γ : latticeGraph.Walk c c) (δ : latticeGraph.Walk d d) (hγ : γ.IsCycle) (hδ : δ.IsCycle)
    [Fintype (latticeCycleInterior γ)] [Fintype (latticeCycleInterior δ)]
    [Fintype (latticeCycleInterior γ ∪ latticeCycleInterior δ : Set Lattice)]
    (p : latticeGraph.Walk a b) (hp : p.IsPath)
    (hγp : p.edges ⊆ γ.edges) (hδp : p.edges ⊆ δ.edges)
    {prev : Lattice} (hprev : prev ∉ p.support)
    (hγprev : s(prev, a) ∈ γ.edges) (hδprev : s(prev, a) ∈ δ.edges)
    (hseed : ∃ z ∈ faceCorners a, z ∈ latticeCycleInterior γ ↔ z ∈ latticeCycleInterior δ) :
    ∀ e ∈ p.edges, e ∈ ambientGeneratedFaceBoundaryEdges (latticeCycleInterior γ ∪ latticeCycleInterior δ) := by
  induction p generalizing prev with
  | nil => simp
  | @cons a y b hay p ih =>
    have hne : s(prev, a) ≠ s(a, y) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨ha, _⟩ | ⟨hy, _⟩
      · exact hprev (ha.symm ▸ (Walk.start_mem_support _))
      · exact hprev (hy.symm ▸ List.mem_cons_of_mem _ p.start_mem_support)
    have hhead : s(a, y) ∈ (Walk.cons hay p).edges := List.mem_cons_self
    have hγhead := hγp hhead
    have hδhead := hδp hhead
    have hxa : a ∈ s(prev, a) := Sym2.mem_iff.mpr (.inr rfl)
    have hya : a ∈ s(a, y) := Sym2.mem_iff.mpr (.inl rfl)
    have hΓ := cycle_incident_edges_of_two γ hγ hne hγprev hγhead hxa hya
    have hΔ := cycle_incident_edges_of_two δ hδ hne hδprev hδhead hxa hya
    have hA := faceCorners_agree_of_incident_edges a (fun e he => by
      simp only [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hγ.isTrail,
        ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hδ.isTrail, List.mem_toFinset]
      exact ⟨fun h => (hΓ e h he).elim (fun h => h ▸ hδprev) (fun h => h ▸ hδhead),
        fun h => (hΔ e h he).elim (fun h => h ▸ hγprev) (fun h => h ▸ hγhead)⟩) hseed
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · apply exposed_side_union_of_corners_agree hay hA
      rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hγ.isTrail]
      exact List.mem_toFinset.mpr hγhead
    · obtain ⟨z, hza, hzy⟩ := exists_common_faceCorner hay
      have hpath := List.nodup_cons.mp hp.support_nodup
      exact ih (Walk.IsPath.mk' hpath.2)
        (fun _ h => hγp (List.mem_cons_of_mem _ h)) (fun _ h => hδp (List.mem_cons_of_mem _ h))
        hpath.1 hγhead hδhead ⟨z, hzy, hA z hza⟩ e he


/-- The lower row of generated faces lies strictly below the lowest
primal vertices. -/
theorem notMem_primal_of_on_lower_row {V : Set Lattice} {s : ℤ}
    (hV : ∀ x ∈ generatedFaceDomain V, s ≤ x.2) {z : Lattice} (hz : z.2 = s) : z ∉ V := by
  intro h
  let x : Lattice := (z.1, z.2 - 1)
  have he : north x = z := Prod.ext rfl (by dsimp [x, north]; omega)
  have hx : x ∈ generatedFaceDomain V := ⟨z, by rw [← he]; simp [faceCorners], h⟩
  have hn := hV x hx
  change s ≤ z.2 - 1 at hn
  omega

/-- In the union with the reflected region, the stopped path and the
opposite bottom segment are still on the common boundary. The two
cycles share the edge immediately to the right of their bottom start.
Their interiors both exclude all primal vertices on the bottom row. -/
theorem reflectedSlit_arcs_on_common_boundary {a b c d z : Lattice} {m : ℤ}
    (L : latticeGraph.Walk a b) (R : latticeGraph.Walk c d) (p : latticeGraph.Walk a z)
    (hsub : p.IsSubwalk L) (hp : p.IsPath)
    (hbot : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (hac : a.1 < c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hm : a.1 < m) (hz : z.1 = m)
    (hγ : (stripBetweenCycle L R hac.le hbd ha hb).IsCycle)
    (hδ : (reflectedSlitCycle p hm.le hz).IsCycle)
    (hγs : ∀ x ∈ generatedFaceDomain (latticeCycleInterior (stripBetweenCycle L R hac.le hbd ha hb)),
      a.2 ≤ x.2)
    (hδs : ∀ x ∈ generatedFaceDomain (latticeCycleInterior (reflectedSlitCycle p hm.le hz)),
      a.2 ≤ x.2) :
    let V := latticeCycleInterior (stripBetweenCycle L R hac.le hbd ha hb)
    let W := latticeCycleInterior (reflectedSlitCycle p hm.le hz)
    ∀ x, (x ∈ p.support ∨ x.2 = a.2 ∧ m ≤ x.1 ∧ x.1 ≤ 2 * m - a.1) →
      x ∈ generatedFaceDomain W ∧ ¬ faceCorners x ⊆ V ∪ W := by
  classical
  intro V W x hx
  let γ := stripBetweenCycle L R hac.le hbd ha hb
  let δ := reflectedSlitCycle p hm.le hz
  let _ : Fintype V := (latticeCycleInterior_finite γ).fintype
  let _ : Fintype W := (latticeCycleInterior_finite δ).fintype
  let _ : Fintype (V ∪ W : Set Lattice) := ((latticeCycleInterior_finite γ).union (latticeCycleInterior_finite δ)).fintype
  have hγp : p.edges ⊆ γ.edges := fun e he =>
    (mem_stripBetweenCycle_edges L R hac.le hbd ha hb e).mpr (Or.inl (Or.inl (hsub.edges_subset he)))
  have hδp : p.edges ⊆ δ.edges := by
    intro e he
    simp only [δ, reflectedSlitCycle, Walk.edges_append, List.mem_append]
    exact Or.inl he
  have hγa : s(east a, a) ∈ γ.edges := by
    apply (mem_stripBetweenCycle_edges L R hac.le hbd ha hb _).mpr
    apply Or.inr
    apply Or.inr
    exact (mem_stripRowPath_edges hac.le ha _).mpr ⟨a.1, le_rfl, hac, Sym2.eq_swap⟩
  have hδa : s(east a, a) ∈ δ.edges := by
    simp only [δ, reflectedSlitCycle, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
    apply Or.inr
    apply Or.inr
    apply Or.inr
    change s(east a, a) ∈ (stripRowPath (a := a) (b := (m, a.2)) hm.le rfl).edges
    exact (mem_stripRowPath_edges (a := a) (b := (m, a.2)) hm.le rfl _).mpr ⟨a.1, le_rfl, hm, Sym2.eq_swap⟩
  have hprev : east a ∉ p.support := fun h => by
    have hf := congrArg Prod.fst (hbot (east a) h rfl)
    change a.1 + 1 = a.1 at hf
    omega
  have hseed : ∃ u ∈ faceCorners a, u ∈ V ↔ u ∈ W :=
    ⟨a, by simp [faceCorners], iff_of_false (notMem_primal_of_on_lower_row hγs rfl)
      (notMem_primal_of_on_lower_row hδs rfl)⟩
  have hxδ : x ∈ δ.support := by
    rcases hx with hx | hx
    · simp only [δ, reflectedSlitCycle, Walk.mem_support_append_iff]
      exact .inl hx
    · exact mem_reflectedSlitCycle_support_of_bottom p hm.le hz hx
  obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hδ.not_nil).mp hxδ
  have heW : e ∈ ambientGeneratedFaceBoundaryEdges W := by
    rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hδ.isTrail]
    exact List.mem_toFinset.mpr he
  refine ⟨mem_generatedFaceDomain_of_ambient_boundary heW hxe, ?_⟩
  rcases hx with hx | hx
  · have hn : ¬ p.Nil := Walk.not_nil_of_ne (by
      intro he
      have hx := congrArg Prod.fst he
      omega)
    obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hx
    exact not_faceCorners_subset_of_ambient_boundary
      (sharedPath_edges_on_union_boundary γ δ hγ hδ p hp hγp hδp hprev hγa hδa hseed e he) hxe
  · intro h
    have hxVW := h (show x ∈ faceCorners x by simp [faceCorners])
    exact hxVW.elim (notMem_primal_of_on_lower_row hγs hx.1) (notMem_primal_of_on_lower_row hδs hx.1)


private theorem rowPath_incident_sides {a b x : Lattice}
    (h : a.1 ≤ b.1) (hy : a.2 = b.2)
    (hx : x ∈ (stripRowPath h hy).support) (hna : x ≠ a) (hnb : x ≠ b) :
    upperDualSide x ∈ (stripRowPath h hy).edges ∧
      upperDualSide (east x) ∈ (stripRowPath h hy).edges := by
  obtain ⟨⟨hlo, hhi⟩, hrow⟩ := (mem_stripRowPath_support h hy x).mp hx
  have hxa : a.1 < x.1 := lt_of_le_of_ne hlo (fun h => hna (Prod.ext h.symm hrow))
  have hxb : x.1 < b.1 := lt_of_le_of_ne hhi (fun h => hnb (Prod.ext h (hrow.trans hy)))
  constructor
  · refine (mem_stripRowPath_edges h hy _).mpr ⟨x.1 - 1, by omega, by omega, ?_⟩
    exact Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext rfl hrow, Prod.ext (by omega) hrow⟩)
  · refine (mem_stripRowPath_edges h hy _).mpr ⟨x.1, hxa.le, hxb, ?_⟩
    exact Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext (by simp [east]) hrow, Prod.ext rfl hrow⟩)

private theorem bottom_neighbour_mem {V : Set Lattice} {x y : Lattice}
    (hxy : ColoringAdjacent x y) (hrow : x.2 ≤ y.2)
    (h₁ : north x ∈ V) (h₂ : north (east x) ∈ V) : y ∈ generatedFaceDomain V := by
  rcases hxy with rfl | hxy | rfl | hxy
  · exact ⟨north (east x), by simp [faceCorners], h₂⟩
  · exact ⟨north x, by rw [← hxy]; simp [faceCorners], h₁⟩
  · exact ⟨north x, by simp [faceCorners], h₁⟩
  · have he : y.2 + 1 = x.2 := congrArg Prod.snd hxy
    omega

private theorem top_neighbour_mem {V : Set Lattice} {x y : Lattice}
    (hxy : ColoringAdjacent x y) (hrow : y.2 ≤ x.2)
    (h₁ : x ∈ V) (h₂ : east x ∈ V) : y ∈ generatedFaceDomain V := by
  rcases hxy with rfl | hxy | rfl | hxy
  · exact ⟨east x, by simp [faceCorners], h₂⟩
  · exact ⟨x, by rw [← hxy]; simp [faceCorners], h₁⟩
  · change x.2 + 1 ≤ x.2 at hrow
    omega
  · exact ⟨x, by rw [← hxy]; simp [faceCorners], h₁⟩

/-- A step out of the domain between the two paths which stays in the
strip leaves through one of the paths. The interior faces of a
horizontal boundary segment have all their in-strip neighbours in the
generated domain. -/
theorem mem_stripBetween_paths_of_adjacent_outside {a b c d : Lattice}
    (L : latticeGraph.Walk a b) (R : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hγ : (stripBetweenCycle L R hac hbd ha hb).IsCycle)
    {V : Set Lattice} (hV : V = latticeCycleInterior (stripBetweenCycle L R hac hbd ha hb))
    (hrows : ∀ x ∈ generatedFaceDomain V, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    {x y : Lattice} (hx : x ∈ generatedFaceDomain V) (hy : y ∉ generatedFaceDomain V)
    (hys : a.2 ≤ y.2 ∧ y.2 ≤ b.2) (hxy : ColoringAdjacent x y) :
    x ∈ L.support ∨ x ∈ R.support := by
  subst V
  let γ := stripBetweenCycle L R hac hbd ha hb
  let _ : Fintype (latticeCycleInterior γ) := (latticeCycleInterior_finite γ).fintype
  have hxB := mem_generatedFaceBoundary_of_adjacent_outside
    (⟨x, hx⟩ : generatedFaceDomain (latticeCycleInterior γ)) hy hxy
  have hsupp := (mem_generatedFaceBoundary_latticeCycleInterior_iff γ hγ
    ⟨x, hx⟩).mp hxB
  change x ∈ γ.support at hsupp
  simp only [γ, stripBetweenCycle, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hsupp
  rcases hsupp with (hL | ht) | hR | hB
  · exact Or.inl hL
  · by_cases hxb : x = b
    · exact Or.inl (hxb.symm ▸ L.end_mem_support)
    by_cases hxd : x = d
    · exact Or.inr (hxd.symm ▸ R.end_mem_support)
    have hxt := ((mem_stripRowPath_support hbd hb x).mp ht).2
    have hsides := rowPath_incident_sides hbd hb ht hxb hxd
    have hside₁ := (mem_stripBetweenCycle_edges L R hac hbd ha hb _).mpr (Or.inl (Or.inr hsides.1))
    have hside₂ := (mem_stripBetweenCycle_edges L R hac hbd ha hb _).mpr (Or.inl (Or.inr hsides.2))
    have hn (u : Lattice) (hu : u.2 = b.2) : north u ∉ latticeCycleInterior γ := by
      intro h
      have hh := (hrows (north u) ⟨north u, by simp [faceCorners], h⟩).2
      change u.2 + 1 ≤ b.2 at hh
      omega
    have hx₁ := ((latticeCycleInterior_upperSide_iff γ hγ.isTrail x).mpr hside₁).resolve_right
      (fun h => hn x hxt h.2)
    have hx₂ := ((latticeCycleInterior_upperSide_iff γ hγ.isTrail (east x)).mpr hside₂).resolve_right
      (fun h => hn (east x) hxt h.2)
    exact (hy (top_neighbour_mem hxy (hys.2.trans hxt.ge) hx₁.1 hx₂.1)).elim
  · exact Or.inr hR
  · by_cases hxa : x = a
    · exact Or.inl (hxa.symm ▸ L.start_mem_support)
    by_cases hxc : x = c
    · exact Or.inr (hxc.symm ▸ R.start_mem_support)
    have hxt := ((mem_stripRowPath_support hac ha x).mp hB).2
    have hsides := rowPath_incident_sides hac ha hB hxa hxc
    have hside₁ := (mem_stripBetweenCycle_edges L R hac hbd ha hb _).mpr (Or.inr (Or.inr hsides.1))
    have hside₂ := (mem_stripBetweenCycle_edges L R hac hbd ha hb _).mpr (Or.inr (Or.inr hsides.2))
    have hx₁ := ((latticeCycleInterior_upperSide_iff γ hγ.isTrail x).mpr hside₁).resolve_left
      (fun h => notMem_primal_of_on_lower_row (fun z hz => (hrows z hz).1) hxt h.1)
    have hx₂ := ((latticeCycleInterior_upperSide_iff γ hγ.isTrail (east x)).mpr hside₂).resolve_left
      (fun h => notMem_primal_of_on_lower_row (fun z hz => (hrows z hz).1) (show (east x).2 = a.2 from hxt) h.1)
    exact (hy (bottom_neighbour_mem hxy (hxt.le.trans hys.1) hx₁.2 hx₂.2)).elim

/-- A face on either horizontal row is on the boundary of any
generated domain contained between those rows. -/
theorem mem_generatedFaceBoundary_of_extremal_row {V : Set Lattice} {s t : ℤ}
    (hrows : ∀ x ∈ generatedFaceDomain V, s ≤ x.2 ∧ x.2 ≤ t)
    (x : generatedFaceDomain V) (hx : x.1.2 = s ∨ x.1.2 = t) :
    x ∈ generatedFaceBoundary V := by
  intro h
  rcases hx with hx | hx
  · exact notMem_primal_of_on_lower_row (fun z hz => (hrows z hz).1) hx
      (h (by simp [faceCorners]))
  · have hy := h (show north x.1 ∈ faceCorners x.1 by simp [faceCorners])
    have hr := (hrows (north x.1) ⟨north x.1, by simp [faceCorners], hy⟩).2
    change x.1.2 + 1 ≤ t at hr
    omega

end SquareIce.RaySpinka.DCKMOBoundaryPushing
