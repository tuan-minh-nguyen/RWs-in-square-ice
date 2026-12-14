import SquareIce.DCKMO.Geometry.QuadCells

/-!
# Finite primal domains bounded by lattice cycles

A horizontal ray counts vertical sides modulo two. The parity changes
across a side precisely when the closed trail uses it. We construct
the finite set of primal vertices with odd parity and identify its
exact generated boundary. For a simple cycle the original walk lifts
to the generated graph, keeping the order of its vertices. This
supplies the domain construction from a simple boundary in
DCKMO Sections 3.2 and 3.3 (DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight
open SimpleGraph
open scoped BigOperators

namespace SquareIce.DCKMOQuadParity

/-- The right side of the dual square about a primal vertex. -/
def rightDualSide (p : Lattice) : Sym2 Lattice := s((p.1, p.2 - 1), p)

/-- The upper side of the dual square about a primal vertex. -/
def upperDualSide (p : Lattice) : Sym2 Lattice := s((p.1 - 1, p.2), p)

/-- The vertical edges hit by the horizontal ray to the left of a primal
vertex. The ray lies between the two rows of dual vertices of the cell. -/
noncomputable def verticalRayWeight (p : Lattice) : Sym2 Lattice → ZMod 2 := by
  classical
  refine Sym2.lift ⟨fun u v => if u.1 = v.1 ∧ u.1 < p.1 ∧
    (u.2 = p.2 - 1 ∧ v.2 = p.2 ∨ v.2 = p.2 - 1 ∧ u.2 = p.2) then 1 else 0, ?_⟩
  intro u v
  dsimp only
  split_ifs <;> (first | rfl | omega)

private theorem verticalRayWeight_horizontal (p u : Lattice) :
    verticalRayWeight p s(u, east u) = 0 := by
  simp [verticalRayWeight, east]

private theorem verticalRayWeight_vertical (p u : Lattice) :
    verticalRayWeight p s(u, north u) = if u.1 < p.1 ∧ u.2 + 1 = p.2 then 1 else 0 := by
  simp only [verticalRayWeight, Sym2.lift_mk, north, true_and]
  split_ifs <;> (first | rfl | omega)

private theorem step_indicator (i j : ℤ) :
    (if i < j then (1 : ZMod 2) else 0) + (if i < j + 1 then 1 else 0) =
      if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · have h' : i < j + 1 := by omega
    simp [h, h', ne_of_lt h, add_self_eq_zero]
  · simp
  · have h' : ¬ i < j + 1 := by omega
    simp [not_lt.mpr h.le, h', ne_of_gt h]

private theorem rayWeight_east (p : Lattice) (e : Sym2 Lattice) (he : e ∈ latticeGraph.edgeSet) :
    verticalRayWeight p e + verticalRayWeight (east p) e =
      if e = rightDualSide p then 1 else 0 := by
  classical
  have hh (u : Lattice) : s(u, east u) ≠ rightDualSide p := by
    intro h
    simp only [rightDualSide, Sym2.eq_iff, east, Prod.ext_iff] at h
    omega
  have hv (u : Lattice) :
      s(u, north u) = rightDualSide p ↔ u.1 = p.1 ∧ u.2 + 1 = p.2 := by
    simp only [rightDualSide, Sym2.eq_iff, north, Prod.ext_iff]
    omega
  have hvert (u : Lattice) :
      verticalRayWeight p s(u, north u) + verticalRayWeight (east p) s(u, north u) =
        if s(u, north u) = rightDualSide p then 1 else 0 := by
    rw [verticalRayWeight_vertical, verticalRayWeight_vertical]
    simp only [hv]
    dsimp only [east]
    by_cases hy : u.2 + 1 = p.2
    · simp only [hy, and_true]
      exact step_indicator u.1 p.1
    · simp [hy]
  induction e using Sym2.inductionOn with
  | hf u v =>
    have ha : ColoringAdjacent u v := he
    rcases ha with h | h | h | h
    · rw [h, verticalRayWeight_horizontal, verticalRayWeight_horizontal, if_neg (hh u), zero_add]
    · rw [← h, Sym2.eq_swap, verticalRayWeight_horizontal, verticalRayWeight_horizontal,
        if_neg (hh v), zero_add]
    · rw [h]; exact hvert u
    · rw [← h, Sym2.eq_swap]; exact hvert v

private noncomputable def rayRowIndicator (p u : Lattice) : ZMod 2 :=
  if u.1 < p.1 ∧ u.2 = p.2 then 1 else 0

private theorem rayWeight_north (p : Lattice) (e : Sym2 Lattice) (he : e ∈ latticeGraph.edgeSet) :
    verticalRayWeight p e + verticalRayWeight (north p) e +
      (if e = upperDualSide p then 1 else 0) = endpointSum (rayRowIndicator p) e := by
  classical
  have hh (u : Lattice) :
      s(u, east u) = upperDualSide p ↔ u.1 + 1 = p.1 ∧ u.2 = p.2 := by
    simp only [upperDualSide, Sym2.eq_iff, east, Prod.ext_iff]
    omega
  have hv (u : Lattice) : s(u, north u) ≠ upperDualSide p := by
    intro h
    simp only [upperDualSide, Sym2.eq_iff, north, Prod.ext_iff] at h
    omega
  have hhor (u : Lattice) :
      verticalRayWeight p s(u, east u) + verticalRayWeight (north p) s(u, east u) +
        (if s(u, east u) = upperDualSide p then 1 else 0) =
          endpointSum (rayRowIndicator p) s(u, east u) := by
    rw [verticalRayWeight_horizontal, verticalRayWeight_horizontal, zero_add, zero_add,
      endpointSum_mk]
    simp only [hh]
    dsimp only [rayRowIndicator, east]
    by_cases hy : u.2 = p.2
    · simp only [hy, and_true]
      have h : u.1 + 1 < p.1 + 1 ↔ u.1 < p.1 := by omega
      simpa [h, add_comm] using (step_indicator (u.1 + 1) p.1).symm
    · simp [hy]
  have hvert (u : Lattice) :
      verticalRayWeight p s(u, north u) + verticalRayWeight (north p) s(u, north u) +
        (if s(u, north u) = upperDualSide p then 1 else 0) =
          endpointSum (rayRowIndicator p) s(u, north u) := by
    rw [verticalRayWeight_vertical, verticalRayWeight_vertical, if_neg (hv u), add_zero,
      endpointSum_mk]
    dsimp only [rayRowIndicator, north]
    have h : u.2 + 1 = p.2 + 1 ↔ u.2 = p.2 := by omega
    simp [h, add_comm]
  induction e using Sym2.inductionOn with
  | hf u v =>
    have ha : ColoringAdjacent u v := he
    rcases ha with h | h | h | h
    · rw [h]; exact hhor u
    · rw [← h, Sym2.eq_swap]; exact hhor v
    · rw [h]; exact hvert u
    · rw [← h, Sym2.eq_swap]; exact hvert v

/-- Parity of intersections of a horizontal ray with a lattice walk. -/
noncomputable def latticeWalkRayParity {a b : Lattice} (γ : latticeGraph.Walk a b)
    (p : Lattice) : ZMod 2 :=
  (γ.edges.map (verticalRayWeight p)).sum

theorem latticeWalkRayParity_append {a b c : Lattice} (p : latticeGraph.Walk a b)
    (q : latticeGraph.Walk b c) (x : Lattice) :
    latticeWalkRayParity (p.append q) x =
      latticeWalkRayParity p x + latticeWalkRayParity q x := by
  simp only [latticeWalkRayParity, Walk.edges_append, List.map_append, List.sum_append]

theorem latticeWalkRayParity_reverse {a b : Lattice} (p : latticeGraph.Walk a b) (x : Lattice) :
    latticeWalkRayParity p.reverse x = latticeWalkRayParity p x := by
  simp only [latticeWalkRayParity, Walk.edges_reverse, List.map_reverse, List.sum_reverse]

/-- The horizontal ray can intersect a walk only if it visits both
of the rows adjacent to the ray. -/
theorem latticeWalkRayParity_eq_zero_of_missing_row {a b : Lattice} (p : latticeGraph.Walk a b)
    (x : Lattice) {j : ℤ} (hj : j = x.2 - 1 ∨ j = x.2)
    (h : ∀ u ∈ p.support, u.2 ≠ j) : latticeWalkRayParity p x = 0 := by
  classical
  rw [latticeWalkRayParity, sum_map_edges_congr p (g := fun _ => 0)]
  · simp
  · intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hu := h u (p.fst_mem_support_of_mem_edges he)
      have hv := h v (p.snd_mem_support_of_mem_edges he)
      simp only [verticalRayWeight, Sym2.lift_mk]
      split_ifs <;> first | rfl | omega

/-- A walk confined to one row contributes no intersections to a
horizontal ray between rows. -/
theorem latticeWalkRayParity_eq_zero_of_row {a b : Lattice} (p : latticeGraph.Walk a b) (x : Lattice)
    {s : ℤ} (hp : ∀ u ∈ p.support, u.2 = s) : latticeWalkRayParity p x = 0 := by
  rw [latticeWalkRayParity, sum_map_edges_congr p (g := fun _ => 0)]
  · simp
  · intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hu := hp u (p.fst_mem_support_of_mem_edges he)
      have hv := hp v (p.snd_mem_support_of_mem_edges he)
      simp only [verticalRayWeight, Sym2.lift_mk]
      apply if_neg
      omega

/-- Parity of the ray intersections with a closed lattice walk. -/
noncomputable abbrev latticeCycleInteriorParity {a : Lattice} (γ : latticeGraph.Walk a a)
    (p : Lattice) : ZMod 2 :=
  latticeWalkRayParity γ p

private theorem sum_edgeIndicator {a b : Lattice} (γ : latticeGraph.Walk a b)
    (hγ : γ.IsTrail) (s : Sym2 Lattice) :
    (γ.edges.map (fun e => if e = s then (1 : ZMod 2) else 0)).sum =
      if s ∈ γ.edges then 1 else 0 := by
  classical
  rw [← sum_edges_toFinset γ hγ, ← Finset.sum_filter]
  by_cases hs : s ∈ γ.edges
  · have h : (γ.edges.toFinset.filter (· = s)) = {s} := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
      exact ⟨And.right, fun h => ⟨h.symm ▸ hs, h⟩⟩
    rw [h]
    simp [hs]
  · have h : (γ.edges.toFinset.filter (· = s)) = ∅ := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false]
      exact fun ⟨he, he'⟩ => hs (he' ▸ he)
    rw [h]
    simp [hs]

/-- Across a vertical side, ray parity changes precisely when the
trail uses that side. -/
theorem latticeWalkRayParity_east {a b : Lattice} (γ : latticeGraph.Walk a b)
    (hγ : γ.IsTrail) (p : Lattice) :
    latticeWalkRayParity γ p + latticeWalkRayParity γ (east p) =
      if rightDualSide p ∈ γ.edges then 1 else 0 := by
  classical
  rw [latticeWalkRayParity, latticeWalkRayParity, ← List.sum_map_add]
  rw [sum_map_edges_congr γ (fun _ he => rayWeight_east p _ (γ.edges_subset_edgeSet he)),
    sum_edgeIndicator γ hγ]

private theorem latticeWalkRayParity_north_sum {a b : Lattice} (γ : latticeGraph.Walk a b)
    (hγ : γ.IsTrail) (p : Lattice) :
    latticeWalkRayParity γ p + latticeWalkRayParity γ (north p) +
      (if upperDualSide p ∈ γ.edges then 1 else 0) =
        rayRowIndicator p a + rayRowIndicator p b := by
  classical
  rw [latticeWalkRayParity, latticeWalkRayParity, ← sum_edgeIndicator γ hγ,
    ← List.sum_map_add, ← List.sum_map_add]
  rw [sum_map_edges_congr γ (fun _ he => rayWeight_north p _ (γ.edges_subset_edgeSet he)),
    sum_endpointSum_walk]

/-- Across a horizontal side away from the endpoint rows, ray parity
changes precisely when the trail uses that side. -/
theorem latticeWalkRayParity_north {a b : Lattice} (γ : latticeGraph.Walk a b)
    (hγ : γ.IsTrail) (p : Lattice) (ha : a.2 ≠ p.2) (hb : b.2 ≠ p.2) :
    latticeWalkRayParity γ p + latticeWalkRayParity γ (north p) =
      if upperDualSide p ∈ γ.edges then 1 else 0 := by
  classical
  have h := latticeWalkRayParity_north_sum γ hγ p
  simp only [rayRowIndicator, ha, hb, and_false, if_false, add_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)

/-- Across a vertical side, the two primal cells have different ray
parities precisely when the closed trail uses that side. -/
theorem latticeCycleInteriorParity_east {a : Lattice} (γ : latticeGraph.Walk a a)
    (hγ : γ.IsTrail) (p : Lattice) :
    latticeCycleInteriorParity γ p + latticeCycleInteriorParity γ (east p) =
      if rightDualSide p ∈ γ.edges then 1 else 0 :=
  latticeWalkRayParity_east γ hγ p

/-- Across a horizontal side, the two primal cells have different ray
parities precisely when the closed trail uses that side. -/
theorem latticeCycleInteriorParity_north {a : Lattice} (γ : latticeGraph.Walk a a)
    (hγ : γ.IsTrail) (p : Lattice) :
    latticeCycleInteriorParity γ p + latticeCycleInteriorParity γ (north p) =
      if upperDualSide p ∈ γ.edges then 1 else 0 := by
  classical
  have h := latticeWalkRayParity_north_sum γ hγ p
  rw [add_self_eq_zero] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)

/-- Ray parity is constant across a vertical side avoided by a walk,
even when the walk repeats other sides. -/
theorem latticeWalkRayParity_east_eq_of_notMem {a b : Lattice} (γ : latticeGraph.Walk a b)
    (p : Lattice) (h : rightDualSide p ∉ γ.edges) :
    latticeWalkRayParity γ p = latticeWalkRayParity γ (east p) := by
  classical
  have hz : latticeWalkRayParity γ p + latticeWalkRayParity γ (east p) = 0 := by
    rw [latticeWalkRayParity, latticeWalkRayParity, ← List.sum_map_add,
      sum_map_edges_congr γ (g := fun _ => 0)]
    · simp
    · intro e he
      have he' : e ≠ rightDualSide p := fun he' => h (he' ▸ he)
      simpa only [he', if_false] using rayWeight_east p e (γ.edges_subset_edgeSet he)
  exact (eq_neg_of_add_eq_zero_left hz).trans (ZMod.neg_eq_self_mod_two _)

/-- Ray parity is constant across a horizontal side avoided by a
closed walk, even when the walk repeats other sides. -/
theorem latticeCycleInteriorParity_north_eq_of_notMem {a : Lattice} (γ : latticeGraph.Walk a a)
    (p : Lattice) (h : upperDualSide p ∉ γ.edges) :
    latticeCycleInteriorParity γ p = latticeCycleInteriorParity γ (north p) := by
  classical
  have hz : latticeCycleInteriorParity γ p + latticeCycleInteriorParity γ (north p) = 0 := by
    change latticeWalkRayParity γ p + latticeWalkRayParity γ (north p) = 0
    rw [latticeWalkRayParity, latticeWalkRayParity, ← List.sum_map_add,
      sum_map_edges_congr γ (g := endpointSum (rayRowIndicator p)), sum_endpointSum_walk, add_self_eq_zero]
    intro e he
    have he' : e ≠ upperDualSide p := fun he' => h (he' ▸ he)
    simpa only [he', if_false, add_zero] using rayWeight_north p e (γ.edges_subset_edgeSet he)
  exact (eq_neg_of_add_eq_zero_left hz).trans (ZMod.neg_eq_self_mod_two _)

/-- If the entire edge lies left of the ray's origin, its contribution
is the sum modulo two of its endpoint indicators below the ray. -/
theorem verticalRayWeight_right_of_edge (p : Lattice) (e : Sym2 Lattice)
    (he : e ∈ latticeGraph.edgeSet) (hx : ∀ u ∈ e, u.1 < p.1) :
    verticalRayWeight p e = endpointSum (fun u => if u.2 < p.2 then 1 else 0) e := by
  have hh (u : Lattice) :
      verticalRayWeight p s(u, east u) =
        endpointSum (fun u => if u.2 < p.2 then 1 else 0) s(u, east u) := by
    rw [verticalRayWeight_horizontal, endpointSum_mk]
    exact (add_self_eq_zero _).symm
  have hv (u : Lattice) (hu : u.1 < p.1) :
      verticalRayWeight p s(u, north u) =
        endpointSum (fun u => if u.2 < p.2 then 1 else 0) s(u, north u) := by
    rw [verticalRayWeight_vertical, endpointSum_mk]
    dsimp only [north]
    simp only [hu, true_and]
    by_cases h : u.2 + 1 = p.2
    · have hlt : u.2 < p.2 := by omega
      simp [h, hlt]
    · by_cases hlt : u.2 + 1 < p.2
      · have hu' : u.2 < p.2 := by omega
        simp [h, hlt, hu', add_self_eq_zero]
      · have hu' : ¬ u.2 < p.2 := by omega
        simp [h, hlt, hu']
  induction e using Sym2.inductionOn with
  | hf u v =>
    have ha : ColoringAdjacent u v := he
    have hu := hx u (Sym2.mem_iff.mpr (Or.inl rfl))
    have hw := hx v (Sym2.mem_iff.mpr (Or.inr rfl))
    rcases ha with h | h | h | h
    · rw [h]; exact hh u
    · rw [← h, Sym2.eq_swap]; exact hh v
    · rw [h]; exact hv u hu
    · rw [← h, Sym2.eq_swap]; exact hv v hw

/-- A ray to the left of all the vertices meets no edge of the walk. -/
theorem latticeWalkRayParity_eq_zero_of_left {a b : Lattice} (γ : latticeGraph.Walk a b)
    (p : Lattice) (h : ∀ u ∈ γ.support, p.1 ≤ u.1) : latticeWalkRayParity γ p = 0 := by
  unfold latticeWalkRayParity
  rw [sum_map_edges_congr γ (g := fun _ => 0)]
  · simp
  · intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hu := h u (γ.fst_mem_support_of_mem_edges he)
      simp only [verticalRayWeight, Sym2.lift_mk, not_lt_of_ge hu, false_and, and_false, if_false]

/-- To the right of the walk the ray parity is the parity of the
endpoints below the row of the ray. -/
theorem latticeWalkRayParity_at_right {a b : Lattice} (γ : latticeGraph.Walk a b)
    (p : Lattice) (h : ∀ u ∈ γ.support, u.1 < p.1) :
    latticeWalkRayParity γ p = (if a.2 < p.2 then 1 else 0) + (if b.2 < p.2 then 1 else 0) := by
  unfold latticeWalkRayParity
  rw [sum_map_edges_congr γ (g := endpointSum fun u => if u.2 < p.2 then 1 else 0),
    sum_endpointSum_walk]
  intro e he
  exact verticalRayWeight_right_of_edge p e (γ.edges_subset_edgeSet he)
    (fun x hx => h x (γ.mem_support_of_mem_edges he hx))

/-- At a bottom face outside the trail, the parity of the ray just
above it records the bottom endpoints to its left. -/
theorem latticeWalkRayParity_above_row {a b : Lattice} (p : latticeGraph.Walk a b)
    (hp : p.IsTrail) (x : Lattice) (hlo : ∀ u ∈ p.support, x.2 ≤ u.2)
    (havoid : x ∉ p.support) :
    latticeWalkRayParity p (north x) =
      (if a.1 < x.1 ∧ a.2 = x.2 then 1 else 0) +
        (if b.1 < x.1 ∧ b.2 = x.2 then 1 else 0) := by
  classical
  have hz : latticeWalkRayParity p x = 0 := by
    rw [latticeWalkRayParity, sum_map_edges_congr p (g := fun _ => 0)]
    · simp
    · intro e he
      induction e using Sym2.inductionOn with
      | hf u v =>
        have hu := hlo u (p.fst_mem_support_of_mem_edges he)
        have hv := hlo v (p.snd_mem_support_of_mem_edges he)
        simp only [verticalRayWeight, Sym2.lift_mk]
        apply if_neg
        omega
  have hne : upperDualSide x ∉ p.edges := fun he =>
    havoid (p.mem_support_of_mem_edges he (Sym2.mem_iff.mpr (Or.inr rfl)))
  simpa only [hz, if_neg hne, zero_add, add_zero, rayRowIndicator] using latticeWalkRayParity_north_sum p hp x

/-- At the first row crossed by a path whose lower endpoint is its
only contact with that row, ray parity records the horizontal order
relative to that endpoint. -/
theorem latticeWalkRayParity_at_bottom_of_clipped {a b : Lattice} (p : latticeGraph.Walk a b)
    (hp : p.IsPath) (hab : a.2 < b.2) (hlo : ∀ x ∈ p.support, a.2 ≤ x.2)
    (hcontact : ∀ x ∈ p.support, x.2 = a.2 → x = a) (i : ℤ) :
    latticeWalkRayParity p (i, a.2 + 1) = if a.1 < i then 1 else 0 := by
  cases p with
  | nil => exact (lt_irrefl _ hab).elim
  | @cons _ v _ huv q =>
    have hn : a ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hv : v ∈ (Walk.cons huv q).support := by simp
    have hrel : a.2 < v.2 :=
      lt_of_le_of_ne (hlo v hv) (fun h => huv.ne (hcontact v hv h.symm).symm)
    have he : v = north a := by
      have h : ColoringAdjacent a v := huv
      rcases h with h | h | h | h
      · have he' := congrArg Prod.snd h
        simp only [east] at he'
        omega
      · have he' := congrArg Prod.snd h
        simp only [east] at he'
        omega
      · exact h
      · have he' : v.2 + 1 = a.2 := congrArg Prod.snd h
        omega
    have htail (x : Lattice) (hx : x ∈ q.support) : x.2 ≠ a.2 :=
      fun h => hn (hcontact x (List.mem_cons.mpr (Or.inr hx)) h ▸ hx)
    have hz : (q.edges.map (verticalRayWeight (i, a.2 + 1))).sum = 0 := by
      rw [sum_map_edges_congr q (g := fun _ => 0)]
      · simp
      · intro e he'
        induction e using Sym2.inductionOn with
        | hf x y =>
          have hx := htail x (q.fst_mem_support_of_mem_edges he')
          have hy := htail y (q.snd_mem_support_of_mem_edges he')
          simp only [verticalRayWeight, Sym2.lift_mk]
          apply if_neg
          omega
    rw [latticeWalkRayParity, Walk.edges_cons, List.map_cons, List.sum_cons, hz, add_zero,
      he, verticalRayWeight_vertical]
    simp

private theorem latticeWalkRayParity_at_top_of_reverseClipped {a b : Lattice} (p : latticeGraph.Walk b a)
    (hp : p.IsPath) (hab : a.2 < b.2) (hhi : ∀ x ∈ p.support, x.2 ≤ b.2)
    (hcontact : ∀ x ∈ p.support, x.2 = b.2 → x = b) (i : ℤ) :
    latticeWalkRayParity p (i, b.2) = if b.1 < i then 1 else 0 := by
  cases p with
  | nil => exact (lt_irrefl _ hab).elim
  | @cons _ v _ hbv q =>
    have hn : b ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hv : v ∈ (Walk.cons hbv q).support := by simp
    have hrel : v.2 < b.2 :=
      lt_of_le_of_ne (hhi v hv) (fun h => hbv.ne (hcontact v hv h).symm)
    have he : north v = b := by
      rcases (show ColoringAdjacent b v from hbv) with h | h | h | h
      · have h' := congrArg (fun x : Lattice => x.2) h
        change v.2 = b.2 at h'
        omega
      · have h' := congrArg (fun x : Lattice => x.2) h
        change v.2 = b.2 at h'
        omega
      · have h' : v.2 = b.2 + 1 := congrArg Prod.snd h
        omega
      · exact h
    have hcol := congrArg (fun x : Lattice => x.1) he
    change v.1 = b.1 at hcol
    have hrow : v.2 + 1 = b.2 := congrArg Prod.snd he
    have htail (x : Lattice) (hx : x ∈ q.support) : x.2 ≠ b.2 :=
      fun h => hn (hcontact x (List.mem_cons.mpr (Or.inr hx)) h ▸ hx)
    have hz : (q.edges.map (verticalRayWeight (i, b.2))).sum = 0 := by
      rw [sum_map_edges_congr q (g := fun _ => 0)]
      · simp
      · intro e he'
        induction e using Sym2.inductionOn with
        | hf x y =>
          have hx := htail x (q.fst_mem_support_of_mem_edges he')
          have hy := htail y (q.snd_mem_support_of_mem_edges he')
          simp only [verticalRayWeight, Sym2.lift_mk]
          apply if_neg
          omega
    have hw : verticalRayWeight (i, b.2) s(b, v) = if b.1 < i then 1 else 0 := by
      calc
        verticalRayWeight (i, b.2) s(b, v) = verticalRayWeight (i, b.2) s(v, north v) :=
          congrArg (verticalRayWeight (i, b.2)) (Sym2.eq_swap.trans (congrArg (fun z => s(v, z)) he.symm))
        _ = _ := by rw [verticalRayWeight_vertical, hcol, hrow]; simp
    rw [latticeWalkRayParity, Walk.edges_cons, List.map_cons, List.sum_cons, hz, add_zero, hw]

/-- At its final row a path meeting that row only at the endpoint
has ray parity determined by the order relative to the endpoint. -/
theorem latticeWalkRayParity_at_top_of_clipped {a b : Lattice} (p : latticeGraph.Walk a b)
    (hp : p.IsPath) (hab : a.2 < b.2) (hhi : ∀ x ∈ p.support, x.2 ≤ b.2)
    (hcontact : ∀ x ∈ p.support, x.2 = b.2 → x = b) (i : ℤ) :
    latticeWalkRayParity p (i, b.2) = if b.1 < i then 1 else 0 := by
  rw [← latticeWalkRayParity_reverse]
  exact latticeWalkRayParity_at_top_of_reverseClipped p.reverse hp.reverse hab
    (fun x hx => hhi x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx))
    (fun x hx => hcontact x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx)) i

/-- The primal vertices between the faces of a closed lattice walk,
defined by the parity of the number of edges hit by a ray. -/
def latticeCycleInterior {a : Lattice} (γ : latticeGraph.Walk a a) : Set Lattice :=
  {p | latticeCycleInteriorParity γ p = 1}

/-- If a closed walk is contained in a rectangle of faces, its primal
interior lies strictly above and to the right of the lower edges. -/
theorem latticeCycleInterior_subset_rectangle {a : Lattice} (γ : latticeGraph.Walk a a)
    {l r s t : ℤ} (hγ : ∀ u ∈ γ.support, u ∈ Set.Icc l r ×ˢ Set.Icc s t) :
    latticeCycleInterior γ ⊆ Set.Ioc l r ×ˢ Set.Ioc s t := by
  intro p hp
  change latticeCycleInteriorParity γ p = 1 at hp
  have hx : p.1 ≤ r := by
    by_contra! hr
    have hz : latticeCycleInteriorParity γ p = 0 := by
      unfold latticeCycleInteriorParity latticeWalkRayParity
      rw [sum_map_edges_congr γ (g := endpointSum fun u => if u.2 < p.2 then 1 else 0),
        sum_endpointSum_walk, add_self_eq_zero]
      intro e he
      apply verticalRayWeight_right_of_edge p e (γ.edges_subset_edgeSet he)
      intro u hu
      exact ((hγ u (γ.mem_support_of_mem_edges he hu)).1.2).trans_lt hr
    exact zero_ne_one (hz.symm.trans hp)
  have hy : l < p.1 ∧ s < p.2 ∧ p.2 ≤ t := by
    by_contra h
    have hz : latticeCycleInteriorParity γ p = 0 := by
      unfold latticeCycleInteriorParity latticeWalkRayParity
      rw [sum_map_edges_congr γ (g := fun _ => 0)]
      · simp
      · intro e he
        induction e using Sym2.inductionOn with
        | hf u v =>
          obtain ⟨⟨hu, _⟩, ⟨hus, hut⟩⟩ := hγ u (γ.fst_mem_support_of_mem_edges he)
          obtain ⟨⟨_, _⟩, ⟨hvs, hvt⟩⟩ := hγ v (γ.snd_mem_support_of_mem_edges he)
          simp only [verticalRayWeight, Sym2.lift_mk]
          apply if_neg
          omega
    exact zero_ne_one (hz.symm.trans hp)
  exact ⟨⟨hy.1, hx⟩, hy.2⟩

/-- The ray-parity interior of a closed lattice walk is finite. -/
theorem latticeCycleInterior_finite {a : Lattice} (γ : latticeGraph.Walk a a) :
    (latticeCycleInterior γ).Finite := by
  let N := ∑ u ∈ γ.support.toFinset, (u.1.natAbs + u.2.natAbs)
  have hbox (u : Lattice) (hu : u ∈ γ.support) :
      u ∈ Set.Icc (-(N : ℤ)) N ×ˢ Set.Icc (-(N : ℤ)) N := by
    have hb : u.1.natAbs + u.2.natAbs ≤ N :=
      Finset.single_le_sum (f := fun u : Lattice => u.1.natAbs + u.2.natAbs)
        (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hu)
    have hu₁ : |u.1| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast (show u.1.natAbs ≤ N by omega)
    have hu₂ : |u.2| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast (show u.2.natAbs ≤ N by omega)
    exact ⟨abs_le.mp hu₁, abs_le.mp hu₂⟩
  exact ((Set.finite_Ioc (-(N : ℤ)) N).prod (Set.finite_Ioc (-(N : ℤ)) N)).subset
    (latticeCycleInterior_subset_rectangle γ hbox)

private theorem zmod_two_add_eq_one_iff (a b : ZMod 2) :
    a + b = 1 ↔ (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1) := by
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := by
    have hx := ZMod.val_lt x
    have hcast := ZMod.natCast_zmod_val x
    have hx' : x.val = 0 ∨ x.val = 1 := by omega
    rcases hx' with hx₀ | hx₁
    · exact Or.inl (by simpa [hx₀] using hcast.symm)
    · exact Or.inr (by simpa [hx₁] using hcast.symm)
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [add_self_eq_zero]

/-- The exposed vertical sides of the interior are exactly the vertical
edges of the closed trail. -/
theorem latticeCycleInterior_rightSide_iff {a : Lattice} (γ : latticeGraph.Walk a a)
    (hγ : γ.IsTrail) (p : Lattice) :
    ((p ∈ latticeCycleInterior γ ∧ east p ∉ latticeCycleInterior γ) ∨
      (p ∉ latticeCycleInterior γ ∧ east p ∈ latticeCycleInterior γ)) ↔
      rightDualSide p ∈ γ.edges := by
  classical
  unfold latticeCycleInterior
  simp only [Set.mem_ofPred_eq, ← zmod_two_add_eq_one_iff, latticeCycleInteriorParity_east γ hγ]
  split_ifs <;> simp_all

/-- The exposed horizontal sides of the interior are exactly the
horizontal edges of the closed trail. -/
theorem latticeCycleInterior_upperSide_iff {a : Lattice} (γ : latticeGraph.Walk a a)
    (hγ : γ.IsTrail) (p : Lattice) :
    ((p ∈ latticeCycleInterior γ ∧ north p ∉ latticeCycleInterior γ) ∨
      (p ∉ latticeCycleInterior γ ∧ north p ∈ latticeCycleInterior γ)) ↔
      upperDualSide p ∈ γ.edges := by
  classical
  unfold latticeCycleInterior
  simp only [Set.mem_ofPred_eq, ← zmod_two_add_eq_one_iff, latticeCycleInteriorParity_north γ hγ]
  split_ifs <;> simp_all

/-- A finite set of primal vertices is determined by its vertical
exposed sides. Membership is propagated along each row from the left. -/
theorem eq_of_finite_rightDualSides {V W : Set Lattice} (hV : V.Finite) (hW : W.Finite)
    (h : ∀ p, ((p ∈ V ∧ east p ∉ V) ∨ (p ∉ V ∧ east p ∈ V)) ↔
      ((p ∈ W ∧ east p ∉ W) ∨ (p ∉ W ∧ east p ∈ W))) : V = W := by
  obtain ⟨L, hL⟩ := ((hV.union hW).image Prod.fst).bddBelow
  ext p
  let l := min (L - 1) p.1
  have hleft : (l, p.2) ∉ V ∪ W := by
    intro hm
    have hle : L ≤ l := hL ⟨(l, p.2), hm, rfl⟩
    have hlt : l ≤ L - 1 := min_le_left _ _
    omega
  have hstep (q : Lattice) (hq : q ∈ V ↔ q ∈ W) : east q ∈ V ↔ east q ∈ W := by
    have he := h q
    tauto
  have hrow (j : ℕ) : (l + (j : ℤ), p.2) ∈ V ↔ (l + (j : ℤ), p.2) ∈ W := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact iff_of_false (fun h => hleft (Or.inl h)) (fun h => hleft (Or.inr h))
    | succ j ih =>
      simpa only [east, Nat.cast_succ, add_assoc] using hstep (l + (j : ℤ), p.2) ih
  have hz : ((p.1 - l).toNat : ℤ) = p.1 - l := Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_right _ _))
  have hh := hrow (p.1 - l).toNat
  rw [hz, show l + (p.1 - l) = p.1 by omega] at hh
  exact hh

end SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

open SquareIce.DCKMOQuadParity

private abbrev ambientCellSides (p : Lattice) : Finset (Sym2 Lattice) :=
  {s((p.1 - 1, p.2 - 1), (p.1, p.2 - 1)), s((p.1, p.2 - 1), p),
    s(p, (p.1 - 1, p.2)), s((p.1 - 1, p.2), (p.1 - 1, p.2 - 1))}

private theorem image_generatedFaceCell_edges (V : Set Lattice) (p : V) :
    ((generatedFaceCell V p).2.edges.toFinset.image (Sym2.map Subtype.val)) =
      ambientCellSides p.1 := by
  classical
  simp only [generatedFaceCell, Walk.edges_cons, Walk.edges_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.image_insert, Sym2.map_mk, Finset.insert_empty]
  rfl

/-- Forget the subtype of a domain face when comparing its boundary
edges to an ambient lattice path. -/
noncomputable def ambientGeneratedFaceBoundaryEdges (V : Set Lattice) [Fintype V] :
    Finset (Sym2 Lattice) :=
  (generatedFaceBoundaryEdges V).image (Sym2.map Subtype.val)

private theorem mem_ambientGeneratedFaceBoundaryEdges {V : Set Lattice} [Fintype V]
    (e : Sym2 Lattice) : e ∈ ambientGeneratedFaceBoundaryEdges V ↔
      (Finset.univ.filter fun p : V => e ∈ ambientCellSides p.1).card = 1 := by
  classical
  let i := Sym2.map (Subtype.val : generatedFaceDomain V → Lattice)
  have hi : Function.Injective i := Sym2.map.injective Subtype.val_injective
  have hmem (p : V) (f : Sym2 (generatedFaceDomain V)) :
      f ∈ (generatedFaceCell V p).2.edges.toFinset ↔ i f ∈ ambientCellSides p.1 := by
    rw [← image_generatedFaceCell_edges V p]
    constructor
    · exact fun h => Finset.mem_image.mpr ⟨f, h, rfl⟩
    · intro h
      obtain ⟨f', hf', he⟩ := Finset.mem_image.mp h
      exact hi he ▸ hf'
  have hfilter (f : Sym2 (generatedFaceDomain V)) :
      (Finset.univ.filter fun p : V => f ∈ (generatedFaceCell V p).2.edges.toFinset) =
        (Finset.univ.filter fun p : V => i f ∈ ambientCellSides p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem p f
  unfold ambientGeneratedFaceBoundaryEdges
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    rw [← hfilter f]
    exact (Finset.mem_filter.mp hf).2
  · intro he
    have hn : (Finset.univ.filter fun p : V => e ∈ ambientCellSides p.1).Nonempty :=
      Finset.card_pos.mp (by rw [he]; decide)
    obtain ⟨p, hp⟩ := hn
    have hp' := (Finset.mem_filter.mp hp).2
    rw [← image_generatedFaceCell_edges V p] at hp'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp'
    apply Finset.mem_image.mpr
    refine ⟨f, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hf⟩
    · rwa [hfilter f]

private theorem card_subtype_pair_eq_one {V : Set Lattice} [Fintype V]
    (x y : Lattice) (hne : x ≠ y) :
    (Finset.univ.filter fun p : V => p.1 = x ∨ p.1 = y).card = 1 ↔
      ((x ∈ V ∧ y ∉ V) ∨ (x ∉ V ∧ y ∈ V)) := by
  classical
  rw [Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp | hp, huniq⟩
    · exact Or.inl ⟨hp ▸ p.2, fun hy => hne (hp.symm.trans
        (congrArg Subtype.val (huniq ⟨y, hy⟩ (Or.inr rfl))).symm)⟩
    · exact Or.inr ⟨fun hx => hne ((congrArg Subtype.val (huniq ⟨x, hx⟩ (Or.inl rfl))).trans hp),
        hp ▸ p.2⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · refine ⟨⟨x, hx⟩, Or.inl rfl, fun p hp => Subtype.ext ?_⟩
      exact hp.resolve_right (fun h => hy (h ▸ p.2))
    · refine ⟨⟨y, hy⟩, Or.inr rfl, fun p hp => Subtype.ext ?_⟩
      exact hp.resolve_left (fun h => hx (h ▸ p.2))

/-- A vertical side is exposed precisely when one incident primal
cell is in the domain. -/
theorem ambient_boundary_rightSide_iff {V : Set Lattice} [Fintype V] (p : Lattice) :
    rightDualSide p ∈ ambientGeneratedFaceBoundaryEdges V ↔
      ((p ∈ V ∧ east p ∉ V) ∨ (p ∉ V ∧ east p ∈ V)) := by
  have he (q : V) : rightDualSide p ∈ ambientCellSides q.1 ↔ q.1 = p ∨ q.1 = east p := by
    simp only [ambientCellSides, rightDualSide, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff, east, Prod.ext_iff]
    omega
  rw [mem_ambientGeneratedFaceBoundaryEdges]
  simp only [he]
  exact card_subtype_pair_eq_one p (east p) (by intro h; have h' := congrArg Prod.fst h; simp [east] at h')

/-- A horizontal side is exposed precisely when one incident primal
cell is in the domain. -/
theorem ambient_boundary_upperSide_iff {V : Set Lattice} [Fintype V] (p : Lattice) :
    upperDualSide p ∈ ambientGeneratedFaceBoundaryEdges V ↔
      ((p ∈ V ∧ north p ∉ V) ∨ (p ∉ V ∧ north p ∈ V)) := by
  have he (q : V) : upperDualSide p ∈ ambientCellSides q.1 ↔ q.1 = p ∨ q.1 = north p := by
    simp only [ambientCellSides, upperDualSide, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff, north, Prod.ext_iff]
    omega
  rw [mem_ambientGeneratedFaceBoundaryEdges]
  simp only [he]
  exact card_subtype_pair_eq_one p (north p) (by intro h; have h' := congrArg Prod.snd h; simp [north] at h')

/-- Every exposed side is an edge of the ambient lattice graph. -/
theorem ambient_boundary_subset_edgeSet {V : Set Lattice} [Fintype V]
    {e : Sym2 Lattice} (he : e ∈ ambientGeneratedFaceBoundaryEdges V) :
    e ∈ latticeGraph.edgeSet := by
  classical
  obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp he
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hf).1
  let i : generatedFaceGraph V →g latticeGraph := ⟨Subtype.val, fun h => h.1⟩
  rw [← heq]
  exact i.map_mem_edgeSet ((generatedFaceCell V p).2.edges_subset_edgeSet (List.mem_toFinset.mp hp))

/-- The finitely many primal cells defined by the ray parity of a closed
trail have exactly that trail as their ambient boundary edges. -/
theorem ambientGeneratedFaceBoundaryEdges_latticeCycleInterior {a : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsTrail) [Fintype (latticeCycleInterior γ)] :
    ambientGeneratedFaceBoundaryEdges (latticeCycleInterior γ) = γ.edges.toFinset := by
  classical
  let V := latticeCycleInterior γ
  change ambientGeneratedFaceBoundaryEdges V = γ.edges.toFinset
  have he (p : Lattice) : rightDualSide p ∈ ambientGeneratedFaceBoundaryEdges V ↔ rightDualSide p ∈ γ.edges :=
    (ambient_boundary_rightSide_iff p).trans (latticeCycleInterior_rightSide_iff γ hγ p)
  have hn (p : Lattice) : upperDualSide p ∈ ambientGeneratedFaceBoundaryEdges V ↔ upperDualSide p ∈ γ.edges :=
    (ambient_boundary_upperSide_iff p).trans (latticeCycleInterior_upperSide_iff γ hγ p)
  have heast (p : Lattice) : upperDualSide (east p) = s(p, east p) := by
    simp [upperDualSide, east]
  have hnorth (p : Lattice) : rightDualSide (north p) = s(p, north p) := by
    simp [rightDualSide, north]
  ext e
  rw [List.mem_toFinset]
  by_cases h : e ∈ latticeGraph.edgeSet
  · induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : ColoringAdjacent u v := h
      rcases huv with huv | huv | huv | huv
      · rw [huv, ← heast]; exact hn _
      · rw [← huv, Sym2.eq_swap, ← heast]; exact hn _
      · rw [huv, ← hnorth]; exact he _
      · rw [← huv, Sym2.eq_swap, ← hnorth]; exact he _
  · exact iff_of_false (fun he' => h (ambient_boundary_subset_edgeSet he'))
      (fun he' => h (γ.edges_subset_edgeSet he'))

/-- The generated face set of the cells enclosed by a walk stays in
any lattice rectangle containing the walk. -/
theorem generatedFaceDomain_latticeCycleInterior_subset_rectangle {a : Lattice}
    (γ : latticeGraph.Walk a a) {l r s t : ℤ}
    (hγ : ∀ u ∈ γ.support, u ∈ Set.Icc l r ×ˢ Set.Icc s t) :
    generatedFaceDomain (latticeCycleInterior γ) ⊆ Set.Icc l r ×ˢ Set.Icc s t := by
  rintro x ⟨p, hp, hpV⟩
  obtain ⟨⟨hl, hr⟩, ⟨hs, ht⟩⟩ := latticeCycleInterior_subset_rectangle γ hγ hpV
  simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff, east, north, Prod.ext_iff] at hp
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The inclusion of the generated graph into the ambient lattice. -/
def generatedFaceGraphInclusion (V : Set Lattice) : generatedFaceGraph V →g latticeGraph :=
  ⟨Subtype.val, fun h => h.1⟩

theorem mem_generatedFaceDomain_of_ambient_boundary {V : Set Lattice} [Fintype V]
    {e : Sym2 Lattice} (he : e ∈ ambientGeneratedFaceBoundaryEdges V) {x : Lattice}
    (hx : x ∈ e) : x ∈ generatedFaceDomain V := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
  exact y.2

/-- A boundary walk lifts to the generated graph with the same ordered
vertices and edges. -/
theorem exists_lift_generatedFaceBoundaryWalk {V : Set Lattice} [Fintype V]
    {a b : Lattice} (p : latticeGraph.Walk a b)
    (hS : ∀ x ∈ p.support, x ∈ generatedFaceDomain V)
    (hE : ∀ e ∈ p.edges, e ∈ ambientGeneratedFaceBoundaryEdges V) :
    ∃ q : (generatedFaceGraph V).Walk ⟨a, hS a p.start_mem_support⟩ ⟨b, hS b p.end_mem_support⟩,
      q.map (generatedFaceGraphInclusion V) = p := by
  classical
  let D := generatedFaceDomain V
  let pD := p.induce D hS
  have hme : pD.edges.map (Sym2.map Subtype.val) = p.edges := by
    exact (Walk.edges_map (Embedding.induce D).toHom pD).symm.trans
      (congrArg Walk.edges (Walk.map_induce p hS))
  have hside (f : Sym2 D) (hf : f ∈ pD.edges) : f ∈ (generatedFaceGraph V).edgeSet := by
    have hf' : Sym2.map Subtype.val f ∈ p.edges := by
      rw [← hme]
      exact List.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hgf⟩ := Finset.mem_image.mp (hE _ hf')
    have hgf' : g = f := Sym2.map.injective Subtype.val_injective hgf
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hg).1
    exact hgf' ▸ (generatedFaceCell V v).2.edges_subset_edgeSet (List.mem_toFinset.mp hv)
  refine ⟨pD.transfer _ hside, Walk.edges_injective ?_⟩
  rw [Walk.edges_map, Walk.edges_transfer]
  exact hme

/-- A walk which projects to an ambient boundary trail has exactly
the generated boundary edges. -/
theorem edges_toFinset_eq_generatedFaceBoundaryEdges_of_map {V : Set Lattice} [Fintype V]
    {a b : generatedFaceDomain V} (p : (generatedFaceGraph V).Walk a b)
    (he : (p.map (generatedFaceGraphInclusion V)).edges.toFinset = ambientGeneratedFaceBoundaryEdges V) :
    p.edges.toFinset = generatedFaceBoundaryEdges V := by
  classical
  apply Finset.image_injective (Sym2.map.injective Subtype.val_injective)
  have hL : p.edges.toFinset.image (Sym2.map Subtype.val) =
      (p.map (generatedFaceGraphInclusion V)).edges.toFinset := by
    ext e
    simp only [Walk.edges_map, Finset.mem_image, List.mem_toFinset, List.mem_map]
    rfl
  exact hL.trans he

/-- A simple ambient lattice cycle lifts to the exact boundary cycle
on the generated graph of its primal interior. The lifted walk retains
the ordered boundary vertices. -/
theorem exists_generatedFaceBoundaryCycle {a : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle) [Fintype (latticeCycleInterior γ)] :
    let V := latticeCycleInterior γ
    let D := generatedFaceDomain V
    ∃ (b : D) (p : (generatedFaceGraph V).Walk b b), b.1 = a ∧
      p.IsCycle ∧ p.edges.toFinset = generatedFaceBoundaryEdges V ∧
      p.support.map Subtype.val = γ.support := by
  classical
  intro V D
  have hboundary : ambientGeneratedFaceBoundaryEdges V = γ.edges.toFinset :=
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail
  have he (e : Sym2 Lattice) (he : e ∈ γ.edges) : e ∈ ambientGeneratedFaceBoundaryEdges V := by
    rw [hboundary]
    exact List.mem_toFinset.mpr he
  have hD (u : Lattice) (hu : u ∈ γ.support) : u ∈ D := by
    obtain ⟨e, he', hue⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp hu
    exact mem_generatedFaceDomain_of_ambient_boundary (he _ he') hue
  obtain ⟨p, hmap⟩ := exists_lift_generatedFaceBoundaryWalk γ hD he
  refine ⟨⟨a, hD a γ.start_mem_support⟩, p, rfl, Walk.IsCycle.of_map (hmap.symm ▸ hγ), ?_, ?_⟩
  · exact edges_toFinset_eq_generatedFaceBoundaryEdges_of_map p
      ((congrArg (fun w : latticeGraph.Walk a a => w.edges.toFinset) hmap).trans hboundary.symm)
  · have h := congrArg Walk.support hmap
    rwa [Walk.support_map] at h

end SquareIce.RaySpinka.DCKMOBoundaryPushing
