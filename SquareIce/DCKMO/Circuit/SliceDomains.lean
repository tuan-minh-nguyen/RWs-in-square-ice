import SquareIce.DCKMO.Strip.Between
import SquareIce.DCKMO.Geometry.BoundaryCycle
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Cutting a cycle interior by a rectangle

We construct the simple boundary of each connected component of a
clipped domain in DCKMO §4.2. Every exposed side either belongs to the
original circuit or lies on the clipping rectangle.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- Every nonempty component of the intersection of a cycle interior
with a rectangle is itself the interior of a simple cycle. -/
theorem exists_clipped_component_cycle {a : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle) (l r s t : ℤ)
    (c : (latticeGraph.induce (latticeCycleInterior γ ∩ rectangularPrimalCells l r s t)).ConnectedComponent) :
    ∃ (b : Lattice) (δ : latticeGraph.Walk b b), δ.IsCycle ∧
      latticeCycleInterior δ = Subtype.val '' c.supp ∧
      ∀ e ∈ δ.edges, e ∈ γ.edges ∨ e ∈ ambientGeneratedFaceBoundaryEdges (rectangularPrimalCells l r s t) := by
  classical
  let V := latticeCycleInterior γ
  let T := rectangularPrimalCells l r s t
  let W : Set Lattice := Subtype.val '' c.supp
  have hWV : W ⊆ V ∩ T := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  let _ : Fintype V := (latticeCycleInterior_finite γ).fintype
  let _ : Fintype (V ∩ T : Set Lattice) := ((latticeCycleInterior_finite γ).inter_of_left T).fintype
  let _ : Fintype W := (((latticeCycleInterior_finite γ).inter_of_left T).subset hWV).fintype
  have hclosed (x : Lattice) (hx : x ∈ W) (y : Lattice) (hy : y ∈ V ∩ T) (hxy : latticeGraph.Adj x y) :
      y ∈ W := by
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨⟨y, hy⟩, c.mem_supp_of_adj_mem_supp hu hxy, rfl⟩
  let f : c.toSimpleGraph →g latticeGraph.induce W :=
    ⟨fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, fun h => h⟩
  have hWconn : (latticeGraph.induce W).Preconnected := by
    apply c.connected_toSimpleGraph.preconnected.map f
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨x, hx⟩ := c.nonempty_supp
  have hxW : x.1 ∈ W := ⟨x, hx, rfl⟩
  obtain ⟨b, δ, hδ, hxδ, hδE⟩ := exists_boundary_cycle hxW
  let B := latticeCycleInterior δ
  let _ : Fintype B := (latticeCycleInterior_finite δ).fintype
  have hδsub : δ.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges W :=
    fun _ he => hδE _ (List.mem_toFinset.mp he)
  have hBW : ambientGeneratedFaceBoundaryEdges B ⊆ ambientGeneratedFaceBoundaryEdges W := by
    rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior δ hδ.isTrail]
    exact hδsub
  have hBV : B ⊆ V := latticeCycleInterior_subset_of_edges_subset_boundary γ hγ δ hδ
    (hWV.trans Set.inter_subset_left) hδsub
  have hBT : B ⊆ T := by
    apply latticeCycleInterior_subset_rectangle
    intro z hz
    obtain ⟨e, he, hze⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hδ.not_nil).mp hz
    obtain ⟨v, hv, hvW⟩ := mem_generatedFaceDomain_of_ambient_boundary (hδE e he) hze
    obtain ⟨⟨hv₁, hv₂⟩, hv₃, hv₄⟩ := (hWV hvW).2
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff, east, north, Prod.ext_iff] at hv
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hBc : (latticeGraph.induce B).Preconnected := latticeCycleInterior_preconnected δ hδ
  have hWB : W ⊆ B :=
    subset_of_preconnected_of_ambient_boundary_subset Subset.rfl hWconn ⟨x.1, hxW, hxδ⟩ hBW
  have hBW' : B ⊆ W := by
    intro y hy
    let j : latticeGraph.induce B →g latticeGraph.induce (V ∩ T) :=
      ⟨Set.inclusion (fun z hz => ⟨hBV hz, hBT hz⟩), fun h => h⟩
    have hreach := (hBc ⟨x.1, hxδ⟩ ⟨y, hy⟩).map j
    have he := ConnectedComponent.sound hreach
    have hx' : (latticeGraph.induce (V ∩ T)).connectedComponentMk x = c := hx
    exact ⟨j ⟨y, hy⟩, he.symm.trans hx', rfl⟩
  have hWV' := ambientGeneratedFaceBoundaryEdges_subset_of_closedWithin hWV hclosed
  have hγE : ambientGeneratedFaceBoundaryEdges V = γ.edges.toFinset :=
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail
  refine ⟨b, δ, hδ, Set.Subset.antisymm hBW' hWB, fun e he => ?_⟩
  have he' := ambientGeneratedFaceBoundaryEdges_inter_subset (hWV' (hδE e he))
  simpa only [Finset.mem_union, hγE, List.mem_toFinset] using he'

private theorem exists_row_interval_between_changes (L R : ℤ) (hLR : L ≤ R)
    (p q : ℤ → ZMod 2) (hpL : p L = 0) (hqL : q L = 0) (hpR : p R = 1) (hqR : q R = 1)
    (hstep : ∀ x, p x ≠ p (x + 1) → q x = q (x + 1)) :
    ∃ l r : ℤ, l < r ∧ (∀ x ∈ Ioc l r, p x + q x = 1) ∧
      ((p l ≠ p (l + 1) ∧ q r ≠ q (r + 1)) ∨ (q l ≠ q (l + 1) ∧ p r ≠ p (r + 1))) := by
  classical
  let U := (Finset.Icc L R).filter fun x => p x = 1 ∧ q x = 1
  have hU : U.Nonempty := ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩, hpR, hqR⟩⟩
  let u := U.min' hU
  obtain ⟨hu, hpu, hqu⟩ := Finset.mem_filter.mp (Finset.min'_mem U hU)
  obtain ⟨huL, huR⟩ := Finset.mem_Icc.mp hu
  have hLu : L < u := by
    refine lt_of_le_of_ne huL (fun h => ?_)
    exact zero_ne_one (hpL.symm.trans (h ▸ hpu))
  let A := (Finset.Icc L (u - 1)).filter fun x => p x = 0 ∧ q x = 0
  have hA : A.Nonempty := ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hpL, hqL⟩⟩
  let l := A.max' hA
  let r := u - 1
  obtain ⟨hl, hpl, hql⟩ := Finset.mem_filter.mp (Finset.max'_mem A hA)
  obtain ⟨hlL, hlr⟩ := Finset.mem_Icc.mp hl
  have hlr' : l < r := by
    refine lt_of_le_of_ne hlr (fun h => ?_)
    have hlu : l + 1 = u := by dsimp [r] at h; omega
    have hpne : p l ≠ p (l + 1) := by rw [hpl, hlu, hpu]; exact zero_ne_one
    exact zero_ne_one (hql.symm.trans ((hstep l hpne).trans (hlu ▸ hqu)))
  have hsum (x : ℤ) (hx : x ∈ Ioc l r) : p x + q x = 1 := by
    have hzero : ¬ (p x = 0 ∧ q x = 0) := by
      intro h
      exact (not_le_of_gt hx.1) (Finset.le_max' A x (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hlL.trans hx.1.le, hx.2⟩, h⟩))
    have hone : ¬ (p x = 1 ∧ q x = 1) := by
      intro h
      have hm : x ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hlL.trans hx.1.le, hx.2.trans (by dsimp [r]; omega)⟩, h⟩
      have hux : u ≤ x := Finset.min'_le U x hm
      have hxu : x ≤ u - 1 := hx.2
      omega
    have hpair : ∀ a b : ZMod 2, ¬ (a = 0 ∧ b = 0) → ¬ (a = 1 ∧ b = 1) → a + b = 1 := by decide
    exact hpair _ _ hzero hone
  have hconst (i : ℕ) (hi : l + 1 + i ≤ r) : p (l + 1 + i) = p (l + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hib : l + 1 + (i : ℤ) ≤ r := by omega
      have he : p (l + 1 + i) = p (l + 1 + i + 1) := by
        by_contra hne
        have hq := hstep _ hne
        have hz := hsum (l + 1 + (i : ℤ)) ⟨by omega, hib⟩
        have ho := hsum (l + 1 + (i : ℤ) + 1) ⟨by omega, by omega⟩
        rw [hq, ← ho] at hz
        exact hne (add_right_cancel hz)
      rw [Nat.cast_succ, ← add_assoc, ← he]
      exact ih hib
  have hpr : p r = p (l + 1) := by
    have he : l + 1 + ((r - (l + 1)).toNat : ℤ) = r := by omega
    simpa only [he] using hconst ((r - (l + 1)).toNat) (by rw [he])
  have hqu' : q (r + 1) = 1 := by simpa [r] using hqu
  have hpu' : p (r + 1) = 1 := by simpa [r] using hpu
  have hpair : ∀ a b : ZMod 2, a + b = 1 → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by decide
  rcases hpair _ _ (hsum r ⟨hlr', le_rfl⟩) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨l, r, hlr', hsum, Or.inl
      ⟨by rw [hpl, ← hpr, h₁]; exact zero_ne_one, by rw [h₂, hqu']; exact zero_ne_one⟩⟩
  · have hq₁ : q (l + 1) = 1 := by
      simpa only [← hpr, h₁, zero_add] using hsum (l + 1) ⟨by omega, by omega⟩
    exact ⟨l, r, hlr', hsum, Or.inr
      ⟨by rw [hql, hq₁]; exact zero_ne_one, by rw [h₁, hpu']; exact zero_ne_one⟩⟩

/-- Each row between two disjoint strip crossings has an interval of
primal cells joining the two sides. The exposed vertical sides of the
interval belong to different crossings. -/
theorem exists_stripBetweenCycle_row_interval {a b c d : Lattice} {L R y : ℤ}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hp : p.IsTrail) (hq : q.IsTrail)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hy₀ : a.2 < y) (hy₁ : y ≤ b.2)
    (hP : ∀ x ∈ p.support, x.1 ∈ Icc L R) (hQ : ∀ x ∈ q.support, x.1 ∈ Icc L R)
    (hdisj : ∀ x ∈ p.support, x ∉ q.support) :
    ∃ l r : ℤ, l < r ∧
      (∀ x ∈ Ioc l r, (x, y) ∈ latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb)) ∧
      ((rightDualSide (l, y) ∈ p.edges ∧ rightDualSide (r, y) ∈ q.edges) ∨
        (rightDualSide (l, y) ∈ q.edges ∧ rightDualSide (r, y) ∈ p.edges)) := by
  classical
  let P (x : ℤ) := latticeWalkRayParity p (x, y)
  let Q (x : ℤ) := latticeWalkRayParity q (x, y)
  have hPL : P L = 0 := latticeWalkRayParity_eq_zero_of_left p _ (fun x hx => (hP x hx).1)
  have hQL : Q L = 0 := latticeWalkRayParity_eq_zero_of_left q _ (fun x hx => (hQ x hx).1)
  have hPR : P (R + 1) = 1 := by
    change latticeWalkRayParity p (R + 1, y) = 1
    rw [latticeWalkRayParity_at_right p _ (fun x hx => (hP x hx).2.trans_lt (by omega))]
    change (if a.2 < y then _ else _) + (if b.2 < y then _ else _) = _
    simp only [hy₀, not_lt_of_ge hy₁, if_true, if_false, add_zero]
  have hQR : Q (R + 1) = 1 := by
    change latticeWalkRayParity q (R + 1, y) = 1
    rw [latticeWalkRayParity_at_right q _ (fun x hx => (hQ x hx).2.trans_lt (by omega))]
    change (if c.2 < y then _ else _) + (if d.2 < y then _ else _) = _
    simp only [← ha, ← hb, hy₀, not_lt_of_ge hy₁, if_true, if_false, add_zero]
  have hbit (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b; decide
  have hflipP (x : ℤ) : P x ≠ P (x + 1) ↔ rightDualSide (x, y) ∈ p.edges := by
    rw [ne_eq, hbit]
    change latticeWalkRayParity p (x, y) + latticeWalkRayParity p (east (x, y)) ≠ 0 ↔ _
    rw [latticeWalkRayParity_east p hp]
    by_cases he : rightDualSide (x, y) ∈ p.edges <;> simp [he]
  have hflipQ (x : ℤ) : Q x ≠ Q (x + 1) ↔ rightDualSide (x, y) ∈ q.edges := by
    rw [ne_eq, hbit]
    change latticeWalkRayParity q (x, y) + latticeWalkRayParity q (east (x, y)) ≠ 0 ↔ _
    rw [latticeWalkRayParity_east q hq]
    by_cases he : rightDualSide (x, y) ∈ q.edges <;> simp [he]
  have hstep (x : ℤ) (hp' : P x ≠ P (x + 1)) : Q x = Q (x + 1) := by
    by_contra hq'
    have hp₁ := p.snd_mem_support_of_mem_edges ((hflipP x).mp hp')
    have hq₁ := q.snd_mem_support_of_mem_edges ((hflipQ x).mp hq')
    exact hdisj (x, y) hp₁ hq₁
  have hLR : L ≤ R + 1 := (hP a p.start_mem_support).1.trans ((hP a p.start_mem_support).2.trans (by omega))
  obtain ⟨l, r, hlr, hsum, hends⟩ :=
    exists_row_interval_between_changes L (R + 1) hLR P Q hPL hQL hPR hQR hstep
  refine ⟨l, r, hlr, fun x hx => ?_, ?_⟩
  · change latticeCycleInteriorParity (stripBetweenCycle p q hac hbd ha hb) (x, y) = 1
    rw [stripBetweenCycle_rayParity]
    exact hsum x hx
  · simpa only [hflipP, hflipQ] using hends

private theorem exists_row_cut_walk (l r y : ℤ) :
    ∃ p : latticeGraph.Walk (l, y) (r, y),
      (∀ x ∈ p.support, x.2 = y) ∧
      ∀ e ∈ p.edges, ∃ x : ℤ, x ∈ Ioc (min l r) (max l r) ∧ e = upperDualSide (x, y) := by
  by_cases h : l ≤ r
  · let p := stripRowPath (a := (l, y)) (b := (r, y)) h rfl
    refine ⟨p, fun z hz => ((mem_stripRowPath_support (a := (l, y)) (b := (r, y)) h rfl z).mp hz).2, ?_⟩
    intro e he
    obtain ⟨i, hi₀, hi₁, rfl⟩ := (mem_stripRowPath_edges (a := (l, y)) (b := (r, y)) h rfl e).mp he
    refine ⟨i + 1, ⟨by rw [min_eq_left h]; omega, by rw [max_eq_right h]; omega⟩, ?_⟩
    simp [upperDualSide]
  · have hr : r ≤ l := le_of_not_ge h
    have hp (z : Lattice) (hz : z ∈ (stripRowPath (a := (r, y)) (b := (l, y)) hr rfl).reverse.support) : z.2 = y := by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact ((mem_stripRowPath_support (a := (r, y)) (b := (l, y)) hr rfl z).mp hz).2
    refine ⟨(stripRowPath (a := (r, y)) (b := (l, y)) hr rfl).reverse, hp, ?_⟩
    intro e he
    rw [Walk.edges_reverse, List.mem_reverse] at he
    obtain ⟨i, hi₀, hi₁, rfl⟩ := (mem_stripRowPath_edges (a := (r, y)) (b := (l, y)) hr rfl e).mp he
    refine ⟨i + 1, ⟨by rw [min_eq_right hr]; omega, by rw [max_eq_left hr]; omega⟩, ?_⟩
    simp [upperDualSide]

/-- A row interval joining the two sides of the strip is a separator.
The cut is allowed to go from either side to the other. -/
theorem stripBetweenCycle_walk_meets_row_cut {a b c d : Lattice} {l r y : ℤ}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hp : p.IsPath) (hq : q.IsPath)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hγ : (stripBetweenCycle p q hac hbd ha hb).IsCycle)
    (hp₀ : ∀ x ∈ p.support, a.2 ≤ x.2) (hq₀ : ∀ x ∈ q.support, c.2 ≤ x.2)
    (hpA : ∀ x ∈ p.support, x.2 = a.2 → x = a) (hqA : ∀ x ∈ q.support, x.2 = c.2 → x = c)
    (hpB : ∀ x ∈ p.support, x.2 = b.2 → x = b) (hqB : ∀ x ∈ q.support, x.2 = d.2 → x = d)
    (hy₀ : a.2 + 1 < y) (hy₁ : y ≤ b.2)
    (hl : rightDualSide (l, y) ∈ p.edges) (hr : rightDualSide (r, y) ∈ q.edges) :
    let V := latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb)
    ∀ {u v : V}, u.1.2 = a.2 + 1 → v.1.2 = b.2 → ∀ w : (latticeGraph.induce V).Walk u v,
      ∃ x ∈ w.support, x.1.2 = y ∧ x.1.1 ∈ Ioc (min l r) (max l r) := by
  classical
  let γ := stripBetweenCycle p q hac hbd ha hb
  intro V u v hu hv w
  have hl' : (l, y - 1) ∈ p.support := p.fst_mem_support_of_mem_edges hl
  have hr' : (r, y - 1) ∈ q.support := q.fst_mem_support_of_mem_edges hr
  let pl := p.takeUntil (l, y - 1) hl'
  let qr := q.takeUntil (r, y - 1) hr'
  obtain ⟨θ, hθrow, hθedge⟩ := exists_row_cut_walk l r (y - 1)
  let bottom := (stripRowPath hac ha).reverse
  let δ := pl.append (θ.append (qr.reverse.append bottom))
  have hEdges (e : Sym2 Lattice) (he : e ∈ δ.edges) : e ∈ γ.edges ∨ e ∈ θ.edges := by
    simp only [δ, bottom, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
    rw [mem_stripBetweenCycle_edges]
    rcases he with he | he | he | he
    · exact Or.inl (Or.inl (Or.inl (p.edges_takeUntil_subset_edges hl' he)))
    · exact Or.inr he
    · exact Or.inl (Or.inr (Or.inl (q.edges_takeUntil_subset_edges hr' he)))
    · exact Or.inl (Or.inr (Or.inr he))
  have hbottom (z : Lattice) : latticeWalkRayParity bottom z = 0 := by
    rw [latticeWalkRayParity_reverse]
    exact latticeWalkRayParity_eq_zero_of_row _ z (fun x hx => ((mem_stripRowPath_support hac ha x).mp hx).2)
  have hδu : latticeCycleInteriorParity δ u.1 = 1 := by
    have hp_row (z : Lattice) (hz : z ∈ pl.support) : a.2 ≤ z.2 :=
      hp₀ z (p.support_takeUntil_subset_support hl' hz)
    have hq_row (z : Lattice) (hz : z ∈ qr.support) : c.2 ≤ z.2 :=
      hq₀ z (q.support_takeUntil_subset_support hr' hz)
    have hp_start (z : Lattice) (hz : z ∈ pl.support) : z.2 = a.2 → z = a :=
      hpA z (p.support_takeUntil_subset_support hl' hz)
    have hq_start (z : Lattice) (hz : z ∈ qr.support) : z.2 = c.2 → z = c :=
      hqA z (q.support_takeUntil_subset_support hr' hz)
    have hloc : u.1 = (u.1.1, a.2 + 1) := Prod.ext rfl hu
    have hq_loc : u.1 = (u.1.1, c.2 + 1) := Prod.ext rfl (hu.trans (by rw [ha]))
    have hp' := latticeWalkRayParity_at_bottom_of_clipped pl (hp.takeUntil hl') (by omega)
      hp_row hp_start u.1.1
    have hq' := latticeWalkRayParity_at_bottom_of_clipped qr (hq.takeUntil hr') (by omega)
      hq_row hq_start u.1.1
    have hp'' := latticeWalkRayParity_at_bottom_of_clipped p hp (by omega) hp₀ hpA u.1.1
    have hq'' := latticeWalkRayParity_at_bottom_of_clipped q hq (by omega) hq₀ hqA u.1.1
    rw [← hloc] at hp' hp''
    rw [← hq_loc] at hq' hq''
    have hV : latticeCycleInteriorParity γ u.1 = 1 := u.2
    rw [stripBetweenCycle_rayParity, hp'', hq''] at hV
    simpa only [δ, latticeWalkRayParity_append, latticeWalkRayParity_reverse, hbottom,
      latticeWalkRayParity_eq_zero_of_row θ u.1 hθrow, hp', hq', zero_add, add_zero] using hV
  have hδv : latticeCycleInteriorParity δ v.1 = 0 := by
    apply latticeWalkRayParity_eq_zero_of_missing_row δ v.1 (j := b.2) (Or.inr hv.symm)
    intro z hz
    simp only [δ, bottom, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hz | hz | hz | hz
    · intro heq
      have hzb := hpB z (p.support_takeUntil_subset_support hl' hz) heq
      have hmem : b ∈ pl.support := hzb ▸ hz
      exact Walk.endpoint_notMem_support_takeUntil hp hl' (fun h => by
        have he := congrArg Prod.snd h
        dsimp only at he
        omega) hmem
    · have h := hθrow z hz
      omega
    · intro heq
      have hzd := hqB z (q.support_takeUntil_subset_support hr' hz) (heq.trans hb)
      have hmem : d ∈ qr.support := hzd ▸ hz
      exact Walk.endpoint_notMem_support_takeUntil hq hr' (fun h => by
        have he := congrArg Prod.snd h
        dsimp only at he
        omega) hmem
    · have h := ((mem_stripRowPath_support hac ha z).mp hz).2
      omega
  let S : Set Lattice := {z | z.2 = y ∧ z.1 ∈ Ioc (min l r) (max l r)}
  have hEast (z : Lattice) (hz : z ∈ V) (he : east z ∈ V) :
      latticeCycleInteriorParity δ z = latticeCycleInteriorParity δ (east z) := by
    apply latticeWalkRayParity_east_eq_of_notMem
    intro hh
    rcases hEdges _ hh with h | h
    · exact ((latticeCycleInterior_rightSide_iff γ hγ.isTrail z).mpr h).elim
        (fun h => h.2 he) (fun h => h.1 hz)
    · obtain ⟨i, _, hi⟩ := hθedge _ h
      simp only [rightDualSide, upperDualSide, Sym2.eq_iff, Prod.ext_iff] at hi
      omega
  have hNorth (z : Lattice) (hz : z ∈ V) (hn : north z ∈ V) (hs : north z ∉ S) :
      latticeCycleInteriorParity δ z = latticeCycleInteriorParity δ (north z) := by
    apply latticeCycleInteriorParity_north_eq_of_notMem
    intro hh
    rcases hEdges _ hh with h | h
    · exact ((latticeCycleInterior_upperSide_iff γ hγ.isTrail z).mpr h).elim
        (fun h => h.2 hn) (fun h => h.1 hz)
    · obtain ⟨i, hi, he⟩ := hθedge _ h
      simp only [upperDualSide, Sym2.eq_iff, Prod.ext_iff] at he
      have hxy : z.1 = i ∧ z.2 = y - 1 := by omega
      exact hs ⟨by change z.2 + 1 = y; omega, by simpa only [north, hxy.1] using hi⟩
  have hstay {x z : V} (w' : (latticeGraph.induce V).Walk x z) (havoid : ∀ s ∈ w'.support, s.1 ∉ S) :
      latticeCycleInteriorParity δ x.1 = latticeCycleInteriorParity δ z.1 := by
    induction w' with
    | nil => rfl
    | @cons x u z h w' ih =>
      have hu : u ∈ (Walk.cons h w').support := List.mem_cons_of_mem _ w'.start_mem_support
      have hstep : latticeCycleInteriorParity δ x.1 = latticeCycleInteriorParity δ u.1 := by
        rcases (show ColoringAdjacent x.1 u.1 from h) with he | he | hn | hn
        · exact he.symm ▸ hEast x.1 x.2 (he ▸ u.2)
        · exact he ▸ (hEast u.1 u.2 (he.symm ▸ x.2)).symm
        · exact hn.symm ▸ hNorth x.1 x.2 (hn ▸ u.2) (hn ▸ havoid u hu)
        · exact hn ▸ (hNorth u.1 u.2 (hn.symm ▸ x.2) (hn.symm ▸ havoid x (Walk.start_mem_support _))).symm
      exact hstep.trans (ih (fun s hs => havoid s (List.mem_cons_of_mem _ hs)))
  by_contra h
  have hs := hstay w (fun x hx hs => h ⟨x, hx, hs⟩)
  rw [hδu, hδv] at hs
  exact one_ne_zero hs

private theorem clipped_boundary_incident_edge {a b x y : Lattice} {l r s t : ℤ}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle)
    (δ : latticeGraph.Walk b b) (hδ : δ.IsCycle)
    (hδedge : ∀ e ∈ δ.edges, e ∈ γ.edges ∨ e ∈ ambientGeneratedFaceBoundaryEdges (rectangularPrimalCells l r s t))
    (hx : x ∈ Ioo l r ×ˢ Ioo s t) (hxδ : x ∈ δ.support) (hxy : s(x, y) ∈ γ.edges) :
    s(x, y) ∈ δ.edges := by
  let A := δ.toSubgraph.neighborSet x
  let B := γ.toSubgraph.neighborSet x
  have hAB : A ⊆ B := by
    intro z hz
    have he := Walk.adj_toSubgraph_iff_mem_edges.mp hz
    apply Walk.adj_toSubgraph_iff_mem_edges.mpr
    rcases hδedge _ he with h | h
    · exact h
    · exfalso
      refine not_faceCorners_subset_of_ambient_boundary h (Sym2.mem_iff.mpr (Or.inl rfl)) ?_
      intro w hw
      obtain ⟨⟨hl, hr⟩, hs, ht⟩ := hx
      simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff, east, north, Prod.ext_iff] at hw
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hγx := γ.fst_mem_support_of_mem_edges hxy
  have h0 : A.ncard = 2 := Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two hδ hxδ
  have h1 : B.ncard = 2 := Walk.IsCycle.ncard_neighborSet_toSubgraph_eq_two hγ hγx
  have hEqual : A = B := Set.eq_of_subset_of_ncard_le hAB (by rw [h0, h1]) γ.finite_neighborSet_toSubgraph
  have hy : y ∈ B := Walk.adj_toSubgraph_iff_mem_edges.mpr hxy
  exact Walk.adj_toSubgraph_iff_mem_edges.mp (hEqual.symm ▸ hy : y ∈ A)

/-- A side arc of the original circuit lies on the clipped boundary as
soon as its first edge does, provided the arc stays strictly inside
the clipping rectangle between its endpoints. -/
theorem clipped_boundary_contains_side_arc {a b x y z : Lattice} {l r s t : ℤ}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle)
    (δ : latticeGraph.Walk b b) (hδ : δ.IsCycle)
    (hδedge : ∀ e ∈ δ.edges, e ∈ γ.edges ∨ e ∈ ambientGeneratedFaceBoundaryEdges (rectangularPrimalCells l r s t))
    (hxy : latticeGraph.Adj x y) (p : latticeGraph.Walk y z) (hp : (Walk.cons hxy p).IsPath)
    (hfirst : s(x, y) ∈ δ.edges)
    (hγp : ∀ e ∈ p.edges, e ∈ γ.edges)
    (hinside : ∀ u ∈ p.support, u ≠ z → u ∈ Ioo l r ×ˢ Ioo s t) :
    ∀ e ∈ (Walk.cons hxy p).edges, e ∈ δ.edges := by
  have hgo {u v : Lattice} (q : latticeGraph.Walk u v) (hq : q.IsPath) (hu : u ∈ δ.support)
      (hγq : ∀ e ∈ q.edges, e ∈ γ.edges)
      (hin : ∀ w ∈ q.support, w ≠ v → w ∈ Ioo l r ×ˢ Ioo s t) :
      ∀ e ∈ q.edges, e ∈ δ.edges := by
    induction q with
    | nil => simp
    | @cons u w v huw q ih =>
      have hneq : u ≠ v := fun he =>
        (List.nodup_cons.mp hq.support_nodup).1 (he.symm ▸ q.end_mem_support)
      have hwedge : s(u, w) ∈ δ.edges := clipped_boundary_incident_edge γ hγ δ hδ hδedge
        (hin u (Walk.start_mem_support _) hneq) hu (hγq _ (by simp))
      intro e he
      rcases (List.mem_cons.mp he) with rfl | he
      · exact hwedge
      · exact ih (Walk.IsPath.mk' (List.nodup_cons.mp hq.support_nodup).2)
          (δ.snd_mem_support_of_mem_edges hwedge) (fun e he => hγq e (by simp [he]))
          (fun w hw hn => hin w (List.mem_cons_of_mem _ hw) hn) e he
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hfirst
  · exact hgo p (Walk.IsPath.mk' (List.nodup_cons.mp hp.support_nodup).2)
      (δ.snd_mem_support_of_mem_edges hfirst) hγp hinside e he


end SquareIce.RaySpinka.DCKMOBoundaryPushing
