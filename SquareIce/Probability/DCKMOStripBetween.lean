import SquareIce.Probability.DCKMOStripExtremal
import SquareIce.Probability.DCKMORectangleWalkSeparation

/-!
# The region between two crossings of a strip

The crossings and the two segments of the fixed rows form a simple
lattice circuit. Using its exposed sides, we compare its primal
interior with the right closure of the left crossing.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem stripRowPath_edges_outer {a b : Lattice} {l r s t : ℤ}
    (h : a.1 ≤ b.1) (hy : a.2 = b.2) (hl : l ≤ a.1) (hr : b.1 ≤ r)
    (ha : a.2 = s ∨ a.2 = t) (hst : s < t) {e : Sym2 Lattice}
    (he : e ∈ (stripRowPath h hy).edges) :
    e ∈ ambientGeneratedFaceBoundaryEdges (rectangularPrimalCells l r s t) := by
  obtain ⟨i, hli, hir, rfl⟩ := (mem_stripRowPath_edges h hy e).mp he
  have heq : s((i, a.2), (i + 1, a.2)) = upperDualSide (i + 1, a.2) := by
    simp [upperDualSide]
  rw [heq, ambient_boundary_upperSide_iff]
  have hi : i + 1 ∈ Set.Ioc l r := ⟨by omega, by omega⟩
  rcases ha with hs | ht
  · refine Or.inr ⟨fun h' => (lt_irrefl s) (by simpa only [hs] using h'.2.1), hi, ?_⟩
    change s < a.2 + 1 ∧ a.2 + 1 ≤ t
    omega
  · refine Or.inl ⟨⟨hi, by omega, ht.le⟩, fun h' => ?_⟩
    have hh : a.2 + 1 ≤ t := h'.2.2
    omega

/-- The boundary walk between two strip crossings, using the straight
segments between their endpoints on the two rows. -/
def stripBetweenCycle {a b c d : Lattice} (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2) :
    latticeGraph.Walk a a :=
  (p.append (stripRowPath hbd hb)).append (q.reverse.append (stripRowPath hac ha).reverse)

theorem mem_stripBetweenCycle_edges {a b c d : Lattice}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2) (e : Sym2 Lattice) :
    e ∈ (stripBetweenCycle p q hac hbd ha hb).edges ↔
      (e ∈ p.edges ∨ e ∈ (stripRowPath (a := b) (b := d) hbd hb).edges) ∨
        e ∈ q.edges ∨ e ∈ (stripRowPath (a := a) (b := c) hac ha).edges := by
  simp only [stripBetweenCycle, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]

/-- The two clipped crossings and their row segments form a simple
cycle. The paths may share the upper endpoint if each meets
its upper row only there. -/
theorem stripBetweenCycle_isCycle {a b c d : Lattice} (p : latticeGraph.Walk a b)
    (q : latticeGraph.Walk c d) (hp : p.IsPath) (hq : q.IsPath)
    (hac : a.1 < c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2) (hab : a.2 < b.2)
    (hp₀ : ∀ x ∈ p.support, x.2 = a.2 → x = a) (hp₁ : ∀ x ∈ p.support, x.2 = b.2 → x = b)
    (hq₀ : ∀ x ∈ q.support, x.2 = c.2 → x = c) (hq₁ : ∀ x ∈ q.support, x.2 = d.2 → x = d)
    (hmeet : ∀ x ∈ p.support, x ∈ q.support → x = d) :
    (stripBetweenCycle p q hac.le hbd ha hb).IsCycle := by
  let top := stripRowPath hbd hb
  let bot := (stripRowPath hac.le ha).reverse
  let L := p.append top
  let R := q.reverse.append bot
  have ht (x : Lattice) (hx : x ∈ top.support) : x.2 = b.2 :=
    ((mem_stripRowPath_support hbd hb x).mp hx).2
  have ht₀ (x : Lattice) (hx : x ∈ bot.support) : x.2 = a.2 := by
    dsimp only [bot] at hx
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact ((mem_stripRowPath_support hac.le ha x).mp hx).2
  have hLp : L.IsPath := latticeWalk_isPath_append_of_support_intersection _ _ hp (stripRowPath_isPath hbd hb)
    (fun x hx ht' => hp₁ x hx (ht x ht'))
  have hRpath : R.IsPath := by
    apply latticeWalk_isPath_append_of_support_intersection _ _ ((Walk.isPath_reverse_iff q).mpr hq)
      ((Walk.isPath_reverse_iff _).mpr (stripRowPath_isPath hac.le ha))
    intro x hx hx'
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact hq₀ x hx ((ht₀ x hx').trans ha)
  have hdisj : L.support.tail.Disjoint R.support.tail := by
    rw [List.disjoint_left]
    intro x hx hy
    have hLa := latticeWalk_start_notMem_tail_of_path L hLp
    have hRd := latticeWalk_start_notMem_tail_of_path R hRpath
    have hx' : x ∈ L.support := List.mem_of_mem_tail hx
    have hy' : x ∈ R.support := List.mem_of_mem_tail hy
    change x ∈ (p.append top).support at hx'
    change x ∈ (q.reverse.append bot).support at hy'
    rw [Walk.mem_support_append_iff] at hx' hy'
    rcases hx' with hxp | hxt <;> rcases hy' with hxq | hxb
    · rw [Walk.support_reverse, List.mem_reverse] at hxq
      exact hRd (hmeet x hxp hxq ▸ hy)
    · exact hLa (hp₀ x hxp (ht₀ x hxb) ▸ hx)
    · rw [Walk.support_reverse, List.mem_reverse] at hxq
      exact hRd (hq₁ x hxq ((ht x hxt).trans hb) ▸ hy)
    · exact (ne_of_lt hab) ((ht₀ x hxb).symm.trans (ht x hxt))
  have hc : c ≠ d := by
    intro h
    have he := congrArg Prod.snd h
    omega
  have hca : c ≠ a := by
    intro h
    have he := congrArg Prod.fst h
    omega
  have hqpos : 0 < q.reverse.length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hc.symm)
  have hbpos : 0 < bot.length :=
    Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hca)
  have hlen : 1 < R.length := by
    change 1 < (q.reverse.append bot).length
    rw [Walk.length_append]
    omega
  exact hLp.isCycle_append hRpath hdisj (Or.inr hlen)

private theorem stripBetweenCycle_support_subset_rectangle {a b c d : Lattice} {l r s t : ℤ}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hP : ∀ x ∈ p.support, x ∈ Set.Icc l r ×ˢ Set.Icc s t)
    (hQ : ∀ x ∈ q.support, x ∈ Set.Icc l r ×ˢ Set.Icc s t) :
    ∀ x ∈ (stripBetweenCycle p q hac hbd ha hb).support, x ∈ Set.Icc l r ×ˢ Set.Icc s t := by
  intro x hx
  rw [stripBetweenCycle, Walk.mem_support_append_iff, Walk.mem_support_append_iff,
    Walk.mem_support_append_iff, Walk.support_reverse, Walk.support_reverse, List.mem_reverse, List.mem_reverse] at hx
  rcases hx with (hx | hx) | (hx | hx)
  · exact hP x hx
  · obtain ⟨⟨h₁, h₂⟩, hx'⟩ := (mem_stripRowPath_support hbd hb x).mp hx
    exact ⟨⟨(hP b p.end_mem_support).1.1.trans h₁, h₂.trans (hQ d q.end_mem_support).1.2⟩,
      hx'.symm ▸ (hP b p.end_mem_support).2⟩
  · exact hQ x hx
  · obtain ⟨⟨h₁, h₂⟩, hx'⟩ := (mem_stripRowPath_support hac ha x).mp hx
    exact ⟨⟨(hP a p.start_mem_support).1.1.trans h₁, h₂.trans (hQ c q.start_mem_support).1.2⟩,
      hx'.symm ▸ (hP a p.start_mem_support).2⟩

/-- The domain constructed from the two paths and the fixed rows stays
within every rectangular strip containing the two paths. -/
theorem generatedFaceDomain_stripBetweenCycle_subset {a b c d : Lattice} {l r s t : ℤ}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hP : ∀ x ∈ p.support, x ∈ Set.Icc l r ×ˢ Set.Icc s t)
    (hQ : ∀ x ∈ q.support, x ∈ Set.Icc l r ×ˢ Set.Icc s t) :
    generatedFaceDomain (latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb)) ⊆
      Set.Icc l r ×ˢ Set.Icc s t :=
  generatedFaceDomain_latticeCycleInterior_subset_rectangle _
    (stripBetweenCycle_support_subset_rectangle p q hac hbd ha hb hP hQ)

/-- The region between two crossings is contained in the closure on
the right of the left crossing. The exposed sides of the latter run
along the first crossing and the outer rectangle. -/
theorem stripBetweenCycleInterior_subset_stripCrossingClosure {a b c d : Lattice}
    {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 < c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = 0) (hc : c.2 = 0) (hb : b.2 = n) (hd : d.2 = n)
    (har : a.1 ≤ r) (hbr : b.1 ≤ r)
    (hP : ∀ x ∈ p.support, x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n)
    (hQ : ∀ x ∈ q.support, x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n)
    (hγ : (stripBetweenCycle p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm)).IsCycle)
    (hγR : ((stripCrossingClosure p har hbr ha hb).append (stripRightClosingArc r n)).IsCycle) :
    latticeCycleInterior (stripBetweenCycle p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm)) ⊆
      latticeCycleInterior ((stripCrossingClosure p har hbr ha hb).append (stripRightClosingArc r n)) := by
  classical
  let γ := stripBetweenCycle p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm)
  let C := stripRightClosingArc r n
  let γR := (stripCrossingClosure p har hbr ha hb).append C
  let V := latticeCycleInterior γ
  let A := latticeCycleInterior γR
  let T := rectangularPrimalCells l r 0 n
  let _ : Fintype V := (latticeCycleInterior_finite γ).fintype
  let _ : Fintype A := (latticeCycleInterior_finite γR).fintype
  have hvT : V ⊆ T := latticeCycleInterior_subset_rectangle γ
    (stripBetweenCycle_support_subset_rectangle p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm) hP hQ)
  have hC := stripRightClosingArc_rectangular hlr hn
  have hs (x : Lattice) (hx : x ∈ γR.support) :
      x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n := by
    dsimp only [γR, stripCrossingClosure] at hx
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    rcases hx with (hx | hx | hx) | hx
    · obtain ⟨⟨hlo, hhi⟩, hy⟩ := (mem_stripRowPath_support (a := a) (b := (r, 0)) har ha x).mp hx
      exact ⟨⟨(hP a p.start_mem_support).1.1.trans hlo, hhi⟩, by rw [hy, ha]; exact ⟨le_rfl, by omega⟩⟩
    · exact hP x hx
    · obtain ⟨⟨hlo, hhi⟩, hy⟩ := (mem_stripRowPath_support (a := b) (b := (r, (n : ℤ))) hbr hb x).mp hx
      exact ⟨⟨(hP b p.end_mem_support).1.1.trans hlo, hhi⟩, by rw [hy, hb]; exact ⟨by omega, le_rfl⟩⟩
    · exact hC.support_mem x hx
  have haT : A ⊆ T := latticeCycleInterior_subset_rectangle γR hs
  have hVedges : ambientGeneratedFaceBoundaryEdges V = γ.edges.toFinset :=
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hγ.isTrail
  have hAedges : ambientGeneratedFaceBoundaryEdges A = γR.edges.toFinset :=
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hγR.isTrail
  have hrows : (0 : ℤ) < n := by omega
  have hbEdge {e : Sym2 Lattice} (he : e ∈ (stripRowPath (a := a) (b := (r, 0)) har ha).edges) :
      e ∈ ambientGeneratedFaceBoundaryEdges T :=
    stripRowPath_edges_outer (a := a) (b := (r, 0)) (l := l) (r := r) (s := 0) (t := n) har ha (hP a p.start_mem_support).1.1 le_rfl (Or.inl ha) hrows he
  have hboundary : ambientGeneratedFaceBoundaryEdges A ⊆
      ambientGeneratedFaceBoundaryEdges V ∪ ambientGeneratedFaceBoundaryEdges T := by
    rw [hAedges]
    intro e he
    simp only [γR, stripCrossingClosure, List.mem_toFinset, Walk.edges_append, Walk.edges_reverse,
      List.mem_reverse, List.mem_append] at he
    rw [Finset.mem_union]
    rcases he with (he | he | he) | he
    · exact Or.inr (hbEdge he)
    · apply Or.inl
      simp only [hVedges, γ, stripBetweenCycle, List.mem_toFinset, Walk.edges_append, List.mem_append]
      exact Or.inl (Or.inl he)
    · exact Or.inr (stripRowPath_edges_outer (a := b) (b := (r, (n : ℤ))) (l := l) (r := r) (s := 0) (t := n) hbr hb (hP b p.end_mem_support).1.1
        le_rfl (Or.inr hb) hrows he)
    · exact Or.inr (hC.edges_outer (List.mem_toFinset.mpr he))
  let e : Sym2 Lattice := s((a.1, a.2), (a.1 + 1, a.2))
  have heB : e ∈ (stripRowPath (a := a) (b := (r, 0)) har ha).edges :=
    (mem_stripRowPath_edges (a := a) (b := (r, 0)) har ha e).mpr ⟨a.1, le_rfl, hac.trans_le (hQ c q.start_mem_support).1.2, rfl⟩
  have heV : e ∈ ambientGeneratedFaceBoundaryEdges V := by
    have he := (mem_stripRowPath_edges (a := a) (b := c) hac.le (ha.trans hc.symm) e).mpr ⟨a.1, le_rfl, hac, rfl⟩
    simp only [hVedges, γ, stripBetweenCycle, List.mem_toFinset, Walk.edges_append,
      Walk.edges_reverse, List.mem_reverse, List.mem_append]
    exact Or.inr (Or.inr he)
  have heA : e ∈ ambientGeneratedFaceBoundaryEdges A := by
    simp only [hAedges, γR, stripCrossingClosure, List.mem_toFinset, Walk.edges_append,
      Walk.edges_reverse, List.mem_reverse, List.mem_append]
    exact Or.inl (Or.inl heB)
  have hi := inter_nonempty_of_shared_outer_side hvT haT heV heA (hbEdge heB)
  exact subset_of_preconnected_of_ambient_boundary_subset_union hvT
    (latticeCycleInterior_preconnected γ hγ) hi hboundary

/-- The between-crossings region is on the resampling side of the
leftmost path whenever its left boundary is an admissible crossing
between the same intervals. -/
theorem stripBetweenCycleInterior_subset_leftmost {a b c d : Lattice}
    {l r : ℤ} {n : ℕ} {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ} (hlr : l < r) (hn : 1 < n)
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 < c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = 0) (hc : c.2 = 0) (hb : b.2 = n) (hd : d.2 = n)
    (hp : p.IsPath) (hI : a.1 ∈ I) (hJ : b.1 ∈ J)
    (hP : ∀ x ∈ p.support, x ∈ Set.Ico l r ×ˢ Set.Icc (0 : ℤ) n ∧ h x ≤ k)
    (hQ : ∀ x ∈ q.support, x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n)
    (hbot : ∀ x ∈ p.support, x.2 = 0 → x = a) (htop : ∀ x ∈ p.support, x.2 = n → x = b)
    (hγ : (stripBetweenCycle p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm)).IsCycle)
    {w : latticeGraph.Walk (r, 0) (r, (n : ℤ))}
    (hw : IsLeftmostStripCrossing l r n I J h k w) :
    latticeCycleInterior (stripBetweenCycle p q hac.le hbd (ha.trans hc.symm) (hb.trans hd.symm)) ⊆
      latticeCycleInterior (w.append (stripRightClosingArc r n)) := by
  have hP' (x : Lattice) (hx : x ∈ p.support) : x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n := by
    obtain ⟨⟨⟨hlo, hhi⟩, hy⟩, _⟩ := hP x hx
    exact ⟨⟨hlo, hhi.le⟩, hy⟩
  have har := (hP' a p.start_mem_support).1.2
  have hbr := (hP' b p.end_mem_support).1.2
  have hclose := boundaryCrossing_stripCrossingClosure hlr hn p har hbr ha hb hI hJ hp hP hbot htop
  exact (stripBetweenCycleInterior_subset_stripCrossingClosure hlr hn p q hac hbd ha hc hb hd har hbr
    hP' hQ hγ hclose.isCycle).trans (hw.2 _ hclose)

/-- Only the two strip crossings contribute to the ray parity of the
cycle. The connecting paths lie on horizontal rows. -/
theorem stripBetweenCycle_rayParity {a b c d : Lattice}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2) (x : Lattice) :
    latticeCycleInteriorParity (stripBetweenCycle p q hac hbd ha hb) x =
      latticeWalkRayParity p x + latticeWalkRayParity q x := by
  have hbottom : latticeWalkRayParity (stripRowPath (a := a) (b := c) hac ha) x = 0 :=
    latticeWalkRayParity_eq_zero_of_row _ x
      (fun u hu => ((mem_stripRowPath_support (a := a) (b := c) hac ha u).mp hu).2)
  have htop : latticeWalkRayParity (stripRowPath (a := b) (b := d) hbd hb) x = 0 :=
    latticeWalkRayParity_eq_zero_of_row _ x
      (fun u hu => ((mem_stripRowPath_support (a := b) (b := d) hbd hb u).mp hu).2)
  simp only [stripBetweenCycle, latticeWalkRayParity_append, latticeWalkRayParity_reverse,
    hbottom, htop, add_zero]

private theorem stripBetween_face_corner {t : ℤ} {x : Lattice} (hx : x.2 ≤ t) :
    (x.1, min (x.2 + 1) t) ∈ faceCorners x := by
  by_cases h : x.2 < t
  · have he : (x.1, min (x.2 + 1) t) = north x := Prod.ext rfl (min_eq_left (by omega))
    simp [he, faceCorners]
  · have he : (x.1, min (x.2 + 1) t) = x := by
      exact Prod.ext rfl (by omega)
    simp [he, faceCorners]

private theorem stripBetween_face_corner_parity
    {a b c d u v : Lattice} (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hab : a.2 < b.2) (hp : p.IsPath) (hq : q.IsPath)
    (hp₀ : ∀ x ∈ p.support, a.2 ≤ x.2) (hq₀ : ∀ x ∈ q.support, c.2 ≤ x.2)
    (hp₁ : ∀ x ∈ p.support, x.2 = a.2 → x = a) (hq₁ : ∀ x ∈ q.support, x.2 = c.2 → x = c)
    (w : latticeGraph.Walk u v) (hu : u.2 = a.2)
    (hw : ∀ x ∈ w.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hwp : ∀ x ∈ w.support, x ∉ p.support) (hwq : ∀ x ∈ w.support, x ∉ q.support)
    {x : Lattice} (hx : x ∈ w.support) :
    latticeCycleInteriorParity (stripBetweenCycle p q hac hbd ha hb) (x.1, min (x.2 + 1) b.2) =
      (if a.1 < u.1 then 1 else 0) + (if c.1 < u.1 then 1 else 0) := by
  have hp' := faceRayParity_of_disjoint_stripCrossings p hp hab hp₀ hp₁ w hu hw hwp x hx
  have hq' := faceRayParity_of_disjoint_stripCrossings q hq (ha.symm.trans_lt (hab.trans_le hb.le))
    hq₀ hq₁ w (hu.trans ha) (fun z hz => ⟨ha.symm ▸ (hw z hz).1, hb ▸ (hw z hz).2⟩) hwq x hx
  rw [← hb] at hq'
  rw [stripBetweenCycle_rayParity]
  change faceRayParity p b.2 x + faceRayParity q b.2 x = _
  rw [hp', hq']

/-- A walk starting on the same side of both crossings and avoiding
them only visits faces observed from the exterior and boundary of
their between-crossings region. -/
theorem not_faceCorners_subset_stripBetweenCycleInterior_of_avoiding
    {a b c d u v : Lattice} (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hab : a.2 < b.2) (hp : p.IsPath) (hq : q.IsPath)
    (hp₀ : ∀ x ∈ p.support, a.2 ≤ x.2) (hq₀ : ∀ x ∈ q.support, c.2 ≤ x.2)
    (hp₁ : ∀ x ∈ p.support, x.2 = a.2 → x = a) (hq₁ : ∀ x ∈ q.support, x.2 = c.2 → x = c)
    (w : latticeGraph.Walk u v) (hu : u.2 = a.2)
    (horder : u.1 ≤ a.1 ∧ u.1 ≤ c.1 ∨ a.1 < u.1 ∧ c.1 < u.1)
    (hw : ∀ x ∈ w.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hwp : ∀ x ∈ w.support, x ∉ p.support) (hwq : ∀ x ∈ w.support, x ∉ q.support)
    {x : Lattice} (hx : x ∈ w.support) :
    ¬ faceCorners x ⊆ latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb) := by
  intro h
  have hm := stripBetween_face_corner_parity p q hac hbd ha hb hab hp hq hp₀ hq₀ hp₁ hq₁ w hu hw hwp hwq hx
  rw [show latticeCycleInteriorParity _ _ = 1 from h (stripBetween_face_corner (hw x hx).2)] at hm
  rcases horder with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [if_neg (not_lt_of_ge h₁), if_neg (not_lt_of_ge h₂), add_zero] at hm
    exact one_ne_zero hm
  · rw [if_pos h₁, if_pos h₂, DCKMOQuadParity.add_self_eq_zero] at hm
    exact one_ne_zero hm

/-- A walk starting between the two low crossings, with support disjoint
from both, stays in the generated faces of the intervening region. -/
theorem mem_generatedFaceDomain_stripBetweenCycle_of_avoiding
    {a b c d u v : Lattice} (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d)
    (hac : a.1 ≤ c.1) (hbd : b.1 ≤ d.1) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hab : a.2 < b.2) (hp : p.IsPath) (hq : q.IsPath)
    (hp₀ : ∀ x ∈ p.support, a.2 ≤ x.2) (hq₀ : ∀ x ∈ q.support, c.2 ≤ x.2)
    (hp₁ : ∀ x ∈ p.support, x.2 = a.2 → x = a) (hq₁ : ∀ x ∈ q.support, x.2 = c.2 → x = c)
    (w : latticeGraph.Walk u v) (hu : u.2 = a.2) (horder : a.1 < u.1 ∧ u.1 ≤ c.1)
    (hw : ∀ x ∈ w.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hwp : ∀ x ∈ w.support, x ∉ p.support) (hwq : ∀ x ∈ w.support, x ∉ q.support)
    {x : Lattice} (hx : x ∈ w.support) :
    x ∈ generatedFaceDomain (latticeCycleInterior (stripBetweenCycle p q hac hbd ha hb)) := by
  refine ⟨(x.1, min (x.2 + 1) b.2), stripBetween_face_corner (hw x hx).2, ?_⟩
  have h := stripBetween_face_corner_parity p q hac hbd ha hb hab hp hq hp₀ hq₀ hp₁ hq₁ w hu hw hwp hwq hx
  simpa only [latticeCycleInterior, Set.mem_ofPred_eq, if_pos horder.1,
    if_neg (not_lt_of_ge horder.2), add_zero] using h

end SquareIce.RaySpinka.DCKMOBoundaryPushing
