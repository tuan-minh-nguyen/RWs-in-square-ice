import SquareIce.DCKMO.Geometry.CycleInterior

/-!
# Crossing exclusions in lattice rectangles

For a walk between the lower and upper rows, assign to every face the
parity of the vertical edges hit by a ray just above that face. On the
upper row the ray instead runs just below the face. The parity is
constant along a walk that avoids the first walk. At the left and
right sides of the rectangle it takes different values. This proves
the intersection of ordinary crossings used in DCKMO Section 3.3.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOQuadParity

private def faceRayCell (t : ℤ) (u : Lattice) : Lattice :=
  (u.1, min (u.2 + 1) t)

/-- The ray parity at a face, using the ray below that face at the
upper row of the rectangle. -/
noncomputable def faceRayParity {a b : Lattice} (p : latticeGraph.Walk a b) (t : ℤ)
    (u : Lattice) : ZMod 2 :=
  latticeWalkRayParity p (faceRayCell t u)

private theorem mem_rightDualSide_faceRayCell (t : ℤ) (u : Lattice) (hu : u.2 ≤ t) :
    u ∈ rightDualSide (faceRayCell t u) := by
  by_cases ht : u.2 < t
  · apply Sym2.mem_iff.mpr
    exact Or.inl (Prod.ext rfl (by
      change u.2 = min (u.2 + 1) t - 1
      rw [min_eq_left (by omega)]
      omega))
  · have ht' : u.2 = t := by omega
    apply Sym2.mem_iff.mpr
    exact Or.inr (Prod.ext rfl (by
      change u.2 = min (u.2 + 1) t
      rw [min_eq_right (by omega), ht']))

private theorem faceRayParity_east_eq_of_avoids {a b : Lattice} (p : latticeGraph.Walk a b)
    (hp : p.IsTrail) {t : ℤ} (u : Lattice) (hu : u.2 ≤ t) (havoid : u ∉ p.support) :
    faceRayParity p t u = faceRayParity p t (east u) := by
  classical
  have hne : rightDualSide (faceRayCell t u) ∉ p.edges :=
    fun h => havoid (p.mem_support_of_mem_edges h (mem_rightDualSide_faceRayCell t u hu))
  have h := latticeWalkRayParity_east p hp (faceRayCell t u)
  rw [if_neg hne] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)

private theorem faceRayParity_north_eq_of_avoids {a b : Lattice} (p : latticeGraph.Walk a b)
    (hp : p.IsTrail) (u : Lattice) (hu : a.2 ≤ u.2) (hv : (north u).2 ≤ b.2)
    (havoid : north u ∉ p.support) :
    faceRayParity p b.2 u = faceRayParity p b.2 (north u) := by
  classical
  change u.2 + 1 ≤ b.2 at hv
  by_cases ht : u.2 + 1 = b.2
  · have he : faceRayCell b.2 u = faceRayCell b.2 (north u) := by
      change (u.1, min (u.2 + 1) b.2) = (u.1, min (u.2 + 1 + 1) b.2)
      rw [min_eq_right (by omega), min_eq_right (by omega)]
    exact congrArg (latticeWalkRayParity p) he
  · let v : Lattice := north u
    have hpos : a.2 ≠ v.2 := by dsimp only [v, north]; omega
    have hneg : b.2 ≠ v.2 := Ne.symm ht
    have hne : upperDualSide v ∉ p.edges := fun h =>
      havoid (p.mem_support_of_mem_edges h (Sym2.mem_iff.mpr (Or.inr rfl)))
    have he₁ : faceRayCell b.2 u = v := by
      exact Prod.ext rfl (min_eq_left hv)
    have he₂ : faceRayCell b.2 (north u) = north v := by
      exact Prod.ext rfl (min_eq_left (by dsimp only [v, north]; omega))
    have h := latticeWalkRayParity_north p hp v hpos hneg
    rw [if_neg hne] at h
    unfold faceRayParity
    rw [he₁, he₂]
    exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)

/-- The ray parity of a vertical trail is constant on every walk
between its endpoint rows that avoids the trail's vertices. -/
theorem faceRayParity_eq_along_avoiding {a b u v : Lattice} (p : latticeGraph.Walk a b)
    (hp : p.IsTrail) (q : latticeGraph.Walk u v)
    (hrows : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hdisj : ∀ x ∈ q.support, x ∉ p.support) :
    faceRayParity p b.2 u = faceRayParity p b.2 v := by
  induction q with
  | nil => rfl
  | @cons x y z hxy q ih =>
    have hx : x ∈ (Walk.cons hxy q).support := Walk.start_mem_support _
    have hy : y ∈ (Walk.cons hxy q).support := by simp
    have h₁ := hrows _ hx
    have h₂ := hrows _ hy
    have hA := hdisj _ hx
    have hB := hdisj _ hy
    have hStep : faceRayParity p b.2 x = faceRayParity p b.2 y := by
      rcases (show ColoringAdjacent x y from hxy) with he | he | hn | hn
      · rw [he]
        exact faceRayParity_east_eq_of_avoids p hp x h₁.2 hA
      · rw [← he]
        exact (faceRayParity_east_eq_of_avoids p hp y h₂.2 hB).symm
      · rw [hn]
        exact faceRayParity_north_eq_of_avoids p hp x h₁.1 (hn ▸ h₂.2) (hn ▸ hB)
      · rw [← hn]
        exact (faceRayParity_north_eq_of_avoids p hp y h₂.1 (hn.symm ▸ h₁.2) (hn.symm ▸ hA)).symm
    exact hStep.trans (ih
      (fun _ hx => hrows _ (List.mem_cons.mpr (Or.inr hx)))
      (fun _ hx => hdisj _ (List.mem_cons.mpr (Or.inr hx))))

/-- An ordinary vertical crossing and an ordinary horizontal crossing
of the same lattice rectangle share a vertex. -/
theorem rectCrossings_intersect {a b u v : Lattice} {l r s t : ℤ} (hst : s < t)
    (p : latticeGraph.Walk a b) (hp : p.IsTrail) (q : latticeGraph.Walk u v)
    (ha : a.2 = s) (hb : b.2 = t) (hu : u.1 = l) (hv : v.1 = r)
    (hP : ∀ x ∈ p.support, x ∈ Set.Icc l r ×ˢ Set.Icc s t)
    (hQ : ∀ x ∈ q.support, x ∈ Set.Icc l r ×ˢ Set.Icc s t) :
    ∃ x ∈ p.support, x ∈ q.support := by
  by_contra hnone
  have havoid (x : Lattice) (hx : x ∈ q.support) : x ∉ p.support := fun h => hnone ⟨x, h, hx⟩
  have hEq := faceRayParity_eq_along_avoiding p hp q (fun x hx => by
    have h := (hQ x hx).2
    simpa only [ha, hb, Set.mem_Icc] using h) havoid
  have hl : faceRayParity p t u = 0 :=
    latticeWalkRayParity_eq_zero_of_left p (faceRayCell t u) (fun x hx => by
      change u.1 ≤ x.1
      exact hu.symm ▸ (hP x hx).1.1)
  have hvt := (hQ v q.end_mem_support).2
  have hvr := faceRayParity_east_eq_of_avoids p hp v hvt.2 (havoid v q.end_mem_support)
  have hr : faceRayParity p t (east v) = 1 := by
    unfold faceRayParity
    rw [latticeWalkRayParity_at_right]
    · have hbottom : a.2 < (faceRayCell t (east v)).2 := by
        change a.2 < min (v.2 + 1) t
        have := hvt.1
        omega
      have htop : ¬ b.2 < (faceRayCell t (east v)).2 := by
        change ¬ b.2 < min (v.2 + 1) t
        omega
      simp [hbottom, htop]
    · intro x hx
      change x.1 < v.1 + 1
      have := (hP x hx).1.2
      omega
  rw [hb, hl, hvr, hr] at hEq
  exact zero_ne_one hEq

/-- For two disjoint strip crossings, the ray parity of the first
crossing is constant along the second and records their order on the
lower row. -/
theorem faceRayParity_of_disjoint_stripCrossings {a b u v : Lattice}
    (p : latticeGraph.Walk a b) (hp : p.IsPath) (hab : a.2 < b.2)
    (hP : ∀ x ∈ p.support, a.2 ≤ x.2)
    (hcontact : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2)
    (hQ : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hdisj : ∀ x ∈ q.support, x ∉ p.support) (x : Lattice) (hx : x ∈ q.support) :
    faceRayParity p b.2 x = if a.1 < u.1 then 1 else 0 := by
  let w := q.takeUntil x hx
  have h := faceRayParity_eq_along_avoiding p hp.isTrail w
    (fun z hz => hQ z (q.support_takeUntil_subset_support hx hz))
    (fun z hz => hdisj z (q.support_takeUntil_subset_support hx hz))
  have hcell : faceRayCell b.2 u = (u.1, a.2 + 1) :=
    Prod.ext rfl (by change min (u.2 + 1) b.2 = a.2 + 1; rw [hu, min_eq_left (by omega)])
  rw [← h, faceRayParity, hcell]
  exact latticeWalkRayParity_at_bottom_of_clipped p hp hab hP hcontact u.1

/-- Two clipped strip crossings whose endpoints have opposite
horizontal orders on the two rows must meet. -/
theorem stripCrossings_intersect_of_reversed_order {a b u v : Lattice}
    (p : latticeGraph.Walk a b) (hp : p.IsPath) (hab : a.2 < b.2)
    (hP : ∀ x ∈ p.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hbot : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (htop : ∀ x ∈ p.support, x.2 = b.2 → x = b)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2) (hv : v.2 = b.2)
    (hQ : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hord : (a.1 ≤ u.1 ∧ v.1 ≤ b.1) ∨ (u.1 ≤ a.1 ∧ b.1 ≤ v.1)) :
    ∃ x ∈ p.support, x ∈ q.support := by
  by_contra hnone
  have havoid (x : Lattice) (hx : x ∈ q.support) : x ∉ p.support :=
    fun h => hnone ⟨x, h, hx⟩
  have ha : a.1 ≠ u.1 := fun h =>
    havoid u q.start_mem_support (Prod.ext h hu.symm ▸ p.start_mem_support)
  have hb : b.1 ≠ v.1 := fun h =>
    havoid v q.end_mem_support (Prod.ext h hv.symm ▸ p.end_mem_support)
  have h := faceRayParity_of_disjoint_stripCrossings p hp hab (fun x hx => (hP x hx).1)
    hbot q hu hQ havoid v q.end_mem_support
  have hv' : faceRayCell b.2 v = (v.1, b.2) :=
    Prod.ext rfl (by change min (v.2 + 1) b.2 = b.2; rw [hv]; omega)
  rw [faceRayParity, hv', latticeWalkRayParity_at_top_of_clipped p hp hab
    (fun x hx => (hP x hx).2) htop] at h
  rcases hord with h₁ | h₁
  · rw [if_neg (by omega : ¬ b.1 < v.1), if_pos (by omega : a.1 < u.1)] at h
    exact zero_ne_one h
  · rw [if_pos (by omega : b.1 < v.1), if_neg (by omega : ¬ a.1 < u.1)] at h
    exact one_ne_zero h

/-- A walk joining two bottom faces on opposite sides of a vertical
crossing meets that crossing. The bottom-to-bottom walk may return
to the bottom row between its endpoints. -/
theorem stripCrossing_intersects_bottomWalk {a b u v : Lattice}
    (p : latticeGraph.Walk a b) (hp : p.IsPath) (hab : a.2 < b.2)
    (hP : ∀ x ∈ p.support, a.2 ≤ x.2)
    (hcontact : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2) (hv : v.2 = a.2)
    (huv : u.1 < a.1 ∧ a.1 < v.1)
    (hQ : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2) :
    ∃ x ∈ p.support, x ∈ q.support := by
  by_contra hnone
  have havoid (x : Lattice) (hx : x ∈ q.support) : x ∉ p.support :=
    fun h => hnone ⟨x, h, hx⟩
  have hz := faceRayParity_of_disjoint_stripCrossings p hp hab hP hcontact q hu hQ havoid
    v q.end_mem_support
  have hcell : faceRayCell b.2 v = (v.1, a.2 + 1) :=
    Prod.ext rfl (by change min (v.2 + 1) b.2 = a.2 + 1; rw [hv, min_eq_left (by omega)])
  rw [faceRayParity, hcell, latticeWalkRayParity_at_bottom_of_clipped p hp hab hP hcontact,
    if_pos huv.2, if_neg (not_lt_of_ge huv.1.le)] at hz
  exact one_ne_zero hz

private theorem rayParity_above_eq_along_bottom_avoiding {a b u v : Lattice} {s : ℤ}
    (p : latticeGraph.Walk a b) (hp : p.IsTrail) (ha : a.2 = s) (hb : b.2 = s)
    (q : latticeGraph.Walk u v) (hQ : ∀ x ∈ q.support, s ≤ x.2)
    (havoid : ∀ x ∈ q.support, x ∉ p.support) :
    latticeWalkRayParity p (north u) = latticeWalkRayParity p (north v) := by
  classical
  have hE (x : Lattice) (hx : x ∉ p.support) :
      latticeWalkRayParity p (north x) = latticeWalkRayParity p (north (east x)) := by
    have hne : rightDualSide (north x) ∉ p.edges := fun h =>
      hx (p.mem_support_of_mem_edges h (Sym2.mem_iff.mpr (Or.inl (by simp [north]))))
    have h := latticeWalkRayParity_east p hp (north x)
    rw [if_neg hne] at h
    have he : east (north x) = north (east x) := rfl
    exact (eq_neg_of_add_eq_zero_left h).trans ((ZMod.neg_eq_self_mod_two _).trans
      (congrArg (latticeWalkRayParity p) he))
  have hN (x : Lattice) (hx : s ≤ x.2) (hx' : north x ∉ p.support) :
      latticeWalkRayParity p (north x) = latticeWalkRayParity p (north (north x)) := by
    have hne : upperDualSide (north x) ∉ p.edges := fun h =>
      hx' (p.mem_support_of_mem_edges h (Sym2.mem_iff.mpr (Or.inr rfl)))
    have h := latticeWalkRayParity_north p hp (north x)
      (by change a.2 ≠ x.2 + 1; omega) (by change b.2 ≠ x.2 + 1; omega)
    rw [if_neg hne] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)
  induction q with
  | nil => rfl
  | @cons x y z hxy q ih =>
    have hx : x ∈ (Walk.cons hxy q).support := Walk.start_mem_support _
    have hy : y ∈ (Walk.cons hxy q).support := by simp
    have he : latticeWalkRayParity p (north x) = latticeWalkRayParity p (north y) := by
      rcases (show ColoringAdjacent x y from hxy) with h | h | h | h
      · rw [h]
        exact hE x (havoid _ hx)
      · rw [← h]
        exact (hE y (havoid _ hy)).symm
      · rw [h]
        exact hN x (hQ _ hx) (h ▸ havoid _ hy)
      · rw [← h]
        exact (hN y (hQ _ hy) (h.symm ▸ havoid _ hx)).symm
    exact he.trans (ih (fun _ hx => hQ _ (List.mem_cons_of_mem _ hx))
      (fun _ hx => havoid _ (List.mem_cons_of_mem _ hx)))

/-- Two walks above a common row intersect when their endpoints on
that row are interlaced. Both walks may return to the row. -/
theorem bottomWalks_intersect_of_interlaced {a b u v : Lattice} {s : ℤ}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk u v)
    (ha : a.2 = s) (hb : b.2 = s) (hu : u.2 = s) (hv : v.2 = s)
    (hP : ∀ x ∈ p.support, s ≤ x.2) (hQ : ∀ x ∈ q.support, s ≤ x.2)
    (h₁ : a.1 ≤ u.1) (h₂ : u.1 ≤ b.1) (h₃ : b.1 ≤ v.1) :
    ∃ x ∈ p.support, x ∈ q.support := by
  classical
  by_contra hnone
  have hne (x : Lattice) (hx : x ∈ q.support) : x ∉ p.support := fun h => hnone ⟨x, h, hx⟩
  have hau : a.1 < u.1 := lt_of_le_of_ne h₁ fun he =>
    hne u q.start_mem_support (Prod.ext he (ha.trans hu.symm) ▸ p.start_mem_support)
  have hub : u.1 < b.1 := lt_of_le_of_ne h₂ fun he =>
    hne u q.start_mem_support (Prod.ext he.symm (hb.trans hu.symm) ▸ p.end_mem_support)
  have hbv : b.1 < v.1 := lt_of_le_of_ne h₃ fun he =>
    hne v q.end_mem_support (Prod.ext he (hb.trans hv.symm) ▸ p.end_mem_support)
  let w := p.bypass
  have hlo (x : Lattice) (hx : x ∈ w.support) : s ≤ x.2 := hP x (p.support_bypass_subset_support hx)
  have hwavoid (x : Lattice) (hx : x ∈ q.support) : x ∉ w.support :=
    fun hm => hne x hx (p.support_bypass_subset_support hm)
  have h := rayParity_above_eq_along_bottom_avoiding w p.bypass_isPath.isTrail ha hb q hQ hwavoid
  rw [latticeWalkRayParity_above_row w p.bypass_isPath.isTrail u
      (fun x hx => hu.symm ▸ hlo x hx) (hwavoid u q.start_mem_support),
    latticeWalkRayParity_above_row w p.bypass_isPath.isTrail v
      (fun x hx => hv.symm ▸ hlo x hx) (hwavoid v q.end_mem_support)] at h
  rw [if_pos ⟨hau, ha.trans hu.symm⟩,
    if_neg (fun h₁ => not_lt_of_ge hub.le h₁.1),
    if_pos ⟨hau.trans (hub.trans hbv), ha.trans hv.symm⟩,
    if_pos ⟨hbv, hb.trans hv.symm⟩, add_zero, add_self_eq_zero] at h
  exact one_ne_zero h

/-- For two disjoint strip crossings ordered from left to right at
the lower row, the left path cannot extend farther to the right
than the right path. -/
theorem exists_vertex_to_right_of_disjoint_stripCrossing {a b u v : Lattice}
    (p : latticeGraph.Walk a b) (hp : p.IsPath) (hab : a.2 < b.2)
    (hP : ∀ x ∈ p.support, a.2 ≤ x.2)
    (hcontact : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2) (horder : u.1 ≤ a.1)
    (hQ : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hdisj : ∀ x ∈ q.support, x ∉ p.support) (x : Lattice) (hx : x ∈ q.support) :
    ∃ y ∈ p.support, x.1 ≤ y.1 := by
  by_contra! hno
  have h₀ := faceRayParity_of_disjoint_stripCrossings p hp hab hP
    hcontact q hu hQ hdisj x hx
  rw [if_neg (not_lt_of_ge horder)] at h₀
  have hrow : a.2 < (faceRayCell b.2 x).2 := by
    change a.2 < min (x.2 + 1) b.2
    have := (hQ x hx).1
    omega
  have hrow' : ¬ b.2 < (faceRayCell b.2 x).2 := by
    change ¬ b.2 < min (x.2 + 1) b.2
    omega
  rw [faceRayParity, latticeWalkRayParity_at_right p (faceRayCell b.2 x) (fun y hy => hno y hy), if_pos hrow, if_neg hrow', add_zero] at h₀
  exact one_ne_zero h₀

/-- For two disjoint strip crossings ordered from left to right at
the lower row, the right path stays to the right of the leftmost
column visited by the left path. -/
theorem exists_vertex_to_left_of_disjoint_stripCrossing {a b u v : Lattice}
    (p : latticeGraph.Walk a b) (hp : p.IsPath) (hab : a.2 < b.2)
    (hP : ∀ x ∈ p.support, a.2 ≤ x.2)
    (hcontact : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2) (horder : a.1 < u.1)
    (hQ : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hdisj : ∀ x ∈ q.support, x ∉ p.support) (x : Lattice) (hx : x ∈ q.support) :
    ∃ y ∈ p.support, y.1 < x.1 := by
  by_contra! hno
  have h₁ := faceRayParity_of_disjoint_stripCrossings p hp hab hP hcontact q hu hQ hdisj x hx
  rw [if_pos horder] at h₁
  rw [faceRayParity, latticeWalkRayParity_eq_zero_of_left p (faceRayCell b.2 x) (fun y hy => hno y hy)] at h₁
  exact zero_ne_one h₁


/-- A walk starting between two disjoint outer crossings and avoiding
both stays within their outermost columns. -/
theorem stripWalk_support_between_outerCrossings {a b c d u v : Lattice} {l r : ℤ}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk c d) (w : latticeGraph.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) (hab : a.2 < b.2) (ha : a.2 = c.2) (hb : b.2 = d.2)
    (hp₀ : ∀ x ∈ p.support, l ≤ x.1 ∧ a.2 ≤ x.2)
    (hq₀ : ∀ x ∈ q.support, x.1 ≤ r ∧ c.2 ≤ x.2)
    (hp₁ : ∀ x ∈ p.support, x.2 = a.2 → x = a) (hq₁ : ∀ x ∈ q.support, x.2 = c.2 → x = c)
    (hu : u.2 = a.2) (hu₁ : a.1 < u.1 ∧ u.1 ≤ c.1)
    (hw : ∀ x ∈ w.support, x.2 ∈ Set.Icc a.2 b.2)
    (hwp : ∀ x ∈ w.support, x ∉ p.support) (hwq : ∀ x ∈ w.support, x ∉ q.support) :
    ∀ x ∈ w.support, x ∈ Set.Icc l r ×ˢ Set.Icc a.2 b.2 := by
  have hcd : c.2 < d.2 := ha.symm.trans_lt (hab.trans_le hb.le)
  intro x hx
  obtain ⟨xl, hxl, hle⟩ := exists_vertex_to_left_of_disjoint_stripCrossing p hp hab
    (fun z hz => (hp₀ z hz).2) hp₁ w hu hu₁.1 hw hwp x hx
  obtain ⟨xr, hxr, hge⟩ := exists_vertex_to_right_of_disjoint_stripCrossing q hq hcd
    (fun z hz => (hq₀ z hz).2) hq₁ w (hu.trans ha) hu₁.2
    (fun z hz => ⟨ha.symm.le.trans (hw z hz).1, (hw z hz).2.trans hb.le⟩) hwq x hx
  exact ⟨⟨(hp₀ xl hxl).1.trans hle.le, hge.trans (hq₀ xr hxr).1⟩, hw x hx⟩

/-- Two paths that avoid a third clipped strip crossing and start on
opposite sides of it cannot intersect. -/
theorem stripCrossings_disjoint_of_between {a b u v x y : Lattice}
    (p : latticeGraph.Walk a b) (hp : p.IsPath) (hab : a.2 < b.2)
    (hP : ∀ z ∈ p.support, a.2 ≤ z.2)
    (hcontact : ∀ z ∈ p.support, z.2 = a.2 → z = a)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2) (hul : u.1 ≤ a.1)
    (hQ : ∀ z ∈ q.support, a.2 ≤ z.2 ∧ z.2 ≤ b.2)
    (hq : ∀ z ∈ q.support, z ∉ p.support)
    (w : latticeGraph.Walk x y) (hx : x.2 = a.2) (hxr : a.1 < x.1)
    (hW : ∀ z ∈ w.support, a.2 ≤ z.2 ∧ z.2 ≤ b.2)
    (hw : ∀ z ∈ w.support, z ∉ p.support) : q.support.Disjoint w.support := by
  rw [List.disjoint_left]
  intro z hzq hzw
  have h₀ := faceRayParity_of_disjoint_stripCrossings p hp hab hP hcontact q hu hQ hq z hzq
  have h₁ := faceRayParity_of_disjoint_stripCrossings p hp hab hP hcontact w hx hW hw z hzw
  rw [if_neg (not_lt_of_ge hul)] at h₀
  rw [if_pos hxr] at h₁
  exact zero_ne_one (h₀.symm.trans h₁)

/-- A lattice walk with endpoints on opposite sides of an integer
vertical line has a vertex on the line. -/
theorem exists_vertex_on_vertical_line {a b : Lattice}
    (p : latticeGraph.Walk a b) (m : ℤ) (ha : a.1 ≤ m) (hb : m ≤ b.1) :
    ∃ x ∈ p.support, x.1 = m := by
  induction p with
  | nil => exact ⟨_, Walk.start_mem_support _, le_antisymm ha hb⟩
  | @cons u v w huv p ih =>
    by_cases hm : u.1 = m
    · exact ⟨u, Walk.start_mem_support _, hm⟩
    · have hv : v.1 ≤ m := by
        have h : ColoringAdjacent u v := huv
        simp only [ColoringAdjacent, east, north, Prod.ext_iff] at h
        omega
      obtain ⟨x, hx, he⟩ := ih hv hb
      exact ⟨x, List.mem_cons.mpr (Or.inr hx), he⟩

/-- An outer left crossing forces the inner right crossing to hit a
vertical line reached by the outer crossing, when the inner crossing
starts to the left of that line. A disjoint middle crossing separates
the two comparisons. This is the order used for the right excursion
in DCKMO Lemma 3.5. -/
theorem innerStripCrossing_hits_line_of_outer_excursion {a b c d e f : Lattice} {m : ℤ}
    (p : latticeGraph.Walk a b) (hp : p.IsPath) (hab : a.2 < b.2)
    (hP : ∀ x ∈ p.support, a.2 ≤ x.2)
    (hp₀ : ∀ x ∈ p.support, x.2 = a.2 → x = a)
    (q : latticeGraph.Walk c d) (hq : q.IsPath) (hc : c.2 = a.2) (hd : d.2 = b.2)
    (hQ : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hq₀ : ∀ x ∈ q.support, x.2 = c.2 → x = c)
    (hqp : ∀ x ∈ q.support, x ∉ p.support) (hca : c.1 ≤ a.1)
    (w : latticeGraph.Walk e f) (he : e.2 = a.2) (hec : e.1 ≤ c.1)
    (hW : ∀ x ∈ w.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2)
    (hwq : ∀ x ∈ w.support, x ∉ q.support)
    (ham : a.1 ≤ m) (hwHit : ∃ x ∈ w.support, m ≤ x.1) :
    ∃ x ∈ p.support, x.1 = m := by
  obtain ⟨x, hx, hxm⟩ := hwHit
  have hcd : c.2 < d.2 := by rwa [hc, hd]
  have hQQ (z : Lattice) (hz : z ∈ q.support) : c.2 ≤ z.2 ∧ z.2 ≤ d.2 := by
    simpa only [hc, hd] using hQ z hz
  have hWW (z : Lattice) (hz : z ∈ w.support) : c.2 ≤ z.2 ∧ z.2 ≤ d.2 := by
    simpa only [hc, hd] using hW z hz
  obtain ⟨z, hz, hxz⟩ := exists_vertex_to_right_of_disjoint_stripCrossing q hq hcd
    (fun y hy => (hQQ y hy).1) hq₀ w (he.trans hc.symm) hec hWW hwq x hx
  obtain ⟨y, hy, hzy⟩ := exists_vertex_to_right_of_disjoint_stripCrossing p hp hab hP
    hp₀ q hc hca hQ hqp z hz
  let w' := p.takeUntil y hy
  obtain ⟨z', hz', hm⟩ := exists_vertex_on_vertical_line w' m ham (hxm.trans (hxz.trans hzy))
  exact ⟨z', p.support_takeUntil_subset_support hy hz', hm⟩


/-- Stop a simple crossing at its first visit to a vertical line.
Every earlier vertex of the resulting subpath lies strictly to the
left of the line. -/
theorem exists_first_vertical_line_prefix {a b : Lattice} (p : latticeGraph.Walk a b)
    (hp : p.IsPath) {m : ℤ} (ha : a.1 < m) (hHit : ∃ z ∈ p.support, z.1 = m) :
    ∃ z : Lattice, ∃ q : latticeGraph.Walk a z, z.1 = m ∧ q.IsPath ∧ q.IsSubwalk p ∧
      ∀ x ∈ q.support, x ≠ z → x.1 < m := by
  classical
  let P (k : ℕ) := ∃ z : Lattice, ∃ q : latticeGraph.Walk a z,
    z.1 = m ∧ q.IsPath ∧ q.IsSubwalk p ∧ q.length = k
  have hP : ∃ k, P k := by
    obtain ⟨z, hz, hm⟩ := hHit
    exact ⟨_, z, p.takeUntil z hz, hm, hp.takeUntil hz, p.isSubwalk_takeUntil hz, rfl⟩
  obtain ⟨z, q, hz, hq, hSub, hlen⟩ := Nat.find_spec hP
  refine ⟨z, q, hz, hq, hSub, ?_⟩
  intro x hx hne
  by_contra! hge
  let w := q.takeUntil x hx
  obtain ⟨y, hy, hym⟩ := exists_vertex_on_vertical_line w m ha.le hge
  have hP' : P (w.takeUntil y hy).length :=
    ⟨y, w.takeUntil y hy, hym, (hq.takeUntil hx).takeUntil hy,
      (w.isSubwalk_takeUntil hy).trans ((q.isSubwalk_takeUntil hx).trans hSub), rfl⟩
  have hsmall : (w.takeUntil y hy).length < q.length :=
    (w.length_takeUntil_le_length hy).trans_lt (Walk.length_takeUntil_lt_length hx hne)
  exact (not_lt_of_ge (Nat.find_min' hP hP')) (hlen ▸ hsmall)

end SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

open SquareIce.DCKMOQuadParity

private def belowStripFace (x : Lattice) : Lattice := (x.1, x.2 - 1)

private theorem belowStripFace_adj (x : Lattice) : latticeGraph.Adj (belowStripFace x) x :=
  Or.inr (Or.inr (Or.inl (Prod.ext rfl (by change x.2 = x.2 - 1 + 1; omega))))

/-- The bottom-to-bottom separation also applies to crossings which
return to their starting row. Extend both walks down by one row before
applying the separation result. -/
theorem stripCrossing_intersects_bottomWalk_of_rows {a b u v : Lattice}
    (p : latticeGraph.Walk a b) (hab : a.2 < b.2)
    (hP : ∀ x ∈ p.support, a.2 ≤ x.2)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2) (hv : v.2 = a.2)
    (huv : u.1 < a.1 ∧ a.1 < v.1)
    (hQ : ∀ x ∈ q.support, a.2 ≤ x.2 ∧ x.2 ≤ b.2) :
    ∃ x ∈ p.support, x ∈ q.support := by
  classical
  let P := Walk.cons (belowStripFace_adj a) p.bypass
  let Q := Walk.cons (belowStripFace_adj u) (q.concat (belowStripFace_adj v).symm)
  have ha' : (belowStripFace a).2 = a.2 - 1 := rfl
  have hP' (x : Lattice) (hx : x ∈ P.support) : x = belowStripFace a ∨ x ∈ p.support :=
    (List.mem_cons.mp hx).imp_right (fun h => p.support_bypass_subset_support h)
  have hQ' (x : Lattice) (hx : x ∈ Q.support) :
      x = belowStripFace u ∨ x ∈ q.support ∨ x = belowStripFace v := by
    simp only [Q, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hx
    exact hx
  have hp : P.IsPath := by
    apply Walk.IsPath.mk'
    refine List.nodup_cons.mpr ⟨?_, p.bypass_isPath.support_nodup⟩
    intro h
    have hp := hP _ (p.support_bypass_subset_support h)
    omega
  have hPL (x : Lattice) (hx : x ∈ P.support) : (belowStripFace a).2 ≤ x.2 := by
    rcases hP' x hx with rfl | hx
    · exact le_rfl
    · have := hP x hx
      omega
  have hPC (x : Lattice) (hx : x ∈ P.support) (hy : x.2 = (belowStripFace a).2) :
      x = belowStripFace a := by
    rcases hP' x hx with h | hx
    · exact h
    · have := hP x hx
      omega
  have hQR (x : Lattice) (hx : x ∈ Q.support) : (belowStripFace a).2 ≤ x.2 ∧ x.2 ≤ b.2 := by
    rcases hQ' x hx with rfl | hx | rfl
    · change a.2 - 1 ≤ u.2 - 1 ∧ u.2 - 1 ≤ b.2
      omega
    · have := hQ x hx
      omega
    · change a.2 - 1 ≤ v.2 - 1 ∧ v.2 - 1 ≤ b.2
      omega
  obtain ⟨x, hx, hy⟩ := stripCrossing_intersects_bottomWalk P hp (by omega) hPL hPC Q
    (by change u.2 - 1 = a.2 - 1; omega) (by change v.2 - 1 = a.2 - 1; omega) huv hQR
  rcases hP' x hx with rfl | hx
  · rcases hQ' _ hy with h | h | h
    · have he := congrArg Prod.fst h
      change a.1 = u.1 at he
      omega
    · have hp := hQ _ h
      omega
    · have he := congrArg Prod.fst h
      change a.1 = v.1 at he
      omega
  · rcases hQ' _ hy with rfl | hy | rfl
    · have hp := hP _ hx
      change a.2 ≤ u.2 - 1 at hp
      omega
    · exact ⟨x, hx, hy⟩
    · have hp := hP _ hx
      change a.2 ≤ v.2 - 1 at hp
      omega

/-- A walk between two top faces on opposite sides of a downward
crossing intersects that crossing within the strip. -/
theorem stripCrossing_intersects_topWalk_of_rows {a b u v : Lattice}
    (p : latticeGraph.Walk a b) (hab : b.2 < a.2)
    (hP : ∀ x ∈ p.support, x.2 ≤ a.2)
    (q : latticeGraph.Walk u v) (hu : u.2 = a.2) (hv : v.2 = a.2)
    (huv : u.1 < a.1 ∧ a.1 < v.1)
    (hQ : ∀ x ∈ q.support, b.2 ≤ x.2 ∧ x.2 ≤ a.2) :
    ∃ x ∈ p.support, x ∈ q.support := by
  let reflect (x : Lattice) : Lattice := (x.1, -x.2)
  let F : latticeGraph →g latticeGraph :=
    ⟨reflect, fun {x y} h => by
      change ColoringAdjacent x y at h
      change ColoringAdjacent (reflect x) (reflect y)
      simp only [ColoringAdjacent, reflect, east, north, Prod.ext_iff] at h ⊢
      omega⟩
  have hPu (x : Lattice) (hx : x ∈ (p.map F).support) : (reflect a).2 ≤ x.2 := by
    rw [Walk.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    change -a.2 ≤ -y.2
    exact neg_le_neg (hP y hy)
  have hQu (x : Lattice) (hx : x ∈ (q.map F).support) :
      (reflect a).2 ≤ x.2 ∧ x.2 ≤ (reflect b).2 := by
    rw [Walk.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨neg_le_neg (hQ y hy).2, neg_le_neg (hQ y hy).1⟩
  obtain ⟨x, hx, hx'⟩ := stripCrossing_intersects_bottomWalk_of_rows (p.map F)
    (show -a.2 < -b.2 from neg_lt_neg hab) hPu (q.map F)
    (congrArg Int.neg hu) (congrArg Int.neg hv) huv hQu
  rw [Walk.support_map] at hx hx'
  obtain ⟨y, hy, hey⟩ := List.mem_map.mp hx
  obtain ⟨z, hz, hez⟩ := List.mem_map.mp hx'
  have he : reflect y = reflect z := hey.trans hez.symm
  have hcol := congrArg (fun x : Lattice => x.1) he
  have hrow := congrArg (fun x : Lattice => x.2) he
  change y.1 = z.1 at hcol
  change -y.2 = -z.2 at hrow
  have hyz : y = z := Prod.ext hcol (neg_injective hrow)
  exact ⟨y, hy, hyz.symm ▸ hz⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
