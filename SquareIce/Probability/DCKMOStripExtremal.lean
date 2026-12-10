import SquareIce.Probability.DCKMOExtremalCrossing

/-!
# Extremal crossings between two intervals of a strip

We close a crossing on the right by appending the horizontal boundary
segments and the right vertical side. The allowed edges record the two
intervals, so a path in the augmented graph still contains an ordinary
crossing between those intervals. The boundary comparison uses face
heights only on the ordinary crossing.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private def lineFace (vertical : Bool) (fixed varying : ℤ) : Lattice :=
  if vertical then (fixed, varying) else (varying, fixed)

private theorem lineFace_injective (vertical : Bool) (fixed : ℤ) :
    Function.Injective (lineFace vertical fixed) := by
  intro x y h
  cases vertical <;> simpa [lineFace] using h

private theorem lineFace_adj (vertical : Bool) (fixed x : ℤ) :
    latticeGraph.Adj (lineFace vertical fixed x) (lineFace vertical fixed (x + 1)) := by
  cases vertical
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))

private def lineWalk (vertical : Bool) (fixed start : ℤ) :
    (k : ℕ) → latticeGraph.Walk (lineFace vertical fixed start)
      (lineFace vertical fixed (start + (k : ℤ)))
  | 0 => (Walk.nil : latticeGraph.Walk (lineFace vertical fixed start)
      (lineFace vertical fixed start)).copy rfl (by simp)
  | k + 1 => (Walk.cons (lineFace_adj vertical fixed start)
      (lineWalk vertical fixed (start + 1) k)).copy rfl (by
        congr 1
        push_cast
        omega)

private theorem mem_lineWalk_support {vertical : Bool} {fixed start : ℤ} {k : ℕ}
    (x : Lattice) :
    x ∈ (lineWalk vertical fixed start k).support ↔
      ∃ z ∈ Set.Icc start (start + (k : ℤ)), x = lineFace vertical fixed z := by
  induction k generalizing start with
  | zero =>
    simp only [lineWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton, Nat.cast_zero, add_zero, Set.mem_Icc]
    constructor
    · intro hx
      exact ⟨start, ⟨le_rfl, le_rfl⟩, hx⟩
    · rintro ⟨z, ⟨h₁, h₂⟩, rfl⟩
      rw [le_antisymm h₂ h₁]
  | succ k ih =>
    simp only [lineWalk, Walk.support_copy, Walk.support_cons, List.mem_cons, ih, Nat.cast_succ, Set.mem_Icc]
    constructor
    · rintro (rfl | ⟨z, ⟨hz₁, hz₂⟩, rfl⟩)
      · exact ⟨start, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨z, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      by_cases hz : z = start
      · exact Or.inl (congrArg (lineFace vertical fixed) hz)
      · exact Or.inr ⟨z, ⟨by omega, by omega⟩, rfl⟩

private theorem lineWalk_isPath (vertical : Bool) (fixed start : ℤ) (k : ℕ) :
    (lineWalk vertical fixed start k).IsPath := by
  induction k generalizing start with
  | zero => simp [lineWalk]
  | succ k ih =>
    apply Walk.IsPath.mk'
    simp only [lineWalk, Walk.support_copy, Walk.support_cons, List.nodup_cons]
    refine ⟨?_, (ih (start + 1)).support_nodup⟩
    intro hm
    obtain ⟨z, hz, he⟩ := (mem_lineWalk_support _).mp hm
    have := lineFace_injective vertical fixed he
    have := hz.1
    omega

private theorem lineWalk_length (vertical : Bool) (fixed start : ℤ) (k : ℕ) :
    (lineWalk vertical fixed start k).length = k := by
  induction k generalizing start with
  | zero => simp [lineWalk]
  | succ k ih => simp only [lineWalk, Walk.length_copy, Walk.length_cons, ih]

/-- The fixed closing path goes down the right side of the strip
rectangle. -/
def stripRightClosingArc (r : ℤ) (n : ℕ) : latticeGraph.Walk (r, (n : ℤ)) (r, 0) :=
  ((lineWalk true r 0 n).copy (by simp [lineFace]) (by simp [lineFace])).reverse

private theorem mem_stripRightClosingArc_support {r : ℤ} {n : ℕ} (x : Lattice) :
    x ∈ (stripRightClosingArc r n).support ↔ x.1 = r ∧ x.2 ∈ Set.Icc (0 : ℤ) n := by
  rw [stripRightClosingArc, Walk.support_reverse, List.mem_reverse, Walk.support_copy, mem_lineWalk_support]
  simp only [lineFace, if_true, zero_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨rfl, hz⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x.2, hy, Prod.ext hx rfl⟩

/-- The right side is an admissible closing arc for a strip rectangle
of positive width and height at least two. -/
theorem stripRightClosingArc_rectangular {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n) :
    RectangularClosingArc (stripRightClosingArc r n) l r 0 n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [stripRightClosingArc, Walk.isPath_reverse_iff, Walk.isPath_copy]
    exact lineWalk_isPath true r 0 n
  · intro h
    have hz : (0 : ℤ) = n := congrArg Prod.snd h
    omega
  · simp only [stripRightClosingArc, Walk.length_reverse, Walk.length_copy, lineWalk_length]
    exact hn
  · intro x hx
    obtain ⟨hr, hy⟩ := (mem_stripRightClosingArc_support x).mp hx
    exact ⟨⟨by omega, hr.le⟩, hy⟩
  · intro e he
    have he' := List.mem_toFinset.mp he
    induction e using Sym2.inductionOn with
    | hf u v =>
      let P := stripRightClosingArc r n
      have hu : u.1 = r ∧ u.2 ∈ Set.Icc (0 : ℤ) n :=
        (mem_stripRightClosingArc_support u).mp (P.fst_mem_support_of_mem_edges he')
      have hv : v.1 = r ∧ v.2 ∈ Set.Icc (0 : ℤ) n :=
        (mem_stripRightClosingArc_support v).mp (P.snd_mem_support_of_mem_edges he')
      have huv : ColoringAdjacent u v := P.adj_of_mem_edges he'
      have hright (p : Lattice) (hp : p.1 = r) (ht : p.2 ∈ Set.Ioc (0 : ℤ) n) :
          rightDualSide p ∈ ambientGeneratedFaceBoundaryEdges (rectangularPrimalCells l r 0 n) := by
        rw [ambient_boundary_rightSide_iff]
        refine Or.inl ⟨⟨⟨by omega, hp.le⟩, ht⟩, ?_⟩
        intro hx
        have hx' : (east p).1 ≤ r := hx.1.2
        simp only [east, hp] at hx'
        omega
      rcases huv with h | h | h | h
      · have h' : (east u).1 = v.1 := congrArg Prod.fst h.symm
        simp only [east, hu.1, hv.1] at h'
        omega
      · have h' : (east v).1 = u.1 := congrArg Prod.fst h
        simp only [east, hu.1, hv.1] at h'
        omega
      · have heq : s(u, v) = rightDualSide v := by rw [h]; simp [rightDualSide, north]
        rw [heq]
        have h' : v.2 = u.2 + 1 := congrArg Prod.snd h
        exact hright v hv.1 ⟨by have := hu.2.1; omega, hv.2.2⟩
      · have heq : s(u, v) = rightDualSide u := by rw [← h, Sym2.eq_swap]; simp [rightDualSide, north]
        rw [heq]
        have h' : u.2 = v.2 + 1 := congrArg Prod.snd h.symm
        exact hright u hu.1 ⟨by have := hv.2.1; omega, hu.2.2⟩

/-- Any simple crossing of two distinct rows has a subpath whose only
contacts with the rows are its endpoints. It retains the original
vertex and edge restrictions. -/
theorem exists_clipped_stripCrossing {a b : Lattice} {n : ℤ}
    (p : latticeGraph.Walk a b) (hp : p.IsPath) (ha : a.2 = 0) (hb : b.2 = n) :
    ∃ x y : Lattice, ∃ q : latticeGraph.Walk x y,
      x.2 = 0 ∧ y.2 = n ∧ q.IsPath ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges ∧
      (∀ v ∈ q.support, v.2 = 0 → v = x) ∧ (∀ v ∈ q.support, v.2 = n → v = y) := by
  classical
  let P (k : ℕ) := ∃ x y : Lattice, ∃ q : latticeGraph.Walk x y,
    x.2 = 0 ∧ y.2 = n ∧ q.length = k ∧ q.IsPath ∧ q.support ⊆ p.support ∧ q.edges ⊆ p.edges
  have hP : ∃ k, P k := ⟨p.length, a, b, p, ha, hb, rfl, hp, fun _ h => h, fun _ h => h⟩
  obtain ⟨x, y, q, hx, hy, hqLen, hqPath, hqS, hqE⟩ := Nat.find_spec hP
  refine ⟨x, y, q, hx, hy, hqPath, hqS, hqE, ?_, ?_⟩
  · intro v hv hv₀
    by_contra hne
    have hsmall := Walk.length_dropUntil_lt_length hv hne
    have hw : P (q.dropUntil v hv).length :=
      ⟨v, y, q.dropUntil v hv, hv₀, hy, rfl, hqPath.dropUntil hv,
        (fun z hz => hqS (q.support_dropUntil_subset_support hv hz)),
        (fun e he => hqE (q.edges_dropUntil_subset_edges hv he))⟩
    exact (not_lt_of_ge (Nat.find_min' hP hw)) (hqLen ▸ hsmall)
  · intro v hv hvn
    by_contra hne
    have hsmall := Walk.length_takeUntil_lt_length hv hne
    have hw : P (q.takeUntil v hv).length :=
      ⟨x, v, q.takeUntil v hv, hx, hvn, rfl, hqPath.takeUntil hv,
        (fun z hz => hqS (q.support_takeUntil_subset_support hv hz)),
        (fun e he => hqE (q.edges_takeUntil_subset_edges hv he))⟩
    exact (not_lt_of_ge (Nat.find_min' hP hw)) (hqLen ▸ hsmall)

/-- The boundary rows are available for the two horizontal segments
closing the path. Between the rows the faces must stay left of the
closing side and satisfy the height cutoff. -/
def stripExtremalVertices (l r : ℤ) (n : ℕ) (h : Lattice → ℤ) (k : ℤ) : Set Lattice :=
  {x | x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n ∧
    (x.2 = 0 ∨ x.2 = n ∨ x.1 < r ∧ h x ≤ k)}

/-- A path may enter the open strip from the bottom or the top only
at the respective prescribed interval. Edges along the fixed rows
are allowed for the horizontal segments closing a crossing. -/
def stripEntranceEdges (n : ℕ) (I J : Set ℤ) : Set (Sym2 Lattice) :=
  {e | (∀ x ∈ e, x.2 = 0 → (∃ y ∈ e, 0 < y.2) → x.1 ∈ I) ∧
    (∀ x ∈ e, x.2 = n → (∃ y ∈ e, y.2 < (n : ℤ)) → x.1 ∈ J)}

/-- An ordinary low crossing of the strip rectangle with the specified
endpoints and with all vertices strictly left of the closing side. -/
def StripLowCrossing (l r : ℤ) (n : ℕ) (I J : Set ℤ) (h : Lattice → ℤ) (k : ℤ) : Prop :=
  ∃ a b : Lattice, ∃ p : latticeGraph.Walk a b,
    a.2 = 0 ∧ a.1 ∈ I ∧ b.2 = n ∧ b.1 ∈ J ∧ p.IsPath ∧
    (∀ x ∈ p.support, x ∈ Set.Ico l r ×ˢ Set.Icc (0 : ℤ) n ∧ h x ≤ k) ∧
    (∀ x ∈ p.support, x.2 = 0 → x = a) ∧ (∀ x ∈ p.support, x.2 = n → x = b)

private def rowWalk (y a b : ℤ) (h : a ≤ b) : latticeGraph.Walk (a, y) (b, y) :=
  (lineWalk false y a (b - a).toNat).copy (show lineFace false y a = (a, y) from rfl) (by
    have hc : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr h)
    simp [lineFace, hc])

private theorem mem_rowWalk_support {y a b : ℤ} (h : a ≤ b) (x : Lattice) :
    x ∈ (rowWalk y a b h).support ↔ x.1 ∈ Set.Icc a b ∧ x.2 = y := by
  rw [rowWalk, Walk.support_copy, mem_lineWalk_support]
  have hc : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  rw [hc, show a + (b - a) = b by omega]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x.1, hx, Prod.ext rfl hy⟩

private theorem rowWalk_isPath {y a b : ℤ} (h : a ≤ b) : (rowWalk y a b h).IsPath := by
  rw [rowWalk, Walk.isPath_copy]
  exact lineWalk_isPath false y a _

private theorem start_notMem_tail_of_path {a b : Lattice} (p : latticeGraph.Walk a b)
    (hp : p.IsPath) : a ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

private theorem isPath_append_of_support_intersection {a b c : Lattice}
    (p : latticeGraph.Walk a b) (q : latticeGraph.Walk b c) (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ x ∈ p.support, x ∈ q.support → x = b) : (p.append q).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
  intro x hx hx'
  have hb := h x hx (List.mem_of_mem_tail hx')
  exact start_notMem_tail_of_path q hq (hb ▸ hx')

private theorem mem_stripEntranceEdges_of_row {n : ℕ} {I J : Set ℤ}
    {e : Sym2 Lattice} {y : ℤ} (h : ∀ x ∈ e, x.2 = y) :
    e ∈ stripEntranceEdges n I J := by
  refine ⟨?_, ?_⟩
  · rintro x hx hx₀ ⟨z, hz, hpos⟩
    have hx' := h x hx
    have hz' := h z hz
    omega
  · rintro x hx hxn ⟨z, hz, hlt⟩
    have hx' := h x hx
    have hz' := h z hz
    omega

/-- Closing a clipped low crossing along the two fixed rows and the
right side gives an admissible path for the extremal construction. -/
theorem exists_boundaryCrossing_of_stripLowCrossing {l r : ℤ} {n : ℕ} (hlr : l < r)
    (hn : 1 < n) {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    (hcross : StripLowCrossing l r n I J h k) :
    ∃ w, BoundaryCrossing (stripRightClosingArc r n) (stripExtremalVertices l r n h k)
      (stripEntranceEdges n I J) w := by
  classical
  obtain ⟨a, b, p, ha, hI, hb, hJ, hp, hbox, hbot, htop⟩ := hcross
  let a₀ : Lattice := (r, 0)
  let b₀ : Lattice := (r, (n : ℤ))
  have har := (hbox a p.start_mem_support).1.1.2.le
  have hbr := (hbox b p.end_mem_support).1.1.2.le
  let bottom : latticeGraph.Walk a₀ a :=
    (rowWalk 0 a.1 r har).reverse.copy rfl (Prod.ext rfl ha.symm)
  let top : latticeGraph.Walk b b₀ :=
    (rowWalk (n : ℤ) b.1 r hbr).copy (Prod.ext rfl hb.symm) rfl
  have h_bottom (x : Lattice) (hx : x ∈ bottom.support) : x.1 ∈ Set.Icc a.1 r ∧ x.2 = 0 := by
    have hx' := hx
    dsimp only [bottom] at hx'
    rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hx'
    exact (mem_rowWalk_support har x).mp hx'
  have h_top (x : Lattice) (hx : x ∈ top.support) : x.1 ∈ Set.Icc b.1 r ∧ x.2 = n := by
    have hx' := hx
    dsimp only [top] at hx'
    rw [Walk.support_copy] at hx'
    exact (mem_rowWalk_support hbr x).mp hx'
  have hbpath : bottom.IsPath := by
    dsimp only [bottom]
    rw [Walk.isPath_copy, Walk.isPath_reverse_iff]
    exact rowWalk_isPath har
  have htpath : top.IsPath := by
    dsimp only [top]
    rw [Walk.isPath_copy]
    exact rowWalk_isPath hbr
  have hm : (p.append top).IsPath :=
    isPath_append_of_support_intersection p top hp htpath (fun x hx hxt => htop x hx (h_top x hxt).2)
  let w := bottom.append (p.append top)
  have hw : w.IsPath := by
    apply isPath_append_of_support_intersection bottom (p.append top) hbpath hm
    intro x hx hxp
    rcases (Walk.mem_support_append_iff p top).mp hxp with hxp | hxt
    · exact hbot x hxp (h_bottom x hx).2
    · have := (h_bottom x hx).2
      have := (h_top x hxt).2
      omega
  have hsupport (x : Lattice) (hx : x ∈ w.support) :
      x ∈ bottom.support ∨ x ∈ p.support ∨ x ∈ top.support := by
    dsimp only [w] at hx
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hx
    exact hx
  let C := stripRightClosingArc r n
  have hC := stripRightClosingArc_rectangular hlr hn
  have hdisj : w.support.tail.Disjoint C.support.tail := by
    rw [List.disjoint_left]
    intro x hx hxC
    have hr := ((mem_stripRightClosingArc_support x).mp (List.mem_of_mem_tail hxC)).1
    rcases hsupport x (List.mem_of_mem_tail hx) with hb | hp | ht
    · have heq : x = a₀ := Prod.ext hr (h_bottom x hb).2
      exact start_notMem_tail_of_path w hw (heq ▸ hx)
    · exact (hbox x hp).1.1.2.not_ge hr.ge
    · have heq : x = (r, (n : ℤ)) := Prod.ext hr (h_top x ht).2
      exact start_notMem_tail_of_path C hC.isPath (heq ▸ hxC)
  refine ⟨w, hw.isCycle_append hC.isPath hdisj (Or.inr hC.one_lt_length), ?_, ?_⟩
  · intro x hx
    rcases hsupport x hx with h | h | h
    · obtain ⟨⟨hx₁, hx₂⟩, h₀⟩ := h_bottom x h
      exact ⟨⟨⟨(hbox a p.start_mem_support).1.1.1.trans hx₁, hx₂⟩, ⟨h₀.ge, by omega⟩⟩, Or.inl h₀⟩
    · obtain ⟨⟨⟨hx₁, hx₂⟩, hy⟩, hheight⟩ := hbox x h
      exact ⟨⟨⟨hx₁, hx₂.le⟩, hy⟩, Or.inr (Or.inr ⟨hx₂, hheight⟩)⟩
    · obtain ⟨⟨hx₁, hx₂⟩, hn'⟩ := h_top x h
      exact ⟨⟨⟨(hbox b p.end_mem_support).1.1.1.trans hx₁, hx₂⟩, ⟨by omega, hn'.le⟩⟩,
        Or.inr (Or.inl hn')⟩
  · intro e he
    dsimp only [w] at he
    rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at he
    rcases he with h | h | h
    · exact mem_stripEntranceEdges_of_row
        (fun x hx => (h_bottom x (bottom.mem_support_of_mem_edges h hx)).2)
    · exact ⟨fun x hx hx' _ => by rwa [hbot _ (p.mem_support_of_mem_edges h hx) hx'],
        fun x hx hx' _ => by rwa [htop _ (p.mem_support_of_mem_edges h hx) hx']⟩
    · exact mem_stripEntranceEdges_of_row
        (fun x hx => (h_top x (top.mem_support_of_mem_edges h hx)).2)

/-- An admissible augmented crossing contains an ordinary low crossing
between the two prescribed intervals. The prescribed boundary values
on these intervals must satisfy the height cutoff. -/
theorem stripLowCrossing_of_boundaryCrossing {l r : ℤ} {n : ℕ} (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    (hI : ∀ x ∈ I, x < r ∧ h (x, 0) ≤ k)
    (hJ : ∀ x ∈ J, x < r ∧ h (x, (n : ℤ)) ≤ k)
    {w : latticeGraph.Walk (r, 0) (r, (n : ℤ))}
    (hw : BoundaryCrossing (stripRightClosingArc r n) (stripExtremalVertices l r n h k)
      (stripEntranceEdges n I J) w) : StripLowCrossing l r n I J h k := by
  have hCn : ¬ (stripRightClosingArc r n).Nil := by
    intro h
    have hh : (n : ℤ) = 0 := congrArg Prod.snd h.eq
    omega
  have hwpath := Walk.IsCycle.isPath_of_append_left hCn hw.isCycle
  obtain ⟨a, b, p, ha, hb, hp, hS, hE, h₀, h₁⟩ := exists_clipped_stripCrossing w hwpath rfl rfl
  have hpn : ¬ p.Nil := by
    intro h
    have he : a.2 = b.2 := congrArg Prod.snd h.eq
    omega
  have he₀ := p.mk_start_snd_mem_edges hpn
  have he₁ := p.mk_penultimate_end_mem_edges hpn
  have hy₀ : 0 < p.snd.2 := by
    have hmem := p.snd_mem_support_of_mem_edges he₀
    have hgeom := (hw.support_mem _ (hS hmem)).1.2.1
    by_contra! hz
    exact (p.adj_snd hpn).ne ((h₀ _ hmem (le_antisymm hz hgeom)).symm)
  have hy₁ : p.penultimate.2 < (n : ℤ) := by
    have hmem := p.fst_mem_support_of_mem_edges he₁
    have hgeom := (hw.support_mem _ (hS hmem)).1.2.2
    by_contra! hz
    exact (p.adj_of_mem_edges he₁).ne (h₁ _ hmem (le_antisymm hgeom hz))
  have hbI : a.1 ∈ I := (hw.edges_mem _ (hE he₀)).1 _
    (Sym2.mem_iff.mpr (Or.inl rfl)) ha ⟨_, Sym2.mem_iff.mpr (Or.inr rfl), hy₀⟩
  have htJ : b.1 ∈ J := (hw.edges_mem _ (hE he₁)).2 _
    (Sym2.mem_iff.mpr (Or.inr rfl)) hb ⟨_, Sym2.mem_iff.mpr (Or.inl rfl), hy₁⟩
  refine ⟨a, b, p, ha, hbI, hb, htJ, hp, ?_, h₀, h₁⟩
  intro x hx
  obtain ⟨hbox, hcases⟩ := hw.support_mem x (hS hx)
  have hlow : x.1 < r ∧ h x ≤ k := by
    rcases hcases with hbottom | htop | hinner
    · rw [h₀ _ hx hbottom]
      have heq : (a.1, 0) = a := Prod.ext rfl ha.symm
      exact heq ▸ hI _ hbI
    · rw [h₁ _ hx htop]
      have heq : (b.1, (n : ℤ)) = b := Prod.ext rfl hb.symm
      exact heq ▸ hJ _ htJ
    · exact hinner
  exact ⟨⟨⟨hbox.1.1, hlow.1⟩, hbox.2⟩, hlow.2⟩

/-- The left extremal crossing, with its two closing segments on the
fixed rows. Its enclosed region contains the enclosed region of
every admissible crossing between the same two intervals. -/
def IsLeftmostStripCrossing (l r : ℤ) (n : ℕ) (I J : Set ℤ) (h : Lattice → ℤ) (k : ℤ)
    (p : latticeGraph.Walk (r, 0) (r, (n : ℤ))) : Prop :=
  let C := stripRightClosingArc r n
  let U := stripExtremalVertices l r n h k
  let E := stripEntranceEdges n I J
  BoundaryCrossing C U E p ∧
    ∀ q, BoundaryCrossing C U E q →
      latticeCycleInterior (q.append C) ⊆ latticeCycleInterior (p.append C)

/-- A low strip crossing between the two intervals determines a
unique leftmost augmented crossing. -/
theorem existsUnique_leftmostStripCrossing {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ} (hcross : StripLowCrossing l r n I J h k) :
    ∃! p, IsLeftmostStripCrossing l r n I J h k p :=
  existsUnique_greatest_boundaryCrossing _ (stripRightClosingArc_rectangular hlr hn)
    (fun _ hx => hx.1) (exists_boundaryCrossing_of_stripLowCrossing hlr hn hcross)

/-- The event that a specified path is leftmost depends only on the
heights of faces outside and on the boundary of a primal region
contained in the enclosed region of that path. -/
theorem isLeftmostStripCrossing_congr_of_agree {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I J : Set ℤ} {h h' : Lattice → ℤ} {k : ℤ} {p : latticeGraph.Walk (r, 0) (r, (n : ℤ))}
    {V : Set Lattice} (hV : V ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n)))
    (hobs : ∀ x, (¬ faceCorners x ⊆ V) → h x = h' x) :
    IsLeftmostStripCrossing l r n I J h k p ↔ IsLeftmostStripCrossing l r n I J h' k p := by
  have hframe := stripRightClosingArc_rectangular hlr hn
  have hm (x : Lattice) (hx : ¬ faceCorners x ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n))) :
      h x = h' x := hobs x (fun h => hx (h.trans hV))
  have hU (x : Lattice) (hx : ¬ faceCorners x ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n))) :
      x ∈ stripExtremalVertices l r n h k ↔ x ∈ stripExtremalVertices l r n h' k := by
    simp only [stripExtremalVertices, Set.mem_ofPred_eq, hm x hx]
  constructor
  · intro hp
    exact greatest_boundaryCrossing_stable _ hframe (fun _ hx => hx.1)
      (fun _ hx => hx.1) p hp.1 hp.2 hU
  · intro hp
    exact greatest_boundaryCrossing_stable _ hframe (fun _ hx => hx.1)
      (fun _ hx => hx.1) p hp.1 hp.2 (fun x hx => (hU x hx).symm)

end SquareIce.RaySpinka.DCKMOBoundaryPushing
