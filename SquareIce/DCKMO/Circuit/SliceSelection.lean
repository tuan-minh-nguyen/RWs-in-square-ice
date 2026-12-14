import SquareIce.DCKMO.Circuit.SliceDomains

/-!
# Selecting a component crossed in a horizontal slice

We use the parity interior of a boundary arc closed by a horizontal
segment to separate the two rows on that segment. This constructs
separators for the slice domains in DCKMO §4.2 (doi:10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The lattice edges across the specified row whose columns lie in
the closed interval. -/
def crossesRowInterval (y l r : ℤ) (u v : Lattice) : Prop :=
  u.1 = v.1 ∧ u.1 ∈ Icc l r ∧
    ((u.2 = y ∧ v.2 = y + 1) ∨ (v.2 = y ∧ u.2 = y + 1))

private theorem crossesRowInterval_comm {y l r : ℤ} {u v : Lattice} :
    crossesRowInterval y l r u v ↔ crossesRowInterval y l r v u := by
  simp only [crossesRowInterval]
  constructor <;> intro h <;> exact ⟨h.1.symm, h.1 ▸ h.2.1, h.2.2.symm⟩

private theorem exists_maximal_row_interval {V : Set Lattice} (hV : V.Finite)
    {y x : ℤ} (hx : (x, y) ∈ V) (hx' : (x, y + 1) ∈ V) :
    ∃ l r : ℤ, x ∈ Icc l r ∧
      (∀ z ∈ Icc l r, (z, y) ∈ V ∧ (z, y + 1) ∈ V) ∧
      ¬ ((l - 1, y) ∈ V ∧ (l - 1, y + 1) ∈ V) ∧
      ¬ ((r + 1, y) ∈ V ∧ (r + 1, y + 1) ∈ V) := by
  let S : Set ℤ := {z | (z, y) ∈ V ∧ (z, y + 1) ∈ V}
  have hS : S.Finite := (hV.preimage (f := fun j : ℤ => (j, y))
    (fun _ _ _ _ he => congrArg Prod.fst he)).subset (fun _ hz => hz.1)
  let L : Set ℤ := {z | z ≤ x ∧ Icc z x ⊆ S}
  let R : Set ℤ := {z | x ≤ z ∧ Icc x z ⊆ S}
  have hxL : x ∈ L := ⟨le_rfl, by simpa using (show x ∈ S from ⟨hx, hx'⟩)⟩
  have hxR : x ∈ R := ⟨le_rfl, by simpa using (show x ∈ S from ⟨hx, hx'⟩)⟩
  obtain ⟨l, hl, hmin⟩ := Set.exists_min_image L id
    (hS.subset fun z hz => hz.2 ⟨le_rfl, hz.1⟩) ⟨x, hxL⟩
  obtain ⟨r, hr, hmax⟩ := Set.exists_max_image R id
    (hS.subset fun z hz => hz.2 ⟨hz.1, le_rfl⟩) ⟨x, hxR⟩
  refine ⟨l, r, ⟨hl.1, hr.1⟩, fun z hz => ?_, ?_, ?_⟩
  · by_cases h : z ≤ x
    · exact hl.2 ⟨hz.1, h⟩
    · exact hr.2 ⟨le_of_not_ge h, hz.2⟩
  · intro h
    have h' : l - 1 ∈ L := by
      refine ⟨by have := hl.1; omega, ?_⟩
      intro z hz
      by_cases hzl : z = l - 1
      · exact hzl.symm ▸ h
      · exact hl.2 ⟨by have := hz.1; omega, hz.2⟩
    have hn := hmin (l - 1) h'
    change l ≤ l - 1 at hn
    omega
  · intro h
    have h' : r + 1 ∈ R := by
      refine ⟨by have := hr.1; omega, ?_⟩
      intro z hz
      by_cases hzr : z = r + 1
      · exact hzr.symm ▸ h
      · exact hr.2 ⟨hz.1, by have := hz.2; omega⟩
    have hn := hmax (r + 1) h'
    change r + 1 ≤ r at hn
    omega

private theorem row_interval_endpoints_mem_support {a : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsTrail) {y l r : ℤ} (hlr : l ≤ r)
    (h : ∀ z ∈ Icc l r, (z, y) ∈ latticeCycleInterior γ ∧ (z, y + 1) ∈ latticeCycleInterior γ)
    (hl : ¬ ((l - 1, y) ∈ latticeCycleInterior γ ∧ (l - 1, y + 1) ∈ latticeCycleInterior γ))
    (hr : ¬ ((r + 1, y) ∈ latticeCycleInterior γ ∧ (r + 1, y + 1) ∈ latticeCycleInterior γ)) :
    (l - 1, y) ∈ γ.support ∧ (r, y) ∈ γ.support := by
  obtain ⟨hl₀, hl₁⟩ := h l ⟨le_rfl, hlr⟩
  obtain ⟨hr₀, hr₁⟩ := h r ⟨hlr, le_rfl⟩
  have hleft (t : ℤ) (hnot : (l - 1, t) ∉ latticeCycleInterior γ)
      (hin : (l, t) ∈ latticeCycleInterior γ) : rightDualSide (l - 1, t) ∈ γ.edges :=
    (latticeCycleInterior_rightSide_iff γ hγ _).mp (Or.inr
      ⟨hnot, by simpa only [east, sub_add_cancel] using hin⟩)
  have hright (t : ℤ) (hin : (r, t) ∈ latticeCycleInterior γ)
      (hnot : (r + 1, t) ∉ latticeCycleInterior γ) : rightDualSide (r, t) ∈ γ.edges :=
    (latticeCycleInterior_rightSide_iff γ hγ _).mp (Or.inl ⟨hin, hnot⟩)
  constructor
  · by_cases h₀ : (l - 1, y) ∈ latticeCycleInterior γ
    · simpa only [add_sub_cancel_right] using
        γ.fst_mem_support_of_mem_edges (hleft (y + 1) (fun h₁ => hl ⟨h₀, h₁⟩) hl₁)
    · exact γ.snd_mem_support_of_mem_edges (hleft y h₀ hl₀)
  · by_cases h₀ : (r + 1, y) ∈ latticeCycleInterior γ
    · simpa only [add_sub_cancel_right] using
        γ.fst_mem_support_of_mem_edges (hright (y + 1) hr₁ (fun h₁ => hr ⟨h₀, h₁⟩))
    · exact γ.snd_mem_support_of_mem_edges (hright y hr₀ h₀)

private theorem not_iff_or (P Q : Prop) : (¬ (P ↔ Q)) ↔ (P ∧ ¬ Q) ∨ (¬ P ∧ Q) := by
  classical
  tauto

private theorem row_separator_of_closed_trail {a b : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsTrail) (δ : latticeGraph.Walk b b) (hδ : δ.IsTrail)
    (rest : List (Sym2 Lattice)) (hrest : rest ⊆ γ.edges) {l r y : ℤ}
    (hδedges : ∀ e : Sym2 Lattice, e ∈ δ.edges ↔
      e ∈ rest ∨ ∃ z ∈ Icc l r, e = upperDualSide (z, y)) :
    ∀ {u v : Lattice}, u ∈ latticeCycleInterior γ → v ∈ latticeCycleInterior γ →
      latticeGraph.Adj u v → ((¬ (u ∈ latticeCycleInterior δ ↔ v ∈ latticeCycleInterior δ)) ↔
        crossesRowInterval y l r u v) := by
  classical
  have hVertical (z : Lattice) (hz : z ∈ latticeCycleInterior γ)
      (hz' : east z ∈ latticeCycleInterior γ) :
      (z ∈ latticeCycleInterior δ ↔ east z ∈ latticeCycleInterior δ) := by
    by_contra hchange
    have he : rightDualSide z ∈ δ.edges :=
      ((not_iff_or _ _).trans (latticeCycleInterior_rightSide_iff δ hδ z)).mp hchange
    rw [hδedges] at he
    rcases he with he | ⟨i, _, he⟩
    · have hh := (latticeCycleInterior_rightSide_iff γ hγ z).mpr (hrest he)
      exact hh.elim (fun h => h.2 hz') (fun h => h.1 hz)
    · simp only [rightDualSide, upperDualSide, Sym2.eq_iff, Prod.ext_iff] at he
      omega
  have hHorizontal (z : Lattice) (hz : z ∈ latticeCycleInterior γ)
      (hz' : north z ∈ latticeCycleInterior γ) :
      (¬ (z ∈ latticeCycleInterior δ ↔ north z ∈ latticeCycleInterior δ)) ↔
        z.2 = y ∧ z.1 ∈ Icc l r := by
    have hn : upperDualSide z ∉ rest := by
      intro he
      have hh := (latticeCycleInterior_upperSide_iff γ hγ z).mpr (hrest he)
      exact hh.elim (fun h => h.2 hz') (fun h => h.1 hz)
    rw [(not_iff_or _ _).trans (latticeCycleInterior_upperSide_iff δ hδ z),
      hδedges, or_iff_right hn]
    constructor
    · rintro ⟨i, hi, he⟩
      have hh : z.1 = i ∧ z.2 = y := by
        simp only [upperDualSide, Sym2.eq_iff, Prod.ext_iff] at he
        omega
      exact ⟨hh.2, hh.1 ▸ hi⟩
    · exact fun ⟨hey, hei⟩ => ⟨z.1, hei, congrArg upperDualSide (Prod.ext rfl hey)⟩
  intro u v hu' hv' huv
  change ColoringAdjacent u v at huv
  rcases huv with rfl | he | rfl | he
  · exact iff_of_false (fun h => h (hVertical u hu' hv')) (fun h => by
      have he : u.1 = u.1 + 1 := h.1
      omega)
  · subst u
    exact iff_of_false (fun h => h (hVertical v hv' hu').symm) (fun h => by
      have he : v.1 + 1 = v.1 := h.1
      omega)
  · rw [hHorizontal u hu' hv']
    constructor
    · exact fun ⟨he, hi⟩ => ⟨rfl, hi, Or.inl ⟨he, congrArg (· + 1) he⟩⟩
    · rintro ⟨_, hi, h | h⟩
      · exact ⟨h.1, hi⟩
      · have he : u.2 + 1 = y := h.1
        omega
  · subst u
    rw [crossesRowInterval_comm, iff_comm (a := north v ∈ latticeCycleInterior δ),
      hHorizontal v hv' hu']
    constructor
    · exact fun ⟨he, hi⟩ => ⟨rfl, hi, Or.inl ⟨he, congrArg (· + 1) he⟩⟩
    · rintro ⟨_, hi, h | h⟩
      · exact ⟨h.1, hi⟩
      · have he : v.2 + 1 = y := h.1
        omega

/-- A maximal interval of adjacent cells across a row cut separates a
cycle interior. A step changes sides exactly when it crosses the
interval. -/
theorem exists_separator_across_row {a : Lattice} (γ : latticeGraph.Walk a a)
    (hγ : γ.IsCycle) {y x : ℤ} (hx : (x, y) ∈ latticeCycleInterior γ)
    (hx' : (x, y + 1) ∈ latticeCycleInterior γ) :
    ∃ l r : ℤ, x ∈ Icc l r ∧
      (∀ z ∈ Icc l r, (z, y) ∈ latticeCycleInterior γ ∧ (z, y + 1) ∈ latticeCycleInterior γ) ∧
      ∃ side : Set Lattice, ∀ {u v : Lattice},
        u ∈ latticeCycleInterior γ → v ∈ latticeCycleInterior γ → latticeGraph.Adj u v →
        ((¬ (u ∈ side ↔ v ∈ side)) ↔ crossesRowInterval y l r u v) := by
  classical
  obtain ⟨l, r, hxr, h, hl, hr⟩ :=
    exists_maximal_row_interval (latticeCycleInterior_finite γ) hx hx'
  have hlr := hxr.1.trans hxr.2
  obtain ⟨hu, hv⟩ := row_interval_endpoints_mem_support γ hγ.isTrail hlr h hl hr
  let p := γ.rotate (l - 1, y) hu
  have hp : (r, y) ∈ p.support := (γ.mem_support_rotate_iff _ hu).mpr hv
  let q := p.takeUntil (r, y) hp
  have hq : q.IsTrail := (hγ.isTrail.rotate hu).takeUntil hp
  have hqγ : q.edges ⊆ γ.edges := fun _ he =>
    (γ.rotate_edges _ hu).perm.mem_iff.mp (p.edges_takeUntil_subset_edges hp he)
  let θ := stripRowPath (a := (l - 1, y)) (b := (r, y)) (by omega) rfl
  have hθtrail : θ.IsTrail := (stripRowPath_isPath _ _).isTrail
  have hθ (e : Sym2 Lattice) :
      e ∈ θ.edges ↔ ∃ z ∈ Icc l r, e = upperDualSide (z, y) := by
    change e ∈ (stripRowPath (a := (l - 1, y)) (b := (r, y)) _ rfl).edges ↔ _
    rw [mem_stripRowPath_edges]
    constructor
    · rintro ⟨i, hi, hir, rfl⟩
      exact ⟨i + 1, ⟨by omega, by omega⟩, by simp [upperDualSide]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i - 1, by have := hi.1; omega, by have := hi.2; omega, by simp [upperDualSide]⟩
  let δ := q.append θ.reverse
  have hδ : δ.IsTrail := by
    apply (Walk.isTrail_append _ _).mpr
    refine ⟨hq, hθtrail.reverse, List.disjoint_left.mpr ?_⟩
    intro e he he'
    rw [Walk.edges_reverse, List.mem_reverse, hθ] at he'
    obtain ⟨z, hz, rfl⟩ := he'
    have hh := (latticeCycleInterior_upperSide_iff γ hγ.isTrail (z, y)).mpr (hqγ he)
    obtain ⟨hz₀, hz₁⟩ := h z hz
    exact hh.elim (fun ho => ho.2 hz₁) (fun ho => ho.1 hz₀)
  have hδedges (e : Sym2 Lattice) :
      e ∈ δ.edges ↔ e ∈ q.edges ∨ ∃ z ∈ Icc l r, e = upperDualSide (z, y) := by
    simp only [δ, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse, hθ]
  exact ⟨l, r, hxr, h, latticeCycleInterior δ,
    row_separator_of_closed_trail γ hγ.isTrail δ hδ q.edges hqγ hδedges⟩

private theorem walk_value_eq_of_darts {X Y : Type*} {G : SimpleGraph X} {u v : X}
    (w : G.Walk u v) (f : X → Y)
    (hf : ∀ d ∈ w.darts, f d.fst = f d.snd) : f u = f v := by
  induction w with
  | nil => rfl
  | @cons a b c hab p ih =>
    have he : f a = f b := hf ⟨(a, b), hab⟩ (by simp)
    exact he.trans (ih fun d hd => hf d (by simp [hd]))

private theorem exists_first_crossing_edge {X : Type*} {G : SimpleGraph X} {u v : X}
    (w : G.Walk u v) (P : X → X → Prop) (h : ∃ d ∈ w.darts, P d.fst d.snd) :
    ∃ (x y : X) (p : G.Walk u x) (hxy : G.Adj x y) (q : G.Walk y v),
      w = p.append (.cons hxy q) ∧ P x y ∧ ∀ d ∈ p.darts, ¬ P d.fst d.snd := by
  classical
  induction w with
  | nil => simp at h
  | @cons a b c hab w ih =>
    by_cases he : P a b
    · exact ⟨a, b, .nil, hab, w, by simp, he, by simp⟩
    · obtain ⟨d, hd, hdP⟩ := h
      have hd' : d ∈ w.darts := (List.mem_cons.mp hd).resolve_left (fun h' => by cases h'; exact he hdP)
      obtain ⟨x, y, p, hxy, q, rfl, hP, hp⟩ := ih ⟨d, hd', hdP⟩
      refine ⟨x, y, .cons hab p, hxy, q, rfl, hP, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact he
      · exact hp d hd

private theorem walk_support_pred_of_darts {X : Type*} {G : SimpleGraph X} {u v : X}
    (w : G.Walk u v) (P : X → Prop) (hu : P u) (h : ∀ d ∈ w.darts, P d.snd) :
    ∀ x ∈ w.support, P x := by
  rw [← Walk.cons_map_snd_darts]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hu
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact h d hd

private theorem walk_dart_target_mem_support {X : Type*} {G : SimpleGraph X} {u v : X}
    (w : G.Walk u v) {d : G.Dart} (hd : d ∈ w.darts) : d.snd ∈ w.support := by
  rw [← Walk.cons_map_snd_darts]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d, hd, rfl⟩)

private theorem reachable_in_graph_map {X Y : Type*} {G : SimpleGraph X} (f : X → Y)
    {u v : X} (h : G.Reachable u v) : (G.map f).Reachable (f u) (f v) := by
  classical
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .rfl
  | @cons a b c hab _ ih =>
    by_cases he : f a = f b
    · exact he.symm ▸ ih
    · exact (SimpleGraph.map_adj_apply' (f := f) hab he).reachable.trans ih

private theorem exists_walk_through_fixed_class {X Y : Type*} {G : SimpleGraph X} (f : X → Y)
    (above : Y → Prop) {A B : Y} (p : (G.map f).Walk A B) (hp : p.IsPath)
    (hA : ¬ above A) (hB : above B)
    (hskip : ∀ Z, above Z → ¬ (G.map f).Adj A Z)
    (hsep : ∀ {C D}, (G.map f).Adj C D → ∃ side : Y → Prop,
      (¬ (side C ↔ side D)) ∧ ∀ {c d}, (G.map f).Adj c d →
        ¬ (side c ↔ side d) → (c = C ∧ d = D) ∨ (d = C ∧ c = D)) :
    ∃ C : Y, (¬ above C) ∧ (∃ D, above D ∧ (G.map f).Adj C D) ∧
      ∀ {u v : X}, f u = A → f v = B → ∀ w : G.Walk u v,
        ∃ (x y u' v' : X) (q : G.Walk x y),
          G.Adj u' x ∧ G.Adj y v' ∧ f u' ≠ C ∧ ¬ above (f u') ∧ above (f v') ∧
          ∀ z ∈ q.support, z ∈ w.support ∧ f z = C := by
  classical
  let Q := G.map f
  have hhit : ∃ d ∈ p.darts, above d.snd := by
    by_contra hn
    exact (walk_support_pred_of_darts p (fun x => ¬ above x) hA
      (fun d hd hd' => hn ⟨d, hd, hd'⟩) B p.end_mem_support) hB
  obtain ⟨C, D, p₀, hCD, p₁, hsplit, hD, hbefore⟩ :=
    exists_first_crossing_edge p (fun _ d => above d) hhit
  have hbefore' := walk_support_pred_of_darts p₀ (fun c => ¬ above c) hA hbefore
  have hC := hbefore' C p₀.end_mem_support
  have hCne : A ≠ C := fun he => hskip D hD (he.symm ▸ hCD)
  have hafter : C ∉ p₁.support := by
    have hp' := hp.support_nodup
    rw [hsplit, Walk.support_append, Walk.support_cons, List.tail_cons] at hp'
    exact (List.disjoint_left.mp (List.nodup_append'.mp hp').2.2 p₀.end_mem_support)
  have start_side (E : Y) (hE : above E) (s : Y → Prop)
      (hs : ∀ {c d}, Q.Adj c d → ¬ (s c ↔ s d) → (c = C ∧ d = E) ∨ (d = C ∧ c = E)) :
      s A = s C := by
    apply walk_value_eq_of_darts p₀ s
    intro d hd
    apply propext
    by_contra hcontra
    rcases hs d.adj hcontra with ⟨_, he⟩ | ⟨_, he⟩
    · exact hbefore d hd (he ▸ hE)
    · exact hbefore' d.fst (p₀.dart_fst_mem_support_of_mem_darts hd) (he ▸ hE)
  refine ⟨C, hC, ⟨D, hD, hCD⟩, ?_⟩
  intro u v hu hv w
  let P (a b : X) : Prop := (f a = C ∧ above (f b)) ∨ (f b = C ∧ above (f a))
  have agree_before {a b : X} (q : G.Walk a b) (E : Y) (hE : above E) (s : Y → Prop)
      (hs : ∀ {c d}, Q.Adj c d → ¬ (s c ↔ s d) → (c = C ∧ d = E) ∨ (d = C ∧ c = E))
      (hq : ∀ d ∈ q.darts, ¬ P d.fst d.snd) :
      s (f a) = s (f b) := by
    apply walk_value_eq_of_darts q (s ∘ f)
    intro d hd
    by_cases he : f d.fst = f d.snd
    · exact congrArg s he
    · apply propext
      by_contra hcontra
      rcases hs (SimpleGraph.map_adj_apply' d.adj he) hcontra with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hq d hd (Or.inl ⟨ha, hb ▸ hE⟩)
      · exact hq d hd (Or.inr ⟨ha, hb ▸ hE⟩)
  have hPw : ∃ d ∈ w.darts, P d.fst d.snd := by
    obtain ⟨s, hs, hedge⟩ := hsep hCD
    have hEnd : s D = s B := by
      apply walk_value_eq_of_darts p₁ s
      intro d hd
      apply propext
      by_contra hcontra
      rcases hedge d.adj hcontra with ⟨he, _⟩ | ⟨he, _⟩
      · exact hafter (he ▸ p₁.dart_fst_mem_support_of_mem_darts hd)
      · exact hafter (he ▸ walk_dart_target_mem_support p₁ hd)
    by_contra hn
    have h := agree_before w D hD s hedge (fun d hd hP => hn ⟨d, hd, hP⟩)
    rw [hu, hv, start_side D hD s hedge, ← hEnd] at h
    exact hs (iff_of_eq h)
  obtain ⟨y, v', q, hyv, tail, hw, hP, hq⟩ := exists_first_crossing_edge w P hPw
  have hExit : f y = C ∧ above (f v') := by
    rcases hP with h | ⟨hv', hy⟩
    · exact h
    · have hn : f y ≠ f v' := by
        intro he
        exact hC (hv' ▸ he ▸ hy)
      have hcv : f v' = C := hv'
      obtain ⟨s, hs, hedge⟩ := hsep
        (show Q.Adj C (f y) from hcv ▸ SimpleGraph.map_adj_apply' hyv.symm hn.symm)
      have he := agree_before q (f y) hy s hedge hq
      rw [hu, start_side _ hy s hedge] at he
      exact (hs (iff_of_eq he)).elim
  let U (z : X) : Prop := f z = C
  have hLeave : ∃ d ∈ q.reverse.darts, ¬ U d.snd := by
    by_contra hn
    have h := walk_support_pred_of_darts q.reverse U hExit.1
      (fun d hd => not_not.mp (fun hnot => hn ⟨d, hd, hnot⟩))
    exact hCne (hu.symm.trans (h u q.reverse.end_mem_support))
  obtain ⟨x, u', q', hxu, rest, hrev, hn, hstay⟩ :=
    exists_first_crossing_edge q.reverse (fun _ b => ¬ U b) hLeave
  have hbelow : ¬ above (f u') := by
    intro habove
    have hx : f x = C := walk_support_pred_of_darts q' U hExit.1
      (fun d hd => not_not.mp (hstay d hd)) x q'.end_mem_support
    have hdRev : (⟨(x, u'), hxu⟩ : G.Dart) ∈ q.reverse.darts := by
      rw [hrev, Walk.darts_append, Walk.darts_cons]
      exact List.mem_append.mpr (Or.inr (by simp))
    have hd : (⟨(u', x), hxu.symm⟩ : G.Dart) ∈ q.darts :=
      Walk.mem_darts_reverse.mp hdRev
    exact hq _ hd (Or.inr ⟨hx, habove⟩)
  refine ⟨x, y, u', v', q'.reverse, hxu.symm, hyv, hn, hbelow, hExit.2, ?_⟩
  intro z hz
  have hz' : z ∈ q'.support := by simpa only [Walk.support_reverse, List.mem_reverse] using hz
  have hzq : z ∈ q.support := by
    rw [← List.mem_reverse, ← Walk.support_reverse, hrev, Walk.mem_support_append_iff]
    exact Or.inl hz'
  refine ⟨?_, walk_support_pred_of_darts q' U hExit.1
    (fun d hd => not_not.mp (hstay d hd)) z hz'⟩
  rw [hw, Walk.mem_support_append_iff]
  exact Or.inl hzq

private def sliceBand (s t : ℤ) (x : Lattice) : ℕ :=
  if x.2 < s then 0 else if x.2 ≤ t then 1 else 2

private theorem sliceBand_zero {s t : ℤ} {x : Lattice} :
    sliceBand s t x = 0 ↔ x.2 < s := by
  by_cases h : x.2 < s
  · simp [sliceBand, h]
  · by_cases ht : x.2 ≤ t <;> simp [sliceBand, h, ht]

private theorem sliceBand_middle {s t : ℤ} {x : Lattice} :
    sliceBand s t x = 1 ↔ x.2 ∈ Icc s t := by
  by_cases h : x.2 < s
  · simp [sliceBand, h, Set.mem_Icc, not_le_of_gt h]
  · by_cases ht : x.2 ≤ t
    · simp [sliceBand, h, ht, Set.mem_Icc, le_of_not_gt h]
    · simp [sliceBand, h, ht, Set.mem_Icc]

private theorem sliceBand_upper {s t : ℤ} (hst : s ≤ t) {x : Lattice} :
    sliceBand s t x = 2 ↔ t < x.2 := by
  by_cases h : x.2 < s <;> by_cases ht : x.2 ≤ t <;>
    simp [sliceBand, h, ht] <;> omega

private theorem sliceBand_range (s t : ℤ) (x : Lattice) : sliceBand s t x ≤ 2 := by
  unfold sliceBand
  split_ifs <;> omega

private theorem lattice_adj_rows {x y : Lattice} (h : latticeGraph.Adj x y) :
    x.2 = y.2 ∨ y = north x ∨ x = north y := by
  change ColoringAdjacent x y at h
  rcases h with rfl | he | he | he
  · exact Or.inl rfl
  · subst x
    exact Or.inl rfl
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr he.symm)

private theorem lattice_adj_row_sub_le_one {x y : Lattice} (h : latticeGraph.Adj x y) :
    x.2 ≤ y.2 + 1 ∧ y.2 ≤ x.2 + 1 := by
  rcases lattice_adj_rows h with he | rfl | rfl
  · omega
  · change x.2 ≤ x.2 + 1 + 1 ∧ x.2 + 1 ≤ x.2 + 1
    omega
  · change y.2 + 1 ≤ y.2 + 1 ∧ y.2 ≤ y.2 + 1 + 1
    omega

private theorem sliceBand_step {s t : ℤ} (hst : s ≤ t) {x y : Lattice}
    (h : latticeGraph.Adj x y) (hne : sliceBand s t x ≠ sliceBand s t y) :
    sliceBand s t x + 1 = sliceBand s t y ∨ sliceBand s t y + 1 = sliceBand s t x := by
  have hxy := lattice_adj_row_sub_le_one h
  unfold sliceBand at *
  split_ifs at * <;> omega

private def sliceGraph (V : Set Lattice) (s t : ℤ) : SimpleGraph V where
  Adj u v := latticeGraph.Adj u.1 v.1 ∧ sliceBand s t u.1 = sliceBand s t v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => latticeGraph.loopless.irrefl _ h.1⟩

private def componentBand {V : Set Lattice} (s t : ℤ) : (sliceGraph V s t).ConnectedComponent → ℕ :=
  ConnectedComponent.lift (fun u => sliceBand s t u.1) fun _ _ p _ =>
    walk_value_eq_of_darts p (fun u : V => sliceBand s t u.1) (fun d _ => d.adj.2)

private theorem componentBand_mk {V : Set Lattice} {s t : ℤ} (u : V) :
    componentBand s t ((sliceGraph V s t).connectedComponentMk u) = sliceBand s t u.1 := rfl

private theorem sliceGraph_row_connected {V : Set Lattice} {s t y l r : ℤ}
    (h : ∀ z ∈ Icc l r, (z, y) ∈ V) {x x' : ℤ} (hx : x ∈ Icc l r) (hx' : x' ∈ Icc l r) :
    (sliceGraph V s t).connectedComponentMk ⟨(x, y), h x hx⟩ =
      (sliceGraph V s t).connectedComponentMk ⟨(x', y), h x' hx'⟩ := by
  have reach {a b : ℤ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a ≤ b) :
      (sliceGraph V s t).Reachable ⟨(a, y), h a ha⟩ ⟨(b, y), h b hb⟩ := by
    let p := stripRowPath (a := (a, y)) (b := (b, y)) hab rfl
    have hrow (z : Lattice) (hz : z ∈ p.support) :
        z.1 ∈ Icc a b ∧ z.2 = y :=
      (mem_stripRowPath_support (a := (a, y)) (b := (b, y)) hab rfl z).mp hz
    have hp (z : Lattice) (hz : z ∈ p.support) : z ∈ V := by
      obtain ⟨⟨hz₁, hz₂⟩, hz₃⟩ := hrow z hz
      exact (Prod.ext rfl hz₃.symm : (z.1, y) = z) ▸ h z.1 ⟨ha.1.trans hz₁, hz₂.trans hb.2⟩
    let q := p.induce V hp
    have hq (z : V) (hz : z ∈ q.support) : z.1.2 = y := by
      rw [Walk.support_induce] at hz
      exact (hrow z.1 ((List.mem_attachWith hp z).mp hz)).2
    refine ⟨q.transfer (sliceGraph V s t) ?_⟩
    intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hadj := q.edges_subset_edgeSet he
      have hu := hq u (q.fst_mem_support_of_mem_edges he)
      have hv := hq v (q.snd_mem_support_of_mem_edges he)
      exact ⟨hadj, by simp only [sliceBand, hu, hv]⟩
  by_cases hxx : x ≤ x'
  · exact ConnectedComponent.sound (reach hx hx' hxx)
  · exact (ConnectedComponent.sound (reach hx' hx (le_of_not_ge hxx))).symm

private theorem exists_separator_of_north_component_edge {a : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle) {s t : ℤ}
    {p : Lattice} (hp : p ∈ latticeCycleInterior γ) (hp' : north p ∈ latticeCycleInterior γ)
    (hband : sliceBand s t p ≠ sliceBand s t (north p)) :
    let V := latticeCycleInterior γ
    let H := sliceGraph V s t
    let f := H.connectedComponentMk
    let C := f ⟨p, hp⟩
    let D := f ⟨north p, hp'⟩
    ∃ side : H.ConnectedComponent → Prop, (¬ (side C ↔ side D)) ∧
      ∀ {u v : V}, latticeGraph.Adj u.1 v.1 → ¬ (side (f u) ↔ side (f v)) →
        (f u = C ∧ f v = D) ∨ (f v = C ∧ f u = D) := by
  intro V H f C D
  have hp₀ : (p.1, p.2) ∈ V := hp
  have hp₁ : (p.1, p.2 + 1) ∈ V := hp'
  obtain ⟨l, r, hx, hinterval, U, hU⟩ := exists_separator_across_row γ hγ hp₀ hp₁
  have hrow₀ (z : ℤ) (hz : z ∈ Icc l r) : (z, p.2) ∈ V := (hinterval z hz).1
  have hrow₁ (z : ℤ) (hz : z ∈ Icc l r) : (z, p.2 + 1) ∈ V := (hinterval z hz).2
  let side : H.ConnectedComponent → Prop := ConnectedComponent.lift (fun u : V => u.1 ∈ U)
    (fun _ _ w _ => walk_value_eq_of_darts w (fun u : V => u.1 ∈ U) fun d _ => propext <| by
      by_contra he
      have hcut := (hU d.fst.2 d.snd.2 d.adj.1).mp he
      have hc := d.adj.2
      rcases hcut.2.2 with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · simp only [sliceBand, h₀, h₁, north] at hc hband
        exact hband hc
      · simp only [sliceBand, h₀, h₁, north] at hc hband
        exact hband hc.symm)
  refine ⟨side, (hU hp hp' (Or.inr (Or.inr (Or.inl rfl)))).mpr
    ⟨rfl, hx, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  intro u v huv hflip
  have hcut := (hU u.2 v.2 huv).mp hflip
  have hlow {z : V} (hz : z.1.1 ∈ Icc l r) (he : z.1.2 = p.2) : f z = C := by
    have he' : (⟨(z.1.1, p.2), hrow₀ z.1.1 hz⟩ : V) = z :=
      Subtype.ext (Prod.ext rfl he.symm)
    exact he' ▸ sliceGraph_row_connected hrow₀ hz hx
  have hhigh {z : V} (hz : z.1.1 ∈ Icc l r) (he : z.1.2 = p.2 + 1) : f z = D := by
    have he' : (⟨(z.1.1, p.2 + 1), hrow₁ z.1.1 hz⟩ : V) = z :=
      Subtype.ext (Prod.ext rfl he.symm)
    exact he' ▸ sliceGraph_row_connected hrow₁ hz hx
  have hv : v.1.1 ∈ Icc l r := hcut.1 ▸ hcut.2.1
  exact hcut.2.2.elim
    (fun h => Or.inl ⟨hlow hcut.2.1 h.1, hhigh hv h.2⟩)
    (fun h => Or.inr ⟨hlow hv h.1, hhigh hcut.2.1 h.2⟩)

private theorem exists_slice_component_separator {a : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle) (s t : ℤ) :
    let V := latticeCycleInterior γ
    let H := sliceGraph V s t
    let f := H.connectedComponentMk
    let Q := (latticeGraph.induce V).map f
    ∀ {C D : H.ConnectedComponent}, Q.Adj C D → ∃ side : H.ConnectedComponent → Prop,
      (¬ (side C ↔ side D)) ∧ ∀ {c d}, Q.Adj c d → ¬ (side c ↔ side d) →
        (c = C ∧ d = D) ∨ (d = C ∧ c = D) := by
  intro V H f Q C D hCD
  obtain ⟨hne, u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj' f (latticeGraph.induce V) C D).mp hCD
  have hband : sliceBand s t u.1 ≠ sliceBand s t v.1 :=
    fun he => hne (ConnectedComponent.sound (show H.Adj u v from ⟨huv, he⟩).reachable)
  have h : ∃ side : H.ConnectedComponent → Prop, (¬ (side (f u) ↔ side (f v))) ∧
      ∀ {x y : V}, latticeGraph.Adj x.1 y.1 → ¬ (side (f x) ↔ side (f y)) →
        (f x = f u ∧ f y = f v) ∨ (f y = f u ∧ f x = f v) := by
    rcases lattice_adj_rows (show latticeGraph.Adj u.1 v.1 from huv) with hd | hd | hd
    · exact (hband (by simp only [sliceBand, hd])).elim
    · have hvn : north u.1 ∈ V := hd ▸ v.2
      have hv : v = (⟨north u.1, hvn⟩ : V) := Subtype.ext hd
      rw [hv] at hband ⊢
      exact exists_separator_of_north_component_edge γ hγ u.2 hvn hband
    · have hun : north v.1 ∈ V := hd ▸ u.2
      have hu : u = (⟨north v.1, hun⟩ : V) := Subtype.ext hd
      rw [hu] at hband ⊢
      obtain ⟨U, hUd, hU⟩ := exists_separator_of_north_component_edge γ hγ v.2 hun hband.symm
      exact ⟨U, fun h => hUd h.symm, fun h' he => (hU h' he).elim
        (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  obtain ⟨U, hU₀, hU₁⟩ := h
  refine ⟨U, hU₀, fun hc hd => ?_⟩
  obtain ⟨_, x, y, hxy, rfl, rfl⟩ := hc
  exact hU₁ hxy hd

/-- Once the two terminal faces have been fixed, one connected component
of the slice contains a crossing taken from every walk between the
terminals. The two terminals lie below and above the slice. -/
theorem exists_fixed_clipped_cycle_crossed_by_all_walks {a : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle) (l r : ℤ) {s t : ℤ} (hst : s ≤ t)
    (hwidth : ∀ z ∈ latticeCycleInterior γ, z.1 ∈ Ioc l r) :
    let V := latticeCycleInterior γ
    let T := V ∩ rectangularPrimalCells l r (s - 1) t
    ∀ {u v : V}, u.1.2 < s → t < v.1.2 →
      ∃ (c : (latticeGraph.induce T).ConnectedComponent)
        (b : Lattice) (δ : latticeGraph.Walk b b),
        δ.IsCycle ∧ latticeCycleInterior δ = Subtype.val '' c.supp ∧
        ∀ w : (latticeGraph.induce V).Walk u v, ∃ (x y : V) (p : (latticeGraph.induce V).Walk x y),
          x.1.2 = s ∧ y.1.2 = t ∧
          ∀ z ∈ p.support, z ∈ w.support ∧ z.1 ∈ latticeCycleInterior δ := by
  classical
  intro V T u v hu hv
  let G := latticeGraph.induce V
  let H := sliceGraph V s t
  let f := H.connectedComponentMk
  let Q := G.map f
  let above (C : H.ConnectedComponent) := componentBand s t C = 2
  have bandStep {C D : H.ConnectedComponent} (hCD : Q.Adj C D) :
      componentBand s t C + 1 = componentBand s t D ∨
        componentBand s t D + 1 = componentBand s t C := by
    obtain ⟨hne, x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj' f G C D).mp hCD
    have he : sliceBand s t x.1 ≠ sliceBand s t y.1 :=
      fun he => hne (ConnectedComponent.sound (show H.Adj x y from ⟨hxy, he⟩).reachable)
    exact sliceBand_step hst hxy he
  have hA : componentBand s t (f u) = 0 := sliceBand_zero.mpr hu
  have hB : above (f v) := sliceBand_upper hst |>.mpr hv
  have hskip (C : H.ConnectedComponent) (hC : above C) : ¬ Q.Adj (f u) C := by
    intro h
    have hstep := bandStep h
    change componentBand s t C = 2 at hC
    omega
  obtain ⟨p⟩ := reachable_in_graph_map f (latticeCycleInterior_preconnected γ hγ u v)
  obtain ⟨C, hC, ⟨D, hD, hCD⟩, hw⟩ :=
    exists_walk_through_fixed_class f above p.toPath.1 p.toPath.2
      (fun h => by change componentBand s t (f u) = 2 at h; omega) hB hskip
      (exists_slice_component_separator γ hγ s t)
  have hCband : componentBand s t C = 1 := by
    have hstep := bandStep hCD
    change componentBand s t D = 2 at hD
    have hrange : componentBand s t C ≤ 2 :=
      C.ind (fun z => sliceBand_range s t z.1)
    omega
  have hzband (z : V) (hz : f z = C) : z.1.2 ∈ Icc s t := by
    apply sliceBand_middle.mp
    change componentBand s t (f z) = 1
    rwa [hz]
  let j : C.toSimpleGraph →g latticeGraph.induce T :=
    ⟨fun z => ⟨z.1.1, ⟨z.1.2, hwidth _ z.1.2, by
      have hz := (hzband z.1 z.2).1
      omega,
      (hzband z.1 z.2).2⟩⟩, fun {_ _} ha => ha.1⟩
  obtain ⟨z₀, hz₀⟩ := C.nonempty_supp
  let c := (latticeGraph.induce T).connectedComponentMk (j ⟨z₀, hz₀⟩)
  obtain ⟨b, δ, hδ, hδint, _⟩ := exists_clipped_component_cycle γ hγ l r (s - 1) t c
  have hzδ (z : V) (hz : f z = C) : z.1 ∈ latticeCycleInterior δ := by
    rw [hδint]
    have hp := (C.connected_toSimpleGraph.preconnected ⟨z, hz⟩ ⟨z₀, hz₀⟩).map j
    exact ⟨j ⟨z, hz⟩, ConnectedComponent.sound hp, rfl⟩
  refine ⟨c, b, δ, hδ, hδint, fun w => ?_⟩
  obtain ⟨x, y, u', v', q, hux, hyv, hu'ne, hu'below, hv'above, hq⟩ := hw rfl rfl w
  have hxC := (hq x q.start_mem_support).2
  have hyC := (hq y q.end_mem_support).2
  have hu'zero : sliceBand s t u'.1 = 0 := by
    have hne : sliceBand s t u'.1 ≠ sliceBand s t x.1 := by
      intro he
      exact hu'ne ((ConnectedComponent.sound (show H.Adj u' x from ⟨hux, he⟩).reachable).trans hxC)
    have hxband := sliceBand_middle.mpr (hzband x hxC)
    change sliceBand s t u'.1 ≠ 2 at hu'below
    have hrange := sliceBand_range s t u'.1
    omega
  have hv'gt := (sliceBand_upper hst).mp hv'above
  have hu'lt := sliceBand_zero.mp hu'zero
  have hxrow : x.1.2 = s := by
    have h := (hzband x hxC).1
    have h' := (lattice_adj_row_sub_le_one (show latticeGraph.Adj u'.1 x.1 from hux)).2
    omega
  have hyrow : y.1.2 = t := by
    have h := (hzband y hyC).2
    have h' := (lattice_adj_row_sub_le_one (show latticeGraph.Adj y.1 v'.1 from hyv)).2
    omega
  exact ⟨x, y, q, hxrow, hyrow, fun z hz => ⟨(hq z hz).1, hzδ z (hq z hz).2⟩⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
