import SquareIce.RaySpinka.Exploration.NestedSearch

set_option warningAsError true

/-!
# Agreement on the first common domain

In Ray–Spinka, §4.2, Steps 2 and 3, we can locate the first common
domain using the original signed heights. At each restart we subtract
a multiple of six. We check that the two searches and all colours on
the smaller domain are unchanged by these translations.
-/

open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.NestedSearch

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight MaximalDomainSelectionFibre
open MaximalEvenDomain (largestPossible_congr)

variable {D E F G H I : Finset Lattice} {a root : Lattice}
    {hF : FiniteSimplyConnected F} {ha : a ∉ F}
    {x : Height01 D} {y : Height01 E} {u : Height01 G} {w : Height01 H}

/-- We locate the common domain by alternating searches in the two
original heights, with a strictly smaller domain at each restart. -/
inductive Meets (root a : Lattice) :
    {F D E : Finset Lattice} → FiniteSimplyConnected F → a ∉ F →
      Height01 D → Height01 E → Finset Lattice → Prop where
  | common {F D E G : Finset Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
      {x : Height01 D} {y : Height01 E}
      (hy : search root hF ha y = some G)
      {hG : FiniteSimplyConnected G} {haG : a ∉ G}
      (hx : search root hG haG x = some G) : Meets root a hF ha x y G
  | restart {F D E G H I : Finset Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
      {x : Height01 D} {y : Height01 E}
      (hy : search root hF ha y = some G)
      {hG : FiniteSimplyConnected G} {haG : a ∉ G}
      (hx : search root hG haG x = some H) (hlt : H ⊂ G)
      {hH : FiniteSimplyConnected H} {haH : a ∉ H}
      (next : Meets root a hH haH x y I) : Meets root a hF ha x y I

theorem Meets.subset (m : Meets root a hF ha x y I) : I ⊆ F := by
  induction m with
  | @common _ _ _ _ hF ha _ _ hy _ _ _ => exact (largestActual_some hF ha hy).1.1
  | @restart _ _ _ _ _ _ hF ha _ _ hy _ _ _ hlt _ _ _ ih =>
    exact ih.trans (hlt.1.trans (largestActual_some hF ha hy).1.1)

theorem Shift.search_eq (h : Shift x u) (hFD : F ⊆ D) (hFG : F ⊆ G)
    (root : Lattice) (hF : FiniteSimplyConnected F) (ha : a ∉ F) :
    search root hF ha u = search root hF ha x := by
  obtain ⟨k, hk⟩ := h
  refine largestPossible_congr hF ha root (fun _ => True)
    (heightGood (fun r => (6 : ℤ) ∣ r) u) (heightGood (fun r => (6 : ℤ) ∣ r) x) F ?_
  intro v hv
  have he := hk ⟨v, hFG hv⟩
  change extendHeight D x v = u.1 ⟨v, hFG hv⟩ + 6 * k at he
  rw [extendHeight, dif_pos (hFD hv)] at he
  rw [heightGood, dif_pos (hFG hv), heightGood, dif_pos (hFD hv), he, dvd_abs, dvd_abs]
  exact (dvd_add_left (dvd_mul_right (6 : ℤ) k)).symm

theorem Meets.shift (m : Meets root a hF ha x y I)
    (hFD : F ⊆ D) (hFE : F ⊆ E) (hFG : F ⊆ G) (hFH : F ⊆ H)
    (hl : Shift x u) (hr : Shift y w) : Meets root a hF ha u w I := by
  induction m with
  | @common _ _ _ _ hF ha _ _ hy hA haA hx =>
    have sub := (largestActual_some hF ha hy).1.1
    exact .common ((hr.search_eq hFE hFH root hF ha).trans hy)
      ((hl.search_eq (sub.trans hFD) (sub.trans hFG) root hA haA).trans hx)
  | @restart _ _ _ _ _ _ hF ha _ _ hy hA haA hx hlt _ _ _ ih =>
    have sub := (largestActual_some hF ha hy).1.1
    have sub' := hlt.1.trans sub
    exact .restart ((hr.search_eq hFE hFH root hF ha).trans hy)
      ((hl.search_eq (sub.trans hFD) (sub.trans hFG) root hA haA).trans hx) hlt
      (ih (sub'.trans hFD) (sub'.trans hFE) (sub'.trans hFG) (sub'.trans hFH) hl hr)

private lemma Shift.colours_extend (h : Shift x u) (v : Lattice) (hv : v ∈ G) :
    (extendHeight D x v : ZMod 3) = (extendHeight G u v : ZMod 3) := by
  have he : extendHeight G u v = u.1 ⟨v, hv⟩ := by rw [extendHeight, dif_pos hv]
  rw [he]
  exact h.colours ⟨v, hv⟩

/-- On a common domain found from the original heights, the colours in
every complete exploration agree at all vertices. -/
theorem Run.agree (r : Run root a hF ha x y) (hFD : F ⊆ D) (hFE : F ⊆ E)
    (m : Meets root a hF ha x y I) :
    ∀ v ∈ I, (extendHeight D x v : ZMod 3) = (extendHeight E y v : ZMod 3) := by
  induction r generalizing I with
  | noOuter hy =>
    cases m with
    | common hy' _ | restart hy' _ _ _ => rw [hy] at hy'; contradiction
  | noInner hy _ hx =>
    cases m with
    | common hy' hx' | restart hy' hx' _ _ =>
      cases Option.some.inj (hy.symm.trans hy')
      rw [hx] at hx'
      contradiction
  | common hy _ hx _ hl hr =>
    cases m with
    | common hy' _ =>
      cases Option.some.inj (hy.symm.trans hy')
      intro v hv
      exact (hl.colours ⟨v, hv⟩).trans (hr.colours ⟨v, hv⟩).symm
    | restart hy' hx' hlt _ =>
      cases Option.some.inj (hy.symm.trans hy')
      cases Option.some.inj (hx.symm.trans hx')
      exact (hlt.2 (Finset.Subset.refl _)).elim
  | @restart _ _ _ _ H hF ha _ _ hy _ _ _ hx hlt _ _ _ _ hl hr _ ih =>
    cases m with
    | common hy' hx' =>
      cases Option.some.inj (hy.symm.trans hy')
      cases Option.some.inj (hx.symm.trans hx')
      exact (hlt.2 (Finset.Subset.refl _)).elim
    | restart hy' hx' _ next =>
      cases Option.some.inj (hy.symm.trans hy')
      cases Option.some.inj (hx.symm.trans hx')
      have sub := hlt.1.trans (largestActual_some hF ha hy).1.1
      have m' := next.shift (sub.trans hFD) (sub.trans hFE) (Finset.Subset.refl H) hlt.1 hl hr
      intro v hv
      have hvH := next.subset hv
      exact (hl.colours_extend v hvH).trans
        ((ih (Finset.Subset.refl H) hlt.1 m' v hv).trans (hr.colours_extend v (hlt.1 hvH)).symm)

end SquareIce.RaySpinka.NestedSearch
