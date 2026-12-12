import SquareIce.RaySpinka.Geometry.MaximalDomainSelectionFibre

set_option warningAsError true

/-!
# Nested searches at levels divisible by six

We follow the exploration at one vertex in Ray–Spinka, §4.2, Steps 2 and 3.
After a failed attempt with two distinct boundaries we translate each height
by its own boundary level. We keep the full signed restrictions in the
recursion. If the two domains coincide we use one common height.
-/

open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.NestedSearch

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding SignedExteriorSplice MaximalDomainSelectionFibre
open MaximalEvenDomain (bd bd_subset largestPossible_congr)

noncomputable section
variable {D E F G H : Finset Lattice} {a root : Lattice}

theorem height_nonempty (G : Finset Lattice) : Nonempty (Height01 G) :=
  ⟨⟨fun v => height01 v.1, fun v w hv =>
    (isHeight_iff_adjacent height01).mp height01_isHeight v.1 w.1 hv, fun _ _ => rfl⟩⟩

/-- The largest even domain around the root with boundary height in six times
the integers. We return none when there is no such domain. -/
def search (root : Lattice) (hF : FiniteSimplyConnected F) (ha : a ∉ F) (x : Height01 D) :=
  largestActual hF ha root (fun _ => True) (heightGood (fun r => (6 : ℤ) ∣ r) x)

/-- The signed restriction to the new domain, translated to boundary level zero. -/
def Shift (x : Height01 D) (u : Height01 G) : Prop :=
  ∃ k : ℤ, ∀ v : G, extendHeight D x v.1 = u.1 v + 6 * k

theorem shift_splice (hGD : G ⊆ D) (he : EvenBoundary G) (x : Height01 D) (k : ℤ)
    (hk : LevelOnBoundary hGD x (6*k)) (u : Height01 G) :
    Shift (splice hGD he x (6*k) hk u).1 u := by
  refine ⟨k, fun v => ?_⟩
  rw [extendHeight, dif_pos (hGD v.2)]
  change spliceValue x u (6*k) _ = _
  rw [spliceValue, dif_pos v.2]

theorem Shift.colours {x : Height01 D} {u : Height01 G}
    (h : Shift x u) (v : G) : (extendHeight D x v.1 : ZMod 3) = (u.1 v : ZMod 3) := by
  obtain ⟨k, hk⟩ := h
  rw [hk v, Int.cast_add, Int.cast_mul, show ((6 : ℤ) : ZMod 3) = 0 by decide,
    zero_mul, add_zero]

/-- The order concerns the observed boundary only. -/
def Ordered (G : Finset Lattice) (x : Height01 D) (y : Height01 E) : Prop :=
  ∀ v ∈ bd G, |extendHeight D x v| ≤ |extendHeight E y v|

/-- A complete finite exploration for the smaller height x and larger height y.
The two unsuccessful terminal cases distinguish which search failed. A restart
is allowed only on a strictly smaller domain, with the two signed restrictions
at their new boundary levels. -/
inductive Run (root a : Lattice) :
    {F D E : Finset Lattice} → FiniteSimplyConnected F → a ∉ F →
      Height01 D → Height01 E → Prop where
  | noOuter {F D E : Finset Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
      {x : Height01 D} {y : Height01 E}
      (hy : search root hF ha y = none) : Run root a hF ha x y
  | noInner {F D E G : Finset Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
      {x : Height01 D} {y : Height01 E}
      (hy : search root hF ha y = some G) (ho : Ordered G x y)
      {hG : FiniteSimplyConnected G} {haG : a ∉ G}
      (hx : search root hG haG x = none) : Run root a hF ha x y
  | common {F D E G : Finset Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
      {x : Height01 D} {y : Height01 E}
      (hy : search root hF ha y = some G) (ho : Ordered G x y)
      {hG : FiniteSimplyConnected G} {haG : a ∉ G}
      (hx : search root hG haG x = some G)
      (u : Height01 G) (hl : Shift x u) (hr : Shift y u) : Run root a hF ha x y
  | restart {F D E G H : Finset Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
      {x : Height01 D} {y : Height01 E}
      (hy : search root hF ha y = some G) (ho : Ordered G x y)
      {hG : FiniteSimplyConnected G} {haG : a ∉ G}
      (hx : search root hG haG x = some H) (hlt : H ⊂ G)
      {hH : FiniteSimplyConnected H} {haH : a ∉ H}
      {u : Height01 H} {w : Height01 G} (hl : Shift x u) (hr : Shift y w)
      (next : Run root a hH haH u w) : Run root a hF ha x y

private lemma search_eq {x : Height01 D} {u : Height01 F}
    (hFD : F ⊆ D) (heq : ∀ v : F, u.1 v = x.1 ⟨v.1,hFD v.2⟩)
    (hGF : G ⊆ F) (hG : FiniteSimplyConnected G) (haG : a ∉ G) :
    search root hG haG u = search root hG haG x := by
  apply largestPossible_congr hG haG root (fun _ => True)
  intro v hv
  rw [heightGood, dif_pos (hGF hv), heightGood, dif_pos (hFD (hGF hv)), heq]

private lemma restrict_eq {x : Height01 D} {u : Height01 F}
    (hFD : F ⊆ D) (heq : ∀ v : F, u.1 v = x.1 ⟨v.1,hFD v.2⟩)
    (v : Lattice) (hv : v ∈ F) : extendHeight F u v = extendHeight D x v := by
  rw [extendHeight, dif_pos hv, extendHeight, dif_pos (hFD hv), heq]

/-- Removing the exterior signs used to pad the smaller domain preserves
every step of the exploration. -/
theorem Run.restrict {hF : FiniteSimplyConnected F} {ha : a ∉ F}
    {x : Height01 D} {y : Height01 E} {u : Height01 F}
    (r : Run root a hF ha x y) (hFD : F ⊆ D)
    (heq : ∀ v : F, u.1 v = x.1 ⟨v.1,hFD v.2⟩) :
    Run root a hF ha u y := by
  have ord {G : Finset Lattice} (sub : G ⊆ F) (ho : Ordered G x y) : Ordered G u y := by
    intro v hv
    rw [restrict_eq hFD heq v (sub (bd_subset G hv))]
    exact ho v hv
  have shift {G : Finset Lattice} {w : Height01 G}
      (sub : G ⊆ F) (hs : Shift x w) : Shift u w := by
    obtain ⟨k, hk⟩ := hs
    refine ⟨k, fun v => ?_⟩
    rw [restrict_eq hFD heq v.1 (sub v.2), hk v]
  cases r with
  | noOuter hy => exact .noOuter hy
  | @noInner _ _ _ G _ _ _ _ hy ho hG haG hx =>
    have hsub := (largestActual_some hF ha hy).1.1
    exact .noInner hy (ord hsub ho) ((search_eq hFD heq hsub hG haG).trans hx)
  | @common _ _ _ G _ _ _ _ hy ho hG haG hx w hl hr =>
    have hsub := (largestActual_some hF ha hy).1.1
    exact .common hy (ord hsub ho) ((search_eq hFD heq hsub hG haG).trans hx) w (shift hsub hl) hr
  | @restart _ _ _ G H _ _ _ _ hy ho hG haG hx hlt _ _ _ _ hl hr step =>
    have hsub := (largestActual_some hF ha hy).1.1
    exact .restart hy (ord hsub ho) ((search_eq hFD heq hsub hG haG).trans hx)
      hlt (shift (hlt.1.trans hsub) hl) hr step

end
end SquareIce.RaySpinka.NestedSearch
