import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import SquareIce.HeightColoring

/-!
# General-domain algebra for the Ray--Spinka height dictionary

The functions in this file have exactly the coordinates of the requested
finite-volume objects: a colouring or height on `D` is a function on the
subtype `D`, not a function on all of `ℤ × ℤ` with arbitrary invisible values.
The full planar assertion is not claimed here.  We isolate its exact algebraic
content (zero circulation on closed walks), prove that criterion equivalent to
existence of an anchored lift, and prove uniqueness for every connected `D`.
-/

namespace SquareIce.RaySpinkaGeneralHeight

open SimpleGraph

/-- The square lattice as a simple graph, using the same undirected adjacency
as `SquareIce.HeightColoring`. -/
def latticeGraph : SimpleGraph (ℤ × ℤ) where
  Adj := ColoringAdjacent
  symm.symm v w h := by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inr h.symm))
    · exact Or.inr (Or.inr (Or.inl h.symm))
  loopless.irrefl v h := by
    have he : east v ≠ v := by
      intro he
      have hx := congrArg Prod.fst he
      simp only [east] at hx
      omega
    have hn : north v ≠ v := by
      intro hn
      have hy := congrArg Prod.snd hn
      simp only [north] at hy
      omega
    rcases h with h | h | h | h
    · exact he h.symm
    · exact he h
    · exact hn h.symm
    · exact hn h

/-- A height on precisely the vertices of `D`. -/
def IsHeightOn (D : Set (ℤ × ℤ)) (h : D → ℤ) : Prop :=
  ∀ ⦃v w : D⦄, ColoringAdjacent v w → |h v - h w| = 1

/-- A proper three-colouring on precisely the vertices of `D`. -/
def IsProperColoringOn (D : Set (ℤ × ℤ)) (c : D → ZMod 3) : Prop :=
  ∀ ⦃v w : D⦄, ColoringAdjacent v w → c v ≠ c w

/-- The signed integral of a directed edge form along a graph walk. -/
def walkIntegral {V : Type*} {G : SimpleGraph V} (δ : V → V → ℤ) :
    ∀ {u v : V}, G.Walk u v → ℤ
  | _, _, .nil => 0
  | _, _, .cons (u := u) (v := w) _ p => δ u w + walkIntegral δ p

@[simp] theorem walkIntegral_nil {V : Type*} {G : SimpleGraph V}
    (δ : V → V → ℤ) {u : V} :
    walkIntegral δ (.nil : G.Walk u u) = 0 := rfl

@[simp] theorem walkIntegral_cons {V : Type*} {G : SimpleGraph V}
    (δ : V → V → ℤ) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkIntegral δ (.cons h p) = δ u v + walkIntegral δ p := rfl

/-- Circulation of the colour-increment form on `D` vanishes on every closed
walk.  Theorem `exists_heightOn_iff_colorCurlFreeOn` below shows that this is
an equivalent formulation of lift existence, not an additional hidden lift. -/
def ColorCurlFreeOn (D : Set (ℤ × ℤ)) (c : D → ZMod 3) : Prop :=
  ∀ {v : D} (p : (latticeGraph.induce D).Walk v v),
    walkIntegral (fun x y : D => colorIncrement (c x) (c y)) p = 0

private theorem walkIntegral_append {V : Type*} {G : SimpleGraph V}
    (δ : V → V → ℤ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkIntegral δ (p.append q) = walkIntegral δ p + walkIntegral δ q := by
  induction p with
  | nil => simp [walkIntegral]
  | cons h p ih => simp [walkIntegral, ih, add_assoc]

private theorem walkIntegral_concat {V : Type*} {G : SimpleGraph V}
    (δ : V → V → ℤ) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    walkIntegral δ (p.concat h) = walkIntegral δ p + δ v w := by
  rw [SimpleGraph.Walk.concat_eq_append, walkIntegral_append]
  simp [walkIntegral]

private theorem walkIntegral_reverse {V : Type*} {G : SimpleGraph V}
    (δ : V → V → ℤ)
    (hskew : ∀ ⦃u v : V⦄, G.Adj u v → δ v u = -δ u v)
    {u v : V} (p : G.Walk u v) :
    walkIntegral δ p.reverse = -walkIntegral δ p := by
  induction p with
  | nil => simp [walkIntegral]
  | @cons u v w h p ih =>
      rw [SimpleGraph.Walk.reverse_cons, walkIntegral_append, ih]
      simp only [walkIntegral, hskew h]
      ring

/-- Two walks with the same ends have the same integral when all closed
circulations vanish. -/
theorem walkIntegral_eq_of_closed {V : Type*} {G : SimpleGraph V}
    (δ : V → V → ℤ)
    (hskew : ∀ ⦃u v : V⦄, G.Adj u v → δ v u = -δ u v)
    (hclosed : ∀ {u : V} (p : G.Walk u u), walkIntegral δ p = 0)
    {u v : V} (p q : G.Walk u v) :
    walkIntegral δ p = walkIntegral δ q := by
  have h := hclosed (p.append q.reverse)
  rw [walkIntegral_append, walkIntegral_reverse δ hskew] at h
  linarith

/-- A directed edge form is the gradient of `h` on `G`. -/
def IsGradientOn {V : Type*} (G : SimpleGraph V) (δ : V → V → ℤ)
    (h : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → h v - h u = δ u v

private theorem gradient_walkIntegral {V : Type*} {G : SimpleGraph V}
    {δ : V → V → ℤ} {h : V → ℤ} (hh : IsGradientOn G δ h)
    {u v : V} (p : G.Walk u v) :
    h v - h u = walkIntegral δ p := by
  induction p with
  | nil => simp [walkIntegral]
  | @cons u v w huv p ih =>
      simp only [walkIntegral]
      rw [← ih, ← hh huv]
      ring

/-- The path integral with an arbitrary choice of paths.  The theorems below
prove that, under zero closed circulation, none of its values depends on that
choice. -/
noncomputable def primitiveOn {V : Type*} (G : SimpleGraph V) (δ : V → V → ℤ)
    (a : V) (h₀ : ℤ) (hconn : G.Preconnected) : V → ℤ :=
  fun v => h₀ + walkIntegral δ (hconn a v).some

private theorem primitiveOn_anchor {V : Type*} {G : SimpleGraph V}
    (δ : V → V → ℤ) (a : V) (h₀ : ℤ) (hconn : G.Preconnected)
    (hclosed : ∀ {u : V} (p : G.Walk u u), walkIntegral δ p = 0) :
    primitiveOn G δ a h₀ hconn a = h₀ := by
  simp [primitiveOn, hclosed]

private theorem primitiveOn_gradient {V : Type*} {G : SimpleGraph V}
    (δ : V → V → ℤ)
    (hskew : ∀ ⦃u v : V⦄, G.Adj u v → δ v u = -δ u v)
    (hclosed : ∀ {u : V} (p : G.Walk u u), walkIntegral δ p = 0)
    (a : V) (h₀ : ℤ) (hconn : G.Preconnected) :
    IsGradientOn G δ (primitiveOn G δ a h₀ hconn) := by
  intro u v huv
  let p := (hconn a u).some
  let q := (hconn a v).some
  have hpq := walkIntegral_eq_of_closed δ hskew hclosed q (p.append huv.toWalk)
  rw [walkIntegral_append] at hpq
  simp only [primitiveOn]
  change h₀ + walkIntegral δ q - (h₀ + walkIntegral δ p) = δ u v
  have hedge : walkIntegral δ huv.toWalk = δ u v := by simp [walkIntegral]
  rw [hedge] at hpq
  linarith

private theorem gradient_ext {V : Type*} {G : SimpleGraph V}
    (hconn : G.Preconnected) {δ : V → V → ℤ} {h₁ h₂ : V → ℤ}
    (hh₁ : IsGradientOn G δ h₁) (hh₂ : IsGradientOn G δ h₂)
    (a : V) (ha : h₁ a = h₂ a) : h₁ = h₂ := by
  funext v
  let p := (hconn a v).some
  have h₁p := gradient_walkIntegral hh₁ p
  have h₂p := gradient_walkIntegral hh₂ p
  change h₁ v = h₂ v
  rw [ha] at h₁p
  linarith

private theorem colorIncrement_swap {a b : ZMod 3} (hab : a ≠ b) :
    colorIncrement b a = -colorIncrement a b := by
  revert a b
  decide

private theorem walkIntegral_color_cast {D : Set (ℤ × ℤ)} {c : D → ZMod 3}
    (hc : IsProperColoringOn D c) {u v : D}
    (p : (latticeGraph.induce D).Walk u v) :
    ((walkIntegral (fun x y : D => colorIncrement (c x) (c y)) p : ℤ) : ZMod 3) =
      c v - c u := by
  induction p with
  | nil => simp [walkIntegral]
  | @cons u v w huv p ih =>
      have hne : c u ≠ c v := hc huv
      have hstep := colorIncrement_cast (c u) (c v) hne
      simp only [walkIntegral, Int.cast_add, hstep, ih]
      ring

private theorem gradient_of_heightOn {D : Set (ℤ × ℤ)} {c : D → ZMod 3}
    {h : D → ℤ} (hc : IsProperColoringOn D c) (hh : IsHeightOn D h)
    (hcolor : ∀ v, ((h v : ℤ) : ZMod 3) = c v) :
    IsGradientOn (latticeGraph.induce D)
      (fun x y : D => colorIncrement (c x) (c y)) h := by
  intro u v huv
  apply eq_of_abs_one_of_cast_eq
  · simpa only [abs_sub_comm] using hh huv.symm
  · exact colorIncrement_abs _ _
  · rw [Int.cast_sub, hcolor, hcolor]
    exact (colorIncrement_cast _ _ (hc huv)).symm

/-- Modulo three, every height on `D` is a proper colouring of `D`. -/
theorem heightOn_isProperColoringOn {D : Set (ℤ × ℤ)} {h : D → ℤ}
    (hh : IsHeightOn D h) :
    IsProperColoringOn D (fun v => ((h v : ℤ) : ZMod 3)) := by
  intro u v huv heq
  apply cast_ne_zero_of_abs_one (hh huv)
  simp only [Int.cast_sub, heq, sub_self]

/-- Uniqueness of the anchored lift holds on every connected vertex set; no
simply-connectedness or finite-volume assumption is needed. -/
theorem heightOn_ext_of_mod_three {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected)
    {c : D → ZMod 3} (hc : IsProperColoringOn D c)
    {h₁ h₂ : D → ℤ} (hh₁ : IsHeightOn D h₁) (hh₂ : IsHeightOn D h₂)
    (hcolor₁ : ∀ v, ((h₁ v : ℤ) : ZMod 3) = c v)
    (hcolor₂ : ∀ v, ((h₂ v : ℤ) : ZMod 3) = c v)
    (a : D) (ha : h₁ a = h₂ a) : h₁ = h₂ := by
  apply gradient_ext hconn (gradient_of_heightOn hc hh₁ hcolor₁)
    (gradient_of_heightOn hc hh₂ hcolor₂) a ha

/-- Anchored existence and uniqueness of the height lift whenever colour
circulation vanishes on closed walks in `D`. -/
theorem existsUnique_heightOn_of_colorCurlFreeOn {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected)
    {c : D → ZMod 3} (hc : IsProperColoringOn D c)
    (a : D) (h₀ : ℤ) (hanchor : ((h₀ : ℤ) : ZMod 3) = c a)
    (hcurl : ColorCurlFreeOn D c) :
    ∃! h : D → ℤ, IsHeightOn D h ∧ h a = h₀ ∧
      ∀ v, ((h v : ℤ) : ZMod 3) = c v := by
  let δ : D → D → ℤ := fun x y => colorIncrement (c x) (c y)
  have hskew : ∀ ⦃u v : D⦄, (latticeGraph.induce D).Adj u v → δ v u = -δ u v := by
    intro u v huv
    exact colorIncrement_swap (hc huv)
  have hgrad : IsGradientOn (latticeGraph.induce D) δ
      (primitiveOn (latticeGraph.induce D) δ a h₀ hconn) :=
    primitiveOn_gradient δ hskew hcurl a h₀ hconn
  let h : D → ℤ := primitiveOn (latticeGraph.induce D) δ a h₀ hconn
  have hheight : IsHeightOn D h := by
    intro u v huv
    have hg := hgrad huv
    dsimp [h]
    rw [abs_sub_comm, hg]
    exact colorIncrement_abs _ _
  have hha : h a = h₀ := primitiveOn_anchor δ a h₀ hconn hcurl
  have hcolor : ∀ v, ((h v : ℤ) : ZMod 3) = c v := by
    intro v
    let p := (hconn a v).some
    have hp := walkIntegral_color_cast hc p
    change ((h₀ + walkIntegral δ p : ℤ) : ZMod 3) = c v
    rw [Int.cast_add, hanchor, hp]
    ring
  refine ⟨h, ⟨hheight, hha, hcolor⟩, ?_⟩
  intro h' hh'
  exact heightOn_ext_of_mod_three hconn hc hh'.1 hheight hh'.2.2 hcolor a
    (hh'.2.1.trans hha.symm)

/-- For a proper colouring of a connected set, existence of an anchored height
is *equivalent* to zero circulation on all closed walks.  Thus the only input
still needed for the source's general simply connected assertion is the planar
proof that its connectivity hypotheses imply the right-hand side. -/
theorem exists_heightOn_iff_colorCurlFreeOn {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected)
    {c : D → ZMod 3} (hc : IsProperColoringOn D c)
    (a : D) (h₀ : ℤ) (hanchor : ((h₀ : ℤ) : ZMod 3) = c a) :
    (∃ h : D → ℤ, IsHeightOn D h ∧ h a = h₀ ∧
      ∀ v, ((h v : ℤ) : ZMod 3) = c v) ↔ ColorCurlFreeOn D c := by
  constructor
  · rintro ⟨h, hh, -, hcolor⟩
    have hgrad := gradient_of_heightOn hc hh hcolor
    intro v p
    rw [← gradient_walkIntegral hgrad p]
    simp
  · intro hcurl
    exact (existsUnique_heightOn_of_colorCurlFreeOn hconn hc a h₀ hanchor hcurl).exists

/-- The four-edge face calculation with only the vertices of the requested
finite domain as coordinates. -/
theorem colorCurl_plaquetteOn {D : Set (ℤ × ℤ)} {c : D → ZMod 3}
    (a b d e : D) (hba : ColoringAdjacent b a) (hde : ColoringAdjacent d e)
    (hea : ColoringAdjacent e a) (hdb : ColoringAdjacent d b)
    (hc : IsProperColoringOn D c) :
    colorIncrement (c a) (c b) + colorIncrement (c b) (c d) =
      colorIncrement (c a) (c e) + colorIncrement (c e) (c d) := by
  exact colorIncrement_plaquette _ _ _ _ (hc hba) (hc hde) (hc hea) (hc hdb)

end SquareIce.RaySpinkaGeneralHeight


namespace SquareIce.RaySpinkaGeneralHeight

open SimpleGraph

/-- Ray--Spinka's graph-theoretic simply-connectedness condition: both the
vertex set and its complement are connected in the nearest-neighbour graph.
Finiteness is deliberately not included in this general notion. -/
def IsSimplyConnected (D : Set (ℤ × ℤ)) : Prop :=
  (latticeGraph.induce D).Connected ∧ (latticeGraph.induce Dᶜ).Connected

/-- The finite hypothesis used in the finite-volume assertion, kept separate
from general graph-theoretic simple connectivity. -/
def IsFiniteSimplyConnected (D : Set (ℤ × ℤ)) : Prop :=
  D.Finite ∧ IsSimplyConnected D

/-- Restriction of a field on `D` to `E ⊆ D`. -/
def restrictToSubset {α : Type*} {E D : Set (ℤ × ℤ)} (hED : E ⊆ D)
    (f : D → α) : E → α :=
  fun v => f (Set.inclusion hED v)

@[simp] theorem restrictToSubset_apply {α : Type*} {E D : Set (ℤ × ℤ)}
    (hED : E ⊆ D) (f : D → α) (v : E) :
    restrictToSubset hED f v = f (Set.inclusion hED v) := rfl

theorem isHeightOn_restrict {E D : Set (ℤ × ℤ)} (hED : E ⊆ D) {h : D → ℤ}
    (hh : IsHeightOn D h) : IsHeightOn E (restrictToSubset hED h) := by
  intro u v huv
  exact hh huv

theorem isProperColoringOn_restrict {E D : Set (ℤ × ℤ)} (hED : E ⊆ D)
    {c : D → ZMod 3} (hc : IsProperColoringOn D c) :
    IsProperColoringOn E (restrictToSubset hED c) := by
  intro u v huv
  exact hc huv

private theorem walkIntegral_map {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (δ : W → W → ℤ)
    {u v : V} (p : G.Walk u v) :
    walkIntegral δ (p.map f) = walkIntegral (fun x y => δ (f x) (f y)) p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [SimpleGraph.Walk.map_cons, walkIntegral, ih]

/-- Curl-freeness is inherited by every subset.  This is the closed-restriction
step used when transporting the general dictionary to a finite subdomain. -/
theorem colorCurlFreeOn_restrict {E D : Set (ℤ × ℤ)} (hED : E ⊆ D)
    {c : D → ZMod 3} (hcurl : ColorCurlFreeOn D c) :
    ColorCurlFreeOn E (restrictToSubset hED c) := by
  intro v p
  let f := (latticeGraph.induceHomOfLE hED).toHom
  have hm := walkIntegral_map f
    (fun x y : D => colorIncrement (c x) (c y)) p
  have hz := hcurl (p.map f)
  rw [hm] at hz
  exact hz

/-- Restriction commutes with reduction modulo three, definitionally. -/
theorem restrictToSubset_modThree {E D : Set (ℤ × ℤ)} (hED : E ⊆ D)
    (h : D → ℤ) (v : E) :
    ((restrictToSubset hED h v : ℤ) : ZMod 3) =
      restrictToSubset hED (fun x => ((h x : ℤ) : ZMod 3)) v := rfl

/-- A height anchored at one specified vertex.  This is deliberately distinct
from prescribing values on an entire vertex boundary. -/
def AnchoredHeight (D : Set (ℤ × ℤ)) (a : D) (h₀ : ℤ) :=
  {h : D → ℤ // IsHeightOn D h ∧ h a = h₀}

/-- A proper colouring anchored to the residue of `h₀` at one vertex. -/
def AnchoredColoringAtCast (D : Set (ℤ × ℤ)) (a : D) (h₀ : ℤ) :=
  {c : D → ZMod 3 // IsProperColoringOn D c ∧ c a = ((h₀ : ℤ) : ZMod 3)}

/-- The forward map in the anchored dictionary. -/
def heightModThree (D : Set (ℤ × ℤ)) (a : D) (h₀ : ℤ) :
    AnchoredHeight D a h₀ → AnchoredColoringAtCast D a h₀ :=
  fun h => ⟨fun v => ((h.1 v : ℤ) : ZMod 3),
    heightOn_isProperColoringOn h.2.1, by
      change (((h.1 a : ℤ) : ZMod 3)) = ((h₀ : ℤ) : ZMod 3)
      exact congrArg (fun z : ℤ => (z : ZMod 3)) h.2.2⟩

/-- The anchored mod-three map is bijective precisely when the needed closed
walk circulations vanish (for surjectivity).  Injectivity uses only connectedness. -/
theorem heightModThree_bijective {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected) (a : D) (h₀ : ℤ)
    (hcurl : ∀ c : D → ZMod 3, IsProperColoringOn D c →
      c a = ((h₀ : ℤ) : ZMod 3) → ColorCurlFreeOn D c) :
    Function.Bijective (heightModThree D a h₀) := by
  constructor
  · intro h₁ h₂ heq
    apply Subtype.ext
    apply heightOn_ext_of_mod_three hconn
      (heightOn_isProperColoringOn h₁.2.1) h₁.2.1 h₂.2.1
      (fun _ => rfl) _ a (h₁.2.2.trans h₂.2.2.symm)
    have heq' := congrArg Subtype.val heq
    exact fun v => (congrFun heq' v).symm
  · intro c
    have ha : ((h₀ : ℤ) : ZMod 3) = c.1 a := c.2.2.symm
    obtain ⟨h, ⟨hh, hha, hcolor⟩, -⟩ := existsUnique_heightOn_of_colorCurlFreeOn
      hconn c.2.1 a h₀ ha (hcurl c.1 c.2.1 c.2.2)
    refine ⟨⟨h, hh, hha⟩, ?_⟩
    apply Subtype.ext
    funext v
    exact hcolor v

/-- The exact bijection packaged as an equivalence of anchored subtypes. -/
noncomputable def anchoredHeightColoringEquiv {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected) (a : D) (h₀ : ℤ)
    (hcurl : ∀ c : D → ZMod 3, IsProperColoringOn D c →
      c a = ((h₀ : ℤ) : ZMod 3) → ColorCurlFreeOn D c) :
    AnchoredHeight D a h₀ ≃ AnchoredColoringAtCast D a h₀ :=
  Equiv.ofBijective (heightModThree D a h₀)
    (heightModThree_bijective hconn a h₀ hcurl)

end SquareIce.RaySpinkaGeneralHeight


namespace SquareIce.RaySpinkaGeneralHeight

open SimpleGraph

private theorem heightOn_sub_coord_even_iff {D : Set (ℤ × ℤ)} {h : D → ℤ}
    (hh : IsHeightOn D h) {u v : D} (huv : ColoringAdjacent u v) :
    Even (h v - ((v : ℤ × ℤ).1 + (v : ℤ × ℤ).2)) ↔
      Even (h u - ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2)) := by
  have hstep : h v - h u = 1 ∨ h v - h u = -1 :=
    abs_one_cases (by simpa only [abs_sub_comm] using hh huv)
  have hcoord := huv
  rcases hcoord with he | he | hn | hn
  · change (v : ℤ × ℤ) = east u at he
    have hcoords : (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 =
        (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 + 1 := by
      rw [he]
      simp [east]
      omega
    rw [Int.even_iff, Int.even_iff]
    rcases hstep with hstep | hstep <;> omega
  · change east v = (u : ℤ × ℤ) at he
    have hcoords : (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 + 1 =
        (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 := by
      rw [← he]
      simp [east]
      omega
    rw [Int.even_iff, Int.even_iff]
    rcases hstep with hstep | hstep <;> omega
  · change (v : ℤ × ℤ) = north u at hn
    have hcoords : (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 =
        (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 + 1 := by
      rw [hn]
      simp [north]
      omega
    rw [Int.even_iff, Int.even_iff]
    rcases hstep with hstep | hstep <;> omega
  · change north v = (u : ℤ × ℤ) at hn
    have hcoords : (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 + 1 =
        (u : ℤ × ℤ).1 + (u : ℤ × ℤ).2 := by
      rw [← hn]
      simp [north]
      omega
    rw [Int.even_iff, Int.even_iff]
    rcases hstep with hstep | hstep <;> omega

private theorem heightOn_sub_coord_even_walk {D : Set (ℤ × ℤ)} {h : D → ℤ}
    (hh : IsHeightOn D h) {u v : D} (p : (latticeGraph.induce D).Walk u v) :
    Even (h v - ((v : ℤ × ℤ).1 + (v : ℤ × ℤ).2)) ↔
      Even (h u - ((u : ℤ × ℤ).1 + (u : ℤ × ℤ).2)) := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih => exact ih.trans (heightOn_sub_coord_even_iff hh huv)

/-- The paper's parity convention is automatic on a connected domain once the
anchor is even and lies in the even sublattice: every even-sublattice height
value is even.  No alternating-boundary condition is assumed or inferred. -/
theorem even_heightOn_of_even_anchor {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected)
    {h : D → ℤ} (hh : IsHeightOn D h) (a : D)
    (ha : Even ((a : ℤ × ℤ).1 + (a : ℤ × ℤ).2)) (hha : Even (h a))
    (v : D) (hv : Even ((v : ℤ × ℤ).1 + (v : ℤ × ℤ).2)) : Even (h v) := by
  let p := (hconn a v).some
  have hd := (heightOn_sub_coord_even_walk hh p).mpr
    ((Int.even_sub).mpr (iff_of_true hha ha))
  exact ((Int.even_sub).mp hd).mpr hv

end SquareIce.RaySpinkaGeneralHeight


namespace SquareIce.RaySpinkaGeneralHeight

/-- Any height with the prescribed modulo-three colouring witnesses vanishing
of every closed colour circulation.  Connectivity and an anchor are irrelevant
to this direction. -/
theorem colorCurlFreeOn_of_heightOn {D : Set (ℤ × ℤ)} {c : D → ZMod 3}
    (hc : IsProperColoringOn D c) {h : D → ℤ} (hh : IsHeightOn D h)
    (hcolor : ∀ v, ((h v : ℤ) : ZMod 3) = c v) : ColorCurlFreeOn D c := by
  have hgrad := gradient_of_heightOn hc hh hcolor
  intro v p
  rw [← gradient_walkIntegral hgrad p]
  simp

/-- Compatibility with the already-proved full-plane construction.  This is a
full-plane closed-circulation theorem only; it does not supply a lift of an
arbitrary colouring restricted to a finite subset. -/
theorem colorCurlFreeOn_univ
    (c : ↥(Set.univ : Set (ℤ × ℤ)) → ZMod 3)
    (hc : IsProperColoringOn Set.univ c) : ColorCurlFreeOn Set.univ c := by
  let cf : ℤ × ℤ → ZMod 3 := fun v => c ⟨v, Set.mem_univ v⟩
  have hcf : IsProperColoring cf := by
    rw [isProperColoring_iff_adjacent]
    intro v w hvw
    exact hc (v := ⟨v, Set.mem_univ v⟩) (w := ⟨w, Set.mem_univ w⟩) hvw
  let a : ↥(Set.univ : Set (ℤ × ℤ)) := ⟨(0, 0), Set.mem_univ (0, 0)⟩
  let h₀ : ℤ := (c a).val
  have ha : ((h₀ : ℤ) : ZMod 3) = cf (0, 0) := by
    simp [h₀, cf, a]
  let h := SquareIce.lift cf h₀
  have hh : IsHeight h := lift_isHeight cf hcf h₀
  have hcolor : ∀ v, ((h v : ℤ) : ZMod 3) = cf v := lift_color cf hcf h₀ ha
  apply colorCurlFreeOn_of_heightOn hc
    (h := fun v : ↥(Set.univ : Set (ℤ × ℤ)) => h v)
  · intro v w hvw
    exact (isHeight_iff_adjacent h).mp hh v w hvw
  · intro v
    exact hcolor v

end SquareIce.RaySpinkaGeneralHeight


namespace SquareIce.RaySpinkaGeneralHeight

open SimpleGraph

/-- Source-fidelity check for the directed gradient in Section 3.1: for two
different colours, `+1` corresponds to differences `1` and `-2`, while `-1`
corresponds to `-1` and `2` in `ZMod 3`. -/
theorem colorIncrement_source_convention {a b : ZMod 3} (hab : a ≠ b) :
    (colorIncrement a b = 1 ↔ b - a = 1 ∨ b - a = -2) ∧
      (colorIncrement a b = -1 ↔ b - a = -1 ∨ b - a = 2) := by
  revert a b
  decide

/-- Coherence of path primitives under inclusion.  I use one global ambient
edge form `δ`; its restrictions to the two induced graphs have no extra
coordinates or boundary values. -/
theorem primitiveOn_restrict {V : Type*} (G : SimpleGraph V) (δ : V → V → ℤ)
    (hskew : ∀ ⦃u v : V⦄, G.Adj u v → δ v u = -δ u v)
    {E D : Set V} (hED : E ⊆ D)
    (hclosed : ∀ {u : D} (p : (G.induce D).Walk u u),
      walkIntegral (fun x y : D => δ x y) p = 0)
    (a : E) (h₀ : ℤ)
    (hconnD : (G.induce D).Preconnected) (hconnE : (G.induce E).Preconnected) :
    (fun v : E => primitiveOn (G.induce D) (fun x y : D => δ x y)
      (Set.inclusion hED a) h₀ hconnD (Set.inclusion hED v)) =
      primitiveOn (G.induce E) (fun x y : E => δ x y) a h₀ hconnE := by
  let f := (G.induceHomOfLE hED).toHom
  have hclosedE : ∀ {u : E} (p : (G.induce E).Walk u u),
      walkIntegral (fun x y : E => δ x y) p = 0 := by
    intro u p
    let hm := walkIntegral_map f (fun x y : D => δ x y) p
    change walkIntegral (fun x y : E =>
      (fun a b : D => δ a b) (f x) (f y)) p = 0
    rw [← hm]
    exact hclosed (p.map f)
  have hright : IsGradientOn (G.induce E) (fun x y : E => δ x y)
      (primitiveOn (G.induce E) (fun x y : E => δ x y) a h₀ hconnE) := by
    apply primitiveOn_gradient (fun x y : E => δ x y) _ hclosedE a h₀ hconnE
    intro u v huv
    exact hskew huv
  let hleft : E → ℤ := fun v => primitiveOn (G.induce D) (fun x y : D => δ x y)
    (Set.inclusion hED a) h₀ hconnD (Set.inclusion hED v)
  have hleftGrad : IsGradientOn (G.induce E) (fun x y : E => δ x y) hleft := by
    intro u v huv
    exact primitiveOn_gradient (fun x y : D => δ x y) (fun _ _ h => hskew h) hclosed
      (Set.inclusion hED a) h₀ hconnD huv
  apply gradient_ext hconnE hleftGrad hright a
  calc
    hleft a = h₀ := primitiveOn_anchor (fun x y : D => δ x y)
      (Set.inclusion hED a) h₀ hconnD hclosed
    _ = primitiveOn (G.induce E) (fun x y : E => δ x y) a h₀ hconnE a :=
      (primitiveOn_anchor (fun x y : E => δ x y) a h₀ hconnE hclosedE).symm

end SquareIce.RaySpinkaGeneralHeight


namespace SquareIce.RaySpinkaGeneralHeight

/-- Exact characterization of bijectivity of the anchored mod-three map.
The reverse direction also shows that no independent hypothesis about the
existence of heights is hidden in `ColorCurlFreeOn`. -/
theorem heightModThree_bijective_iff {D : Set (ℤ × ℤ)}
    (hconn : (latticeGraph.induce D).Preconnected) (a : D) (h₀ : ℤ) :
    Function.Bijective (heightModThree D a h₀) ↔
      ∀ c : D → ZMod 3, IsProperColoringOn D c →
        c a = ((h₀ : ℤ) : ZMod 3) → ColorCurlFreeOn D c := by
  constructor
  · intro hb c hc hca
    obtain ⟨h, hh⟩ := hb.2 (⟨c, hc, hca⟩ : AnchoredColoringAtCast D a h₀)
    have heq := congrArg Subtype.val hh
    apply colorCurlFreeOn_of_heightOn hc h.2.1
    intro v
    exact congrFun heq v
  · exact heightModThree_bijective hconn a h₀

/-- The uniqueness half of the source's general simply connected assertion,
written with its literal connected/complement-connected hypothesis. -/
theorem heightOn_ext_of_mod_three_isSimplyConnected {D : Set (ℤ × ℤ)}
    (hD : IsSimplyConnected D)
    {c : D → ZMod 3} (hc : IsProperColoringOn D c)
    {h₁ h₂ : D → ℤ} (hh₁ : IsHeightOn D h₁) (hh₂ : IsHeightOn D h₂)
    (hcolor₁ : ∀ v, ((h₁ v : ℤ) : ZMod 3) = c v)
    (hcolor₂ : ∀ v, ((h₂ v : ℤ) : ZMod 3) = c v)
    (a : D) (ha : h₁ a = h₂ a) : h₁ = h₂ :=
  heightOn_ext_of_mod_three hD.1.preconnected hc hh₁ hh₂ hcolor₁ hcolor₂ a ha

/-- Source-domain form of the exact reduction: after fixing an anchor, a lift
of a proper colouring of simply connected `D` exists iff its colour-increment
form has zero circulation on every closed walk in `D`. -/
theorem exists_heightOn_iff_colorCurlFreeOn_isSimplyConnected {D : Set (ℤ × ℤ)}
    (hD : IsSimplyConnected D)
    {c : D → ZMod 3} (hc : IsProperColoringOn D c)
    (a : D) (h₀ : ℤ) (hanchor : ((h₀ : ℤ) : ZMod 3) = c a) :
    (∃ h : D → ℤ, IsHeightOn D h ∧ h a = h₀ ∧
      ∀ v, ((h v : ℤ) : ZMod 3) = c v) ↔ ColorCurlFreeOn D c :=
  exists_heightOn_iff_colorCurlFreeOn hD.1.preconnected hc a h₀ hanchor

end SquareIce.RaySpinkaGeneralHeight
