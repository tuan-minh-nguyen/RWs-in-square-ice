import SquareIce.Probability.RaySpinkaSymmetricQuadRSW
import SquareIce.TorusLimit.SourceJordanArm

/-!
# DCHLRR connectivity: exact relations and parity witnesses

Primary source: Duminil-Copin--Harel--Laslier--Raoufi--Ray,
`arXiv:1911.00092v2`, page 8, Lemma 2.4. This module fixes the three path
relations before treating the planar blocking theorem. It also records two
obstructions which must not be hidden by a generic quad interface:

* the root's `SymmetricQuad.Quad` has no planar hypotheses at all, so its
  blocking equality is not a theorem of that type;
* the diagonal level-collapse (2.4) needs the same-parity qualification. A
  13-vertex even diamond with frozen boundary and `k = 0`, `m = 1` satisfies
  all the displayed boundary inequalities and has a diagonal `h = 2`
  crossing, but no diagonal `h = 1` crossing from the required arc.

No planar blocking equality is assumed here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.PlanarDuality

open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SymmetricQuad

/-- The vertex set of the source square lattice. -/
abbrev Vertex := ℤ × ℤ

/-- Ordinary nearest-neighbour adjacency in `Z²`. -/
def OrdinaryAdjacent (v w : Vertex) : Prop :=
  SquareIce.ColoringAdjacent v w

/-- Diagonal (`×`) adjacency in `Z²`. -/
abbrev CrossAdjacent : Vertex → Vertex → Prop := SquareIce.DiagonalAdjacent

lemma crossAdjacent_iff_coords {v w : Vertex} : CrossAdjacent v w ↔
    (w.1 = v.1 + 1 ∧ w.2 = v.2 + 1) ∨
    (w.1 = v.1 - 1 ∧ w.2 = v.2 - 1) ∨
    (w.1 = v.1 + 1 ∧ w.2 = v.2 - 1) ∨
    (w.1 = v.1 - 1 ∧ w.2 = v.2 + 1) := by
  simp only [SquareIce.DiagonalAdjacent, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

instance ordinaryAdjacentDecidable (v w : Vertex) : Decidable (OrdinaryAdjacent v w) := by
  unfold OrdinaryAdjacent SquareIce.ColoringAdjacent
  infer_instance

instance crossAdjacentDecidable (v w : Vertex) : Decidable (CrossAdjacent v w) := by
  change Decidable (SquareIce.DiagonalAdjacent v w)
  unfold SquareIce.DiagonalAdjacent
  infer_instance

/-- Star (`*`) adjacency: graph distance exactly two in `Z²`. In coordinate
form this includes both the four diagonal steps and the four axial two-steps. -/
def StarAdjacent (v w : Vertex) : Prop :=
  |v.1 - w.1| + |v.2 - w.2| = 2

lemma starAdjacent_of_cross {v w : Vertex} (h : CrossAdjacent v w) :
    StarAdjacent v w := by
  rw [crossAdjacent_iff_coords] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [StarAdjacent, h1, h2]

lemma starAdjacent_of_axial_two {v w : Vertex}
    (h : (|v.1 - w.1| = 2 ∧ v.2 = w.2) ∨
      (v.1 = w.1 ∧ |v.2 - w.2| = 2)) : StarAdjacent v w := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [StarAdjacent, h1, h2]

lemma starAdjacent_cases {v w : Vertex} (h : StarAdjacent v w) :
    CrossAdjacent v w ∨
      (|v.1 - w.1| = 2 ∧ v.2 = w.2) ∨
      (v.1 = w.1 ∧ |v.2 - w.2| = 2) := by
  have hxnonneg : 0 ≤ |v.1 - w.1| := abs_nonneg _
  have hynonneg : 0 ≤ |v.2 - w.2| := abs_nonneg _
  by_cases hx : |v.1 - w.1| = 2
  · have hy0 : |v.2 - w.2| = 0 := by unfold StarAdjacent at h; omega
    have hy : v.2 = w.2 := by
      have := abs_eq_zero.mp hy0
      omega
    exact Or.inr (Or.inl ⟨hx, hy⟩)
  · by_cases hy2 : |v.2 - w.2| = 2
    · have hx0 : |v.1 - w.1| = 0 := by unfold StarAdjacent at h; omega
      have hx0' : v.1 = w.1 := by
        have := abs_eq_zero.mp hx0
        omega
      exact Or.inr (Or.inr ⟨hx0', hy2⟩)
    · have hx1 : |v.1 - w.1| = 1 := by unfold StarAdjacent at h; omega
      have hy1 : |v.2 - w.2| = 1 := by unfold StarAdjacent at h; omega
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hx1 hy1
      left
      rw [crossAdjacent_iff_coords]
      rcases hx1 with hx1 | hx1 <;> rcases hy1 with hy1 | hy1
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inl ⟨by omega, by omega⟩

/-- Canonical embedding of lattice vertices in the real plane. -/
def toPlane (v : Vertex) : ℝ × ℝ := (v.1, v.2)

lemma ordinaryAdjacent_iff_coords {v w : Vertex} : OrdinaryAdjacent v w ↔
    (w.1 = v.1 + 1 ∧ w.2 = v.2) ∨ (v.1 = w.1 + 1 ∧ v.2 = w.2) ∨
    (w.1 = v.1 ∧ w.2 = v.2 + 1) ∨ (v.1 = w.1 ∧ v.2 = w.2 + 1) := by
  simp only [OrdinaryAdjacent, SquareIce.ColoringAdjacent, SquareIce.east,
    SquareIce.north, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

lemma eq_zero_or_one_of_int_eq_pm {a : ℤ} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : (a : ℝ) = t ∨ (a : ℝ) = -t) : t = 0 ∨ t = 1 := by
  have hlo : (-1 : ℝ) ≤ a := by rcases h with h | h <;> rw [h] <;> linarith [ht.1, ht.2]
  have hhi : (a : ℝ) ≤ 1 := by rcases h with h | h <;> rw [h] <;> linarith [ht.1, ht.2]
  have hlo' : (-1 : ℤ) ≤ a := by exact_mod_cast hlo
  have hhi' : a ≤ (1 : ℤ) := by exact_mod_cast hhi
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have htval : t = (a : ℝ) ∨ t = -(a : ℝ) := by
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by linarith)
  have ht0 := ht.1
  have ht1 := ht.2
  rcases ha with rfl | rfl | rfl
  · rcases htval with h | h
    · exfalso; rw [h] at ht0; norm_num at ht0
    · right; norm_num at h ⊢; exact h
  · rcases htval with h | h
    · left; norm_num at h ⊢; exact h
    · left; norm_num at h ⊢; exact h
  · rcases htval with h | h
    · right; norm_num at h ⊢; exact h
    · exfalso; rw [h] at ht0; norm_num at ht0

/-- If a point of a unit diagonal segment has an integral coordinate, it is
one of the two endpoints. -/
theorem eq_cross_endpoint_of_mem_segment_of_integral_coordinate
    {x y : Vertex} (hxy : CrossAdjacent x y) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (toPlane x) (toPlane y))
    (hint : (∃ n : ℤ, (n : ℝ) = p.1) ∨ (∃ n : ℤ, (n : ℝ) = p.2)) :
    p = toPlane x ∨ p = toPlane y := by
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [crossAdjacent_iff_coords] at hxy
  have ha : ∃ a : ℤ, (a : ℝ) = t ∨ (a : ℝ) = -t := by
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases hint with ⟨n, hn⟩ | ⟨n, hn⟩
    · refine ⟨n - x.1, Or.inl ?_⟩
      simp only [toPlane, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hxR := congrArg (fun z : ℤ => (z : ℝ)) hx
      push_cast at hxR
      rw [hxR] at hn
      ring_nf at hn ⊢
      linarith
    · refine ⟨n - x.2, Or.inl ?_⟩
      simp only [toPlane, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hyR := congrArg (fun z : ℤ => (z : ℝ)) hy
      push_cast at hyR
      rw [hyR] at hn
      ring_nf at hn ⊢
      linarith
    · refine ⟨x.1 - n, Or.inl ?_⟩
      simp only [toPlane, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hxR := congrArg (fun z : ℤ => (z : ℝ)) hx
      push_cast at hxR
      rw [hxR] at hn
      ring_nf at hn ⊢
      linarith
    · refine ⟨x.2 - n, Or.inl ?_⟩
      simp only [toPlane, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hyR := congrArg (fun z : ℤ => (z : ℝ)) hy
      push_cast at hyR
      rw [hyR] at hn
      ring_nf at hn ⊢
      linarith
    · refine ⟨n - x.1, Or.inl ?_⟩
      simp only [toPlane, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hxR := congrArg (fun z : ℤ => (z : ℝ)) hx
      push_cast at hxR
      rw [hxR] at hn
      ring_nf at hn ⊢
      linarith
    · refine ⟨x.2 - n, Or.inl ?_⟩
      simp only [toPlane, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hyR := congrArg (fun z : ℤ => (z : ℝ)) hy
      push_cast at hyR
      rw [hyR] at hn
      ring_nf at hn ⊢
      linarith
    · refine ⟨x.1 - n, Or.inl ?_⟩
      simp only [toPlane, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hxR := congrArg (fun z : ℤ => (z : ℝ)) hx
      push_cast at hxR
      rw [hxR] at hn
      ring_nf at hn ⊢
      linarith
    · refine ⟨n - x.2, Or.inl ?_⟩
      simp only [toPlane, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hyR := congrArg (fun z : ℤ => (z : ℝ)) hy
      push_cast at hyR
      rw [hyR] at hn
      ring_nf at hn ⊢
      linarith
  obtain ⟨a, ha⟩ := ha
  rcases eq_zero_or_one_of_int_eq_pm ht ha with ht0 | ht1
  · left
    simp [ht0]
  · right
    apply Prod.ext <;>
      simp_all [toPlane, Prod.fst_add, Prod.snd_add, smul_eq_mul]

/-- An ordinary unit segment and a diagonal unit segment meet only at a
 diagonal endpoint. This is the local non-crossing part of DCHLRR duality. -/
theorem eq_cross_endpoint_of_ordinary_cross_segment_intersection
    {u v x y : Vertex} (huv : OrdinaryAdjacent u v) (hxy : CrossAdjacent x y)
    {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (toPlane u) (toPlane v) ∩
      segment ℝ (toPlane x) (toPlane y)) :
    p = toPlane x ∨ p = toPlane y := by
  apply eq_cross_endpoint_of_mem_segment_of_integral_coordinate hxy hp.2
  rw [ordinaryAdjacent_iff_coords] at huv
  rw [segment_eq_image] at hp
  obtain ⟨⟨s, hs, hsp⟩, _⟩ := hp
  rcases huv with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · right; refine ⟨u.2, ?_⟩
    rw [← hsp]
    simp only [toPlane, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hyR : (v.2 : ℝ) = u.2 := by exact_mod_cast hy
    rw [hyR]; ring
  · right; refine ⟨v.2, ?_⟩
    rw [← hsp]
    simp only [toPlane, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hyR : (u.2 : ℝ) = v.2 := by exact_mod_cast hy
    rw [hyR]; ring
  · left; refine ⟨u.1, ?_⟩
    rw [← hsp]
    simp only [toPlane, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have hxR : (v.1 : ℝ) = u.1 := by exact_mod_cast hx
    rw [hxR]; ring
  · left; refine ⟨v.1, ?_⟩
    rw [← hsp]
    simp only [toPlane, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have hxR : (u.1 : ℝ) = v.1 := by exact_mod_cast hx
    rw [hxR]; ring

lemma toPlane_injective : Function.Injective toPlane := by
  intro x y h
  apply Prod.ext
  · have h1 := congrArg Prod.fst h
    change (x.1 : ℝ) = (y.1 : ℝ) at h1
    exact_mod_cast h1
  · have h2 := congrArg Prod.snd h
    change (x.2 : ℝ) = (y.2 : ℝ) at h2
    exact_mod_cast h2

/-- The only lattice points of an ordinary unit segment are its endpoints. -/
theorem eq_ordinary_endpoint_of_toPlane_mem_segment
    {u v z : Vertex} (huv : OrdinaryAdjacent u v)
    (hp : toPlane z ∈ segment ℝ (toPlane u) (toPlane v)) :
    z = u ∨ z = v := by
  rw [segment_eq_image] at hp
  obtain ⟨s, hs, hsp⟩ := hp
  rw [ordinaryAdjacent_iff_coords] at huv
  have ha : ∃ a : ℤ, (a : ℝ) = s ∨ (a : ℝ) = -s := by
    rcases huv with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨z.1 - u.1, Or.inl ?_⟩
      have hn := congrArg Prod.fst hsp
      simp only [toPlane, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hxR := congrArg (fun a : ℤ => (a : ℝ)) hx
      push_cast at hxR
      rw [hxR] at hn
      ring_nf at hn
      linarith
    · refine ⟨u.1 - z.1, Or.inl ?_⟩
      have hn := congrArg Prod.fst hsp
      simp only [toPlane, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hxR := congrArg (fun a : ℤ => (a : ℝ)) hx
      push_cast at hxR
      rw [hxR] at hn
      ring_nf at hn
      linarith
    · refine ⟨z.2 - u.2, Or.inl ?_⟩
      have hn := congrArg Prod.snd hsp
      simp only [toPlane, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hyR := congrArg (fun a : ℤ => (a : ℝ)) hy
      push_cast at hyR
      rw [hyR] at hn
      ring_nf at hn
      linarith
    · refine ⟨u.2 - z.2, Or.inl ?_⟩
      have hn := congrArg Prod.snd hsp
      simp only [toPlane, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hn
      push_cast at hn ⊢
      have hyR := congrArg (fun a : ℤ => (a : ℝ)) hy
      push_cast at hyR
      rw [hyR] at hn
      ring_nf at hn
      linarith
  obtain ⟨a, ha⟩ := ha
  rcases eq_zero_or_one_of_int_eq_pm hs ha with hs0 | hs1
  · left
    apply toPlane_injective
    rw [← hsp]
    simp [hs0]
  · right
    apply toPlane_injective
    rw [← hsp]
    simp [hs1]

/-- Consecutive ordered vertices of a list and the induced polyline trace. -/
def Consecutive {V : Type*} (γ : List V) (u v : V) : Prop :=
  ∃ pre post : List V, γ = pre ++ u :: v :: post

def PathTrace (γ : List Vertex) : Set (ℝ × ℝ) :=
  {p | ∃ u v, Consecutive γ u v ∧ p ∈ segment ℝ (toPlane u) (toPlane v)}

lemma Consecutive.left_mem {V : Type*} {γ : List V} {u v : V}
    (h : Consecutive γ u v) : u ∈ γ := by
  obtain ⟨pre, post, rfl⟩ := h
  simp

lemma Consecutive.right_mem {V : Type*} {γ : List V} {u v : V}
    (h : Consecutive γ u v) : v ∈ γ := by
  obtain ⟨pre, post, rfl⟩ := h
  simp

lemma Consecutive.rel {V : Type*} {r : V → V → Prop} {γ : List V} {u v : V}
    (hchain : γ.IsChain r) (h : Consecutive γ u v) : r u v := by
  obtain ⟨pre, post, rfl⟩ := h
  exact (List.isChain_cons_cons.mp hchain.right_of_append).1

/-- If ordinary and diagonal polylines meet, they have a common vertex. -/
theorem exists_common_vertex_of_ordinary_cross_trace_intersection
    {γ δ : List Vertex} (hγ : γ.IsChain OrdinaryAdjacent)
    (hδ : δ.IsChain CrossAdjacent) {p : ℝ × ℝ}
    (hp : p ∈ PathTrace γ ∩ PathTrace δ) :
    ∃ z : Vertex, z ∈ γ ∧ z ∈ δ := by
  obtain ⟨⟨u, v, huv, hpγ⟩, x, y, hxy, hpδ⟩ := hp
  have hd := Consecutive.rel hδ hxy
  have hp' : p ∈ segment ℝ (toPlane u) (toPlane v) ∩
      segment ℝ (toPlane x) (toPlane y) := ⟨hpγ, hpδ⟩
  rcases eq_cross_endpoint_of_ordinary_cross_segment_intersection
    (Consecutive.rel hγ huv) hd hp' with hpx | hpy
  · refine ⟨x, ?_, Consecutive.left_mem hxy⟩
    have hxmem : toPlane x ∈ segment ℝ (toPlane u) (toPlane v) := by
      rwa [← hpx]
    rcases eq_ordinary_endpoint_of_toPlane_mem_segment
      (Consecutive.rel hγ huv) hxmem with hxu | hxv
    · rw [hxu]; exact Consecutive.left_mem huv
    · rw [hxv]; exact Consecutive.right_mem huv
  · refine ⟨y, ?_, Consecutive.right_mem hxy⟩
    have hymem : toPlane y ∈ segment ℝ (toPlane u) (toPlane v) := by
      rwa [← hpy]
    rcases eq_ordinary_endpoint_of_toPlane_mem_segment
      (Consecutive.rel hγ huv) hymem with hyu | hyv
    · rw [hyu]; exact Consecutive.left_mem huv
    · rw [hyv]; exact Consecutive.right_mem huv

/-- Ordinary `h ≤ m` and diagonal `h > m` polylines cannot meet. -/
theorem disjoint_pathTrace_of_ordinary_le_cross_gt
    {γ δ : List Vertex} (hγ : γ.IsChain OrdinaryAdjacent)
    (hδ : δ.IsChain CrossAdjacent) (h : Vertex → ℤ) (m : ℤ)
    (hγle : ∀ z ∈ γ, h z ≤ m) (hδgt : ∀ z ∈ δ, m < h z) :
    Disjoint (PathTrace γ) (PathTrace δ) := by
  rw [Set.disjoint_left]
  intro p hpγ hpδ
  obtain ⟨z, hzγ, hzδ⟩ := exists_common_vertex_of_ordinary_cross_trace_intersection
    hγ hδ ⟨hpγ, hpδ⟩
  exact (not_lt_of_ge (hγle z hzγ)) (hδgt z hzδ)

/-- Star (`*`) adjacency preserves the checkerboard class. -/
lemma starAdjacent_same_parity {v w : Vertex} (h : StarAdjacent v w) :
    SquareIce.EvenFace v ↔ SquareIce.EvenFace w := by
  have heven : Even (v.1 + v.2 - (w.1 + w.2)) := by
    rcases abs_cases (v.1 - w.1) with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
      rcases abs_cases (v.2 - w.2) with ⟨hy, _⟩ | ⟨hy, _⟩
    · refine ⟨1, ?_⟩; unfold StarAdjacent at h; rw [hx, hy] at h; omega
    · refine ⟨v.2 - w.2 + 1, ?_⟩
      unfold StarAdjacent at h; rw [hx, hy] at h; omega
    · refine ⟨v.1 - w.1 + 1, ?_⟩
      unfold StarAdjacent at h; rw [hx, hy] at h; omega
    · refine ⟨-1, ?_⟩; unfold StarAdjacent at h; rw [hx, hy] at h; omega
  rw [SquareIce.EvenFace, SquareIce.EvenFace]
  obtain ⟨q, hq⟩ := heven
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k - q, by omega⟩
  · exact ⟨k + q, by omega⟩

/-- Every `×` step preserves the checkerboard class. -/
lemma crossAdjacent_same_parity {v w : Vertex} (h : CrossAdjacent v w) :
    SquareIce.EvenFace v ↔ SquareIce.EvenFace w :=
  starAdjacent_same_parity (starAdjacent_of_cross h)

lemma evenFace_or_oddFace_forall_of_crossChain {γ : List Vertex}
    (hchain : γ.IsChain CrossAdjacent) {a : Vertex}
    (head : ∃ tail, γ = a :: tail) (ha : SquareIce.EvenFace a) :
    ∀ z ∈ γ, SquareIce.EvenFace z := by
  obtain ⟨tail, rfl⟩ := head
  induction tail generalizing a with
  | nil =>
      intro z hz
      simp only [List.mem_singleton] at hz
      subst z
      exact ha
  | cons b tail ih =>
      intro z hz
      have hab : CrossAdjacent a b := (List.isChain_cons_cons.mp hchain).1
      have hb : SquareIce.EvenFace b := (crossAdjacent_same_parity hab).mp ha
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih hb hchain.tail z (by simp [hz])

/-- Every `*` step has constant checkerboard parity along a path. -/
lemma evenFace_or_oddFace_forall_of_starChain {γ : List Vertex}
    (hchain : γ.IsChain StarAdjacent) {a : Vertex}
    (head : ∃ tail, γ = a :: tail) (ha : SquareIce.EvenFace a) :
    ∀ z ∈ γ, SquareIce.EvenFace z := by
  obtain ⟨tail, rfl⟩ := head
  induction tail generalizing a with
  | nil =>
      intro z hz
      simp only [List.mem_singleton] at hz
      subst z
      exact ha
  | cons b tail ih =>
      intro z hz
      have hab : StarAdjacent a b := (List.isChain_cons_cons.mp hchain).1
      have hb : SquareIce.EvenFace b := (starAdjacent_same_parity hab).mp ha
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih hb hchain.tail z (by simp [hz])

/-- Crossing a path whose every vertex has height in `I`. The relation is a
parameter, so the same definition covers ordinary, `×`, and `*` crossings. -/
def CrossingIn {V : Type*} (D A B : Set V) (r : V → V → Prop)
    (h : V → ℤ) (I : Set ℤ) : Prop :=
  Crossing D A B r (fun z => h z ∈ I)

lemma crossingIn_congr {V : Type*} {D A B : Set V} {r : V → V → Prop}
    {h : V → ℤ} {I J : Set ℤ} (hIJ : ∀ t, t ∈ I ↔ t ∈ J) :
    CrossingIn D A B r h I ↔ CrossingIn D A B r h J := by
  unfold CrossingIn Crossing IsCrossingPath
  constructor <;> rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩ <;>
    refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩ <;>
    intro z hz
  · exact ⟨(hmem z hz).1, (hIJ (h z)).mp (hmem z hz).2⟩
  · exact ⟨(hmem z hz).1, (hIJ (h z)).mpr (hmem z hz).2⟩

lemma abs_head_sub_le_of_chain {V : Type*} (h : V → ℤ) (r : V → V → Prop)
    (hstep : ∀ u v, r u v → |h u - h v| = 1) {a : V} {l : List V}
    (hchain : (a :: l).IsChain r) :
    ∀ z ∈ a :: l, |h a - h z| ≤ (l.length : ℤ) := by
  induction l generalizing a with
  | nil =>
      intro z hz
      simp only [List.mem_singleton] at hz
      subst z
      simp
  | cons b l ih =>
      have hab : r a b := (List.isChain_cons_cons.mp hchain).1
      have htail : (b :: l).IsChain r := (List.isChain_cons_cons.mp hchain).2
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · simp only [sub_self, abs_zero, List.length_cons, Nat.cast_add, Nat.cast_one]
        positivity
      · have hs := hstep _ _ hab
        norm_num at hs ⊢
        exact hs.le.trans (by omega)
      · have hrest := ih htail z (by simp [hz])
        calc
          |h a - h z| = |(h a - h b) + (h b - h z)| := by congr 1; ring
          _ ≤ |h a - h b| + |h b - h z| := abs_add_le _ _
          _ = 1 + |h b - h z| := by rw [hstep _ _ hab]
          _ ≤ 1 + (l.length : ℤ) := by omega
          _ = ((b :: l).length : ℤ) := by simp [add_comm]

lemma starCrossing_of_crossCrossing {V : Type*} {D A B : Set V}
    {rc rs : V → V → Prop} {h : V → ℤ} {I : Set ℤ}
    (hrs : ∀ {v w}, rc v w → rs v w) :
    CrossingIn D A B rc h I → CrossingIn D A B rs h I := by
  rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  refine ⟨γ, hne, hhead, hlast, hmem, ?_⟩
  apply List.IsChain.imp (R := rc) (S := rs) ?_ hchain
  intro a b hab
  exact hrs hab

/-- The final inclusion in DCHLRR Lemma 2.4(i): every `×` crossing is a `*`
crossing, with no change of threshold, endpoints, or domain. -/
theorem crossCrossing_subset_starCrossing (D A B : Set Vertex)
    (h : Vertex → ℤ) (I : Set ℤ) :
    CrossingIn D A B CrossAdjacent h I → CrossingIn D A B StarAdjacent h I :=
  starCrossing_of_crossCrossing (fun hvw => starAdjacent_of_cross hvw)

/-- Integer strict-threshold rewrite `h > m ↔ h ≥ m+1`, preserving every path,
arc, and relation. -/
theorem crossingIn_gt_iff_ge_succ {V : Type*} (D A B : Set V)
    (r : V → V → Prop) (h : V → ℤ) (m : ℤ) :
    CrossingIn D A B r h {t | m < t} ↔
      CrossingIn D A B r h {t | m + 1 ≤ t} :=
  crossingIn_congr (fun t => by simp only [Set.mem_setOf_eq]; omega)

/-- Integer strict-threshold rewrite `h < m ↔ h ≤ m-1`. -/
theorem crossingIn_lt_iff_le_pred {V : Type*} (D A B : Set V)
    (r : V → V → Prop) (h : V → ℤ) (m : ℤ) :
    CrossingIn D A B r h {t | t < m} ↔
      CrossingIn D A B r h {t | t ≤ m - 1} :=
  crossingIn_congr (fun t => by simp only [Set.mem_setOf_eq]; omega)

/-- The boundary inequalities in Lemma 2.4(ii), at a fixed configuration and
integer `k`. The four arcs retain their separate names, including endpoints. -/
def BoundarySeparated {V : Type*} (Q : Quad V) (h : V → ℤ) (k : ℤ) : Prop :=
  (∀ v, v ∈ Q.ab ∪ Q.cd → k ≤ h v) ∧
    (∀ v, v ∈ Q.bc ∪ Q.da → h v ≤ k)

/-- At level zero the integrated `horizontalGe 1` is exactly the source
`h > 0` event, on the same relation and arcs. -/
theorem horizontalGe_one_mem_iff {V : Type*} [Fintype V]
    {M : FiniteHomModel V} (Q : Quad V) (h : Hom M) :
    h ∈ horizontalGe (M := M) Q 1 ↔
      CrossingIn Q.D Q.ab Q.cd Q.horizontalRel h.1 {t : ℤ | 0 < t} := by
  unfold horizontalGe HeightCrossing CrossingIn
  exact crossingIn_congr (fun t => by simp only [Set.mem_ofPred_eq])

/-- At level zero `verticalLe 0` needs no threshold change. -/
theorem verticalLe_zero_mem_iff {V : Type*} [Fintype V]
    {M : FiniteHomModel V} (Q : Quad V) (h : Hom M) :
    h ∈ verticalLe (M := M) Q 0 ↔
      CrossingIn Q.D Q.bc Q.da Q.verticalRel h.1 {t : ℤ | t ≤ 0} := by
  rfl

/-- A generic root `Quad` with no planar hypotheses cannot prove blocking. -/
def trivialModel : FiniteHomModel (Fin 2) where
  Adj _ _ := False
  frozen := ∅
  κ _ := Set.univ

/-- Heights `0,1`, valid in `trivialModel` because its ordinary adjacency is
empty. -/
def twoHeight : Hom trivialModel where
  val v := v.val
  property := by
    constructor
    · intro v w hvw
      exact False.elim hvw
    · intro v hv
      simp [trivialModel] at hv

/-- Four nonempty arcs on two vertices, with no DCHLRR circuit geometry. -/
def abstractQuad : Quad (Fin 2) where
  D := Set.univ
  ab := {0}
  cd := {0}
  bc := {1}
  da := {1}
  horizontalRel _ _ := True
  verticalRel _ _ := True

lemma not_twoHeight_horizontal : ¬
    CrossingIn abstractQuad.D abstractQuad.ab abstractQuad.cd
      abstractQuad.horizontalRel twoHeight.1 {t : ℤ | 0 < t} := by
  rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  have hz := hmem (γ.head hne) (List.head_mem hne)
  have hzero : γ.head hne = 0 := by simpa [abstractQuad] using hhead
  rw [hzero] at hz
  exact (by decide : ¬ 0 < (0 : ℤ)) hz.2

lemma not_twoHeight_vertical : ¬
    CrossingIn abstractQuad.D abstractQuad.bc abstractQuad.da
      abstractQuad.verticalRel twoHeight.1 {t : ℤ | t ≤ 0} := by
  rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  have hz := hmem (γ.head hne) (List.head_mem hne)
  have hone : γ.head hne = 1 := by simpa [abstractQuad] using hhead
  rw [hone] at hz
  exact (by decide : ¬ (1 : ℤ) ≤ 0) hz.2

/-- Explicit obstruction to deleting `hdual` while retaining the current
arbitrary `Quad` type. -/
theorem abstractQuad_not_blocking :
    ¬ (∀ {M : FiniteHomModel (Fin 2)} (h : Hom M),
      CrossingIn abstractQuad.D abstractQuad.ab abstractQuad.cd
          abstractQuad.horizontalRel h.1 {t : ℤ | 0 < t} ↔
        ¬ CrossingIn abstractQuad.D abstractQuad.bc abstractQuad.da
          abstractQuad.verticalRel h.1 {t : ℤ | t ≤ 0}) := by
  intro hdual
  have hnot := (hdual twoHeight).mpr not_twoHeight_vertical
  exact not_twoHeight_horizontal hnot

/-- The thirteen lattice points of the even diamond `|x-2|+|y| ≤ 2`. -/
def diamondDomain : Finset Vertex :=
  {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0),
    (1, 1), (2, 1), (3, 1), (1, -1), (2, -1), (3, -1),
    (2, 2), (2, -2)}

/-- Convenient names for the marked points and the three high vertices. -/
private def da : Vertex := (0, 0)
private def db : Vertex := (2, 2)
private def dc : Vertex := (4, 0)
private def dd : Vertex := (2, -2)
private def du : Vertex := (1, 1)
private def do' : Vertex := (2, 0)
private def dw : Vertex := (3, -1)

/-- The eight boundary vertices in cyclic order. -/
def boundaryList : List Vertex :=
  [da, du, db, (3, 1), dc, dw, dd, (1, -1)]

/-- The real polygon of the actual eight-step diagonal circuit. -/
def diamondCircuitPolygon : Pick.LatticePolygon :=
  SquareIce.closedListPolygon boundaryList (by decide)

/-- The boundary of the countermodel is a genuine simple diagonal circuit:
distinct vertices, every consecutive and closing step diagonal, and all its
vertices in the even checkerboard class. -/
theorem diamondCircuitPolygon_isSimple : diamondCircuitPolygon.IsSimple := by
  apply SquareIce.isSimple_of_injectiveDiagonalCycle
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i
  fin_cases i <;>
    first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩

/-- A valid height on the diamond. It is `0/2` on the even boundary and `1`
on all odd interior vertices. -/
def diamondHeight (v : Vertex) : ℤ :=
  if v = du ∨ v = do' ∨ v = dw then 2
  else if v = (1, 0) ∨ v = (2, 1) ∨ v = (3, 0) ∨ v = (2, -1) then 1
  else 0

lemma diamondBoundary_mem_domain : ∀ v ∈ boundaryList, v ∈ diamondDomain := by
  decide

private abbrev DiamondVertex := {v // v ∈ diamondDomain}

/-- Lifted source relations on the finite diamond subtype. -/
def DiamondCross (v w : DiamondVertex) : Prop := CrossAdjacent v.1 w.1

def DiamondOrdinary (v w : DiamondVertex) : Prop := OrdinaryAdjacent v.1 w.1

instance diamondCrossDecidable (v w : DiamondVertex) : Decidable (DiamondCross v w) := by
  unfold DiamondCross
  infer_instance

instance diamondOrdinaryDecidable (v w : DiamondVertex) : Decidable (DiamondOrdinary v w) := by
  unfold DiamondOrdinary
  infer_instance

private def dv (v : Vertex) (h : v ∈ diamondDomain := by decide) : DiamondVertex :=
  ⟨v, h⟩

private def diamondFrozen : Finset DiamondVertex :=
  (boundaryList.attach.map (fun v => dv v.1 (diamondBoundary_mem_domain v.1 v.2))).toFinset

/-- The actual general `Hom(D,∂D,κ)` model of the diamond. Only the boundary
is frozen; the five interior vertices remain free. -/
def diamondModel : FiniteHomModel DiamondVertex where
  Adj v w := OrdinaryAdjacent v.1 w.1
  frozen := diamondFrozen
  κ v := {diamondHeight v.1}

instance diamondModelAdjDecidable (v w : DiamondVertex) : Decidable (diamondModel.Adj v w) := by
  change Decidable (OrdinaryAdjacent v.1 w.1)
  infer_instance

instance diamondModelFrozenDecidable (v : DiamondVertex) : Decidable (v ∈ diamondModel.frozen) := by
  change Decidable (v ∈ diamondFrozen)
  infer_instance

instance diamondModelKappaDecidable (v : DiamondVertex) :
    Decidable (diamondHeight v.1 ∈ diamondModel.κ v) := by
  change Decidable (diamondHeight v.1 ∈ ({diamondHeight v.1} : Set ℤ))
  infer_instance

/-- The displayed height belongs to the frozen-boundary Hom space. -/
def diamondHom : Hom diamondModel where
  val v := diamondHeight v.1
  property := by decide

/-- Every vertex is at most four ordinary steps from the frozen origin. -/
theorem diamond_origin_sub_abs_le_four (h : Hom diamondModel) (v : DiamondVertex) :
    |h.1 (dv da) - h.1 v| ≤ 4 := by
  fin_cases v
  · norm_num [da, dv]
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0)]) (by decide) (dv (1, 0)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (2, 0)]) (by decide) (dv (2, 0)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (2, 0), dv (3, 0)])
      (by decide) (dv (3, 0)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (2, 0), dv (3, 0), dv (4, 0)])
      (by decide) (dv (4, 0)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (1, 1)]) (by decide) (dv (1, 1)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (1, 1), dv (2, 1)])
      (by decide) (dv (2, 1)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (2, 0), dv (3, 0), dv (3, 1)])
      (by decide) (dv (3, 1)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (1, -1)]) (by decide) (dv (1, -1)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (2, 0), dv (2, -1)])
      (by decide) (dv (2, -1)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (2, 0), dv (3, 0), dv (3, -1)])
      (by decide) (dv (3, -1)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (1, 1), dv (2, 1), dv (2, 2)])
      (by decide) (dv (2, 2)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)
  · have hp := abs_head_sub_le_of_chain h.1 diamondModel.Adj h.2.1
      (a := dv da) (l := [dv (1, 0), dv (2, 0), dv (2, -1), dv (2, -2)])
      (by decide) (dv (2, -2)) (by simp)
    norm_num at hp ⊢
    exact hp.trans (by norm_num)

lemma diamond_origin_eq_zero (h : Hom diamondModel) : h.1 (dv da) = 0 := by
  have hz := h.2.2 (dv da) (by decide)
  change h.1 (dv da) ∈ ({diamondHeight da} : Set ℤ) at hz
  simpa [diamondHeight, da, du, do', dw] using hz

/-- Every configuration has all values in the fixed interval `[-4,4]`. -/
noncomputable def diamondHomToBounded (h : Hom diamondModel) :
    (v : DiamondVertex) → Finset.Icc (-4 : ℤ) 4 := fun v =>
  ⟨h.1 v, by
    have hb := diamond_origin_sub_abs_le_four h v
    have hz := diamond_origin_eq_zero h
    rw [hz] at hb
    rw [zero_sub, abs_neg] at hb
    simp only [Finset.mem_Icc]
    have hn := neg_abs_le (h.1 v)
    have hp := le_abs_self (h.1 v)
    omega⟩

lemma diamondHomToBounded_injective : Function.Injective diamondHomToBounded := by
  intro h g heq
  apply Subtype.ext
  funext v
  exact congrArg (fun f => (f v).1) heq

/-- DCHLRR admissibility proposition: finite and nonempty actual Hom space. -/
def DiamondAdmissible : Prop := Finite (Hom diamondModel) ∧ Nonempty (Hom diamondModel)

instance diamondHomFinite : Finite (Hom diamondModel) :=
  Finite.of_injective diamondHomToBounded diamondHomToBounded_injective

instance diamondHomNonempty : Nonempty (Hom diamondModel) := ⟨diamondHom⟩

theorem diamond_admissible : DiamondAdmissible :=
  ⟨diamondHomFinite, diamondHomNonempty⟩

/-- Cyclic order `a,b,c,d` gives side arcs `[ab]`, `[cd]` and top/bottom arcs
`[bc]`, `[da]`. -/
def diamondQuad : Quad DiamondVertex where
  D := Set.univ
  ab := {dv da, dv du, dv db}
  bc := {dv db, dv (3, 1), dv dc}
  cd := {dv dc, dv dw, dv dd}
  da := {dv dd, dv (1, -1), dv da}
  horizontalRel := DiamondCross
  verticalRel := DiamondOrdinary

lemma diamond_boundarySeparated_zero :
    BoundarySeparated diamondQuad diamondHom.1 0 := by
  constructor <;> intro v hv <;> fin_cases v <;>
    simp_all [BoundarySeparated, diamondQuad, diamondHom, diamondHeight,
      da, db, dc, dd, du, do', dw, dv]

/-- The concrete diagonal crossing is `u → o → w`, all of height two. -/
theorem diamond_diagonal_gt_zero_crossing :
    CrossingIn diamondQuad.D diamondQuad.ab diamondQuad.cd DiamondCross
      diamondHom.1 {t : ℤ | 0 < t} := by
  refine ⟨[dv du, dv do', dv dw], by decide, ?_, ?_, ?_, ?_⟩
  · change dv du ∈ diamondQuad.ab
    simp [diamondQuad]
  · change dv dw ∈ diamondQuad.cd
    simp [diamondQuad]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    all_goals exact ⟨Set.mem_univ _, by decide⟩
  · norm_num [List.isChain_cons_cons, DiamondCross, crossAdjacent_iff_coords,
      du, do', dw, dv]

/-- No diagonal constant-one crossing can start on the required arc: all its
vertices would have height one, in particular its head in `[ab]`. -/
theorem diamond_not_diagonal_eq_one_crossing : ¬
    CrossingIn diamondQuad.D diamondQuad.ab diamondQuad.cd DiamondCross
      diamondHom.1 {1} := by
  rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  have hz := hmem (γ.head hne) (List.head_mem hne)
  have hstart : γ.head hne = dv da ∨ γ.head hne = dv du ∨
      γ.head hne = dv db := by
    simpa [diamondQuad] using hhead
  rcases hstart with hstart | hstart | hstart <;> rw [hstart] at hz <;>
    simp_all [diamondHom, diamondHeight, da, db, du, do', dw, dv]

/-- Every vertex of the actual circuit is even, while the attempted constant
level `m = 1` is odd. -/
theorem diamond_circuit_even_and_level_odd :
    (∀ v ∈ boundaryList, SquareIce.EvenFace v) ∧ ¬ Even (1 : ℤ) := by
  constructor
  · intro v hv
    simp only [boundaryList, List.mem_cons, List.not_mem_nil, or_false,
      da, du, db, dc, dd, dw] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  · rintro ⟨k, hk⟩
    omega

/-- Countermodel to using (2.4) without its same-parity side condition. Every
other displayed boundary inequality at `k = 0` and the premise `m ≥ k` hold. -/
theorem diamond_level_collapse_needs_parity :
    DiamondAdmissible ∧
      BoundarySeparated diamondQuad diamondHom.1 0 ∧ (0 : ℤ) ≤ 1 ∧
      CrossingIn diamondQuad.D diamondQuad.ab diamondQuad.cd DiamondCross
        diamondHom.1 {t : ℤ | 1 ≤ t} ∧
      ¬ CrossingIn diamondQuad.D diamondQuad.ab diamondQuad.cd DiamondCross
        diamondHom.1 {1} := by
  refine ⟨diamond_admissible, diamond_boundarySeparated_zero, by decide, ?_,
    diamond_not_diagonal_eq_one_crossing⟩
  have hc := diamond_diagonal_gt_zero_crossing
  exact (crossingIn_congr (fun t : ℤ => by simp only [Set.mem_setOf_eq]; omega)).mp hc

end SquareIce.RaySpinka.PlanarDuality
