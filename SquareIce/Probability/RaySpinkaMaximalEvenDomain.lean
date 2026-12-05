import SquareIce.RaySpinka.FiniteAlternating
import SquareIce.Probability.RaySpinkaFiniteHeight
import SquareIce.Probability.RaySpinkaGeneralHeight

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! Maximal finite even domains with prescribed admissible boundary vertices.
The construction fills the bounded components of the complement of a union.
No ordering of a planar circuit, simplicity of a circuit, or probability
estimate is assumed. -/

namespace SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce SquareIce.RaySpinka FiniteColoringModel FiniteAlternating
open Set
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev V := ℤ × ℤ
abbrev Step (S : Set V) (v w : V) : Prop :=
  ColoringAdjacent v w ∧ v ∈ S ∧ w ∈ S
abbrev Reach (S : Set V) := Relation.ReflTransGen (Step S)

private lemma adj_symm {v w : V} (h : ColoringAdjacent v w) :
    ColoringAdjacent w v := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma reach_mono {S T : Set V} (hST : S ⊆ T) {v w : V}
    (h : Reach S v w) : Reach T v w := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hstep.1, hST hstep.2.1, hST hstep.2.2⟩

private lemma reach_symm {S : Set V} {v w : V} (h : Reach S v w) :
    Reach S w v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single
      ⟨adj_symm hstep.1, hstep.2.2, hstep.2.1⟩).trans ih

/-- The literal internal vertex boundary, as a finite subset of the lattice. -/
def bd (D : Finset V) : Finset V := (internalBoundary D).image Subtype.val

lemma mem_bd_iff {D : Finset V} {v : V} :
    v ∈ bd D ↔ v ∈ D ∧ ∃ w, w ∉ D ∧ ColoringAdjacent v w := by
  classical
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨u.2, ?_⟩
    rw [mem_internalBoundary] at hu
    rcases hu with he | hn | hw | hs
    · exact ⟨east u.1,he,Or.inl rfl⟩
    · exact ⟨north u.1,hn,Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨west u.1,hw,Or.inr (Or.inl (by simp [east,west]))⟩
    · exact ⟨south u.1,hs,Or.inr (Or.inr (Or.inr (by simp [north,south])))⟩
  · rintro ⟨hv,w,hw,ha⟩
    exact Finset.mem_image.mpr ⟨⟨v,hv⟩,
      FiniteHeight.boundary_of_adjacent_outside hv hw ha,rfl⟩

lemma bd_subset (D : Finset V) : bd D ⊆ D :=
  fun _ hv => (mem_bd_iff.mp hv).1

/-- Boundary points of a larger set cannot be strict interior points of a
smaller set containing them. -/
lemma mem_bd_of_subset {E D : Finset V} (hED : E ⊆ D) {v : V}
    (hv : v ∈ bd D) (he : v ∈ E) : v ∈ bd E := by
  obtain ⟨_,w,hw,ha⟩ := mem_bd_iff.mp hv
  exact mem_bd_iff.mpr ⟨he,w,fun h => hw (hED h),ha⟩

/-- Membership in the exterior component, specified using an anchor outside
an enclosing simply connected finite set. -/
def Outside (U : Finset V) (a v : V) : Prop :=
  v ∉ U ∧ Reach ((U : Set V)ᶜ) v a

private lemma outside_step {U : Finset V} {a v w : V}
    (hv : v ∉ U) (ha : ColoringAdjacent v w) (hw : Outside U a w) :
    Outside U a v :=
  ⟨hv, (Relation.ReflTransGen.single ⟨ha,hv,hw.1⟩).trans hw.2⟩

/-- Fill all components of the complement except the exterior one. -/
def fill (F U : Finset V) (a : V) : Finset V :=
  F.filter fun v => ¬ Outside U a v

lemma fill_subset (F U : Finset V) (a : V) : fill F U a ⊆ F :=
  fun _ hv => (Finset.mem_filter.mp hv).1

lemma subset_fill {F U : Finset V} (hUF : U ⊆ F) (a : V) :
    U ⊆ fill F U a := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨hUF hv, fun h => h.1 hv⟩

lemma notMem_fill_iff {F U : Finset V} (hUF : U ⊆ F)
    (hF : VertexConnected ((F : Set V)ᶜ)) {a v : V} (ha : a ∉ F) :
    v ∉ fill F U a ↔ Outside U a v := by
  constructor
  · intro hv
    by_cases h : v ∈ F
    · by_contra hout
      exact hv (Finset.mem_filter.mpr ⟨h,hout⟩)
    · refine ⟨fun hu => h (hUF hu), ?_⟩
      apply reach_mono (S := (F : Set V)ᶜ)
      · intro z hz hzU
        exact hz (hUF hzU)
      · exact hF.2 v h a ha
  · intro hv hf
    exact (Finset.mem_filter.mp hf).2 hv

private lemma outside_of_reach {U : Finset V} {a v w : V}
    (hv : Outside U a v) (h : Reach ((U : Set V)ᶜ) v w) : Outside U a w := by
  induction h with
  | refl => exact hv
  | tail _ hstep ih => exact outside_step hstep.2.2 (adj_symm hstep.1) ih

private lemma reach_fill_complement {F U : Finset V} (hUF : U ⊆ F)
    (hF : VertexConnected ((F : Set V)ᶜ)) {a v w : V} (ha : a ∉ F)
    (hv : Outside U a v) (h : Reach ((U : Set V)ᶜ) v w) :
    Reach ((fill F U a : Set V)ᶜ) v w := by
  induction h with
  | refl => exact .refl
  | tail hp he ih =>
    have hx := outside_of_reach hv hp
    have hy := outside_step he.2.2 (adj_symm he.1) hx
    exact ih.tail ⟨he.1,(notMem_fill_iff hUF hF ha).mpr hx,
      (notMem_fill_iff hUF hF ha).mpr hy⟩

private lemma reach_fill_to_root {F U : Finset V} (hUF : U ⊆ F)
    (hF : VertexConnected ((F : Set V)ᶜ))
    (hU : VertexConnected (U : Set V)) {a root v : V} (ha : a ∉ F)
    (hroot : root ∈ U) (h : Reach (F : Set V) v root)
    (hv : v ∈ fill F U a) : Reach (fill F U a : Set V) v root := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y he hp ih =>
    by_cases hxU : x ∈ U
    · exact reach_mono (subset_fill hUF a) (hU.2 x hxU root hroot)
    · have hy : y ∈ fill F U a := by
        by_contra hn
        have hout := (notMem_fill_iff hUF hF ha).mp hn
        have hx := outside_step hxU he.1 hout
        exact (notMem_fill_iff hUF hF ha).mpr hx hv
      exact Relation.ReflTransGen.head ⟨he.1,hv,hy⟩ (ih hy)

/-- Filling preserves connectedness and makes the complement connected. -/
theorem simplyConnected_fill {F U : Finset V} (hUF : U ⊆ F)
    (hF : FiniteSimplyConnected F) (hU : VertexConnected (U : Set V))
    {a : V} (ha : a ∉ F) : FiniteSimplyConnected (fill F U a) := by
  obtain ⟨root,hroot⟩ := hU.1
  have hrootF := subset_fill hUF a hroot
  refine ⟨⟨⟨root,hrootF⟩,?_⟩,⟨⟨a,fun h => ha (fill_subset F U a h)⟩,?_⟩⟩
  · intro v hv w hw
    have hvr := reach_fill_to_root hUF hF.complement hU ha hroot
      (hF.domain.2 v (fill_subset F U a hv) root (hUF hroot)) hv
    have hwr := reach_fill_to_root hUF hF.complement hU ha hroot
      (hF.domain.2 w (fill_subset F U a hw) root (hUF hroot)) hw
    exact hvr.trans (reach_symm hwr)
  · intro v hv w hw
    have hvo := (notMem_fill_iff hUF hF.complement ha).mp hv
    have hwo := (notMem_fill_iff hUF hF.complement ha).mp hw
    exact (reach_fill_complement hUF hF.complement ha hvo hvo.2).trans
      (reach_symm (reach_fill_complement hUF hF.complement ha hwo hwo.2))

/-- Filling introduces no new internal boundary vertices. -/
theorem bd_fill_subset {F U : Finset V} (hUF : U ⊆ F)
    (hF : VertexConnected ((F : Set V)ᶜ)) {a : V} (ha : a ∉ F) :
    bd (fill F U a) ⊆ bd U := by
  intro v hv
  obtain ⟨hf,w,hw,he⟩ := mem_bd_iff.mp hv
  have hwo := (notMem_fill_iff hUF hF ha).mp hw
  have hU : v ∈ U := by
    by_contra hn
    exact (notMem_fill_iff hUF hF ha).mpr (outside_step hn he hwo) hf
  exact mem_bd_iff.mpr ⟨hU,w,hwo.1,he⟩

/-- A finite simply connected set containing the target, with all its
boundary vertices even, contained in the permitted boundary set and in F. -/
def Admissible (F : Finset V) (root : V) (P : V → Prop) (E : Finset V) : Prop :=
  E ⊆ F ∧ root ∈ E ∧ FiniteSimplyConnected E ∧
    ∀ v ∈ bd E, EvenVertex v ∧ P v

/-- The union of two admissible sets is connected before filling. -/
private lemma connected_union {E G : Finset V} {root : V}
    (he : root ∈ E) (hg : root ∈ G)
    (hE : VertexConnected (E : Set V)) (hG : VertexConnected (G : Set V)) :
    VertexConnected ((E ∪ G : Finset V) : Set V) := by
  refine ⟨⟨root,Finset.mem_union_left _ he⟩,?_⟩
  have toRoot (v : V) (hv : v ∈ E ∪ G) : Reach ((E ∪ G : Finset V) : Set V) v root := by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact reach_mono (fun x hx => Finset.mem_union_left _ hx) (hE.2 v hv root he)
    · exact reach_mono (fun x hx => Finset.mem_union_right _ hx) (hG.2 v hv root hg)
  intro v hv w hw
  exact (toRoot v hv).trans (reach_symm (toRoot w hw))

private lemma bd_union_subset (E G : Finset V) : bd (E ∪ G) ⊆ bd E ∪ bd G := by
  intro v hv
  obtain ⟨hmem,w,hw,ha⟩ := mem_bd_iff.mp hv
  rcases Finset.mem_union.mp hmem with he | hg
  · exact Finset.mem_union_left _ (mem_bd_iff.mpr ⟨he,w,
      fun h => hw (Finset.mem_union_left _ h),ha⟩)
  · exact Finset.mem_union_right _ (mem_bd_iff.mpr ⟨hg,w,
      fun h => hw (Finset.mem_union_right _ h),ha⟩)

/-- The admissible domains are directed by inclusion; the larger domain is
explicitly the filled union. -/
theorem admissible_filled_union {F E G : Finset V} {root a : V} {P : V → Prop}
    (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (hE : Admissible F root P E) (hG : Admissible F root P G) :
    Admissible F root P (fill F (E ∪ G) a) ∧
      E ⊆ fill F (E ∪ G) a ∧ G ⊆ fill F (E ∪ G) a := by
  have hu : E ∪ G ⊆ F := Finset.union_subset hE.1 hG.1
  have hsub := subset_fill hu a
  refine ⟨⟨fill_subset F (E ∪ G) a,hsub (Finset.mem_union_left _ hE.2.1),
    simplyConnected_fill hu hF (connected_union hE.2.1 hG.2.1
      hE.2.2.1.domain hG.2.2.1.domain) ha,?_⟩,?_,?_⟩
  · intro v hv
    have hb := bd_union_subset E G (bd_fill_subset hu hF.complement ha hv)
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hE.2.2.2 v hb
    · exact hG.2.2.2 v hb
  · exact fun _ hv => hsub (Finset.mem_union_left _ hv)
  · exact fun _ hv => hsub (Finset.mem_union_right _ hv)

/-- The largest compatible domain exists whenever the finite family is
nonempty. Maximal cardinality and directedness give the inclusion maximum. -/
theorem exists_largest {F : Finset V} {root a : V} {P : V → Prop}
    (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (hne : ∃ E, Admissible F root P E) :
    ∃ E, Admissible F root P E ∧ ∀ G, Admissible F root P G → G ⊆ E := by
  classical
  let candidates := F.powerset.filter (Admissible F root P)
  have hm (G : Finset V) : G ∈ candidates ↔ Admissible F root P G := by
    simp only [candidates,Finset.mem_filter,Finset.mem_powerset]
    exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  obtain ⟨G,hG⟩ := hne
  have hnonempty : candidates.Nonempty := ⟨G,(hm G).mpr hG⟩
  obtain ⟨E,hE,hmax⟩ := Finset.exists_max_image candidates Finset.card hnonempty
  have he := (hm E).mp hE
  refine ⟨E,he,?_⟩
  intro B hb
  obtain ⟨hc,hec,hbc⟩ := admissible_filled_union hF ha he hb
  have hcard := hmax _ ((hm _).mpr hc)
  have heq := Finset.eq_of_subset_of_card_le hec hcard
  exact heq.symm ▸ hbc

/-- A boundary query for a possible largest domain cannot inspect the strict
interior of any still possible domain. -/
theorem query_preserves_interior {E G : Finset V} (hGE : G ⊆ E)
    {v : V} (hv : v ∈ bd E) : v ∉ G ∨ v ∈ bd G := by
  by_cases hg : v ∈ G
  · exact Or.inr (mem_bd_of_subset hGE hv hg)
  · exact Or.inl hg

/-- Any two lifts of a finite colouring differ by a constant on the connected
domain. In particular, a simply connected even domain whose boundary is
colour zero has constant integer boundary height. -/
theorem boundary_height_constant {E : Finset V} (hE : FiniteSimplyConnected E)
    (h : E → ℤ) (hstep : ∀ u v : E, ColoringAdjacent u.1 v.1 → |h u - h v| = 1)
    (hb : ∀ v ∈ internalBoundary E, EvenVertex v.1 ∧ (h v : ZMod 3) = 0)
    (a : E) (ha : a ∈ internalBoundary E) :
    ∀ v ∈ internalBoundary E, h v = h a := by
  let c : Coloring (squareLatticeModel E 0 1) := ⟨fun v => (h v : ZMod 3), by
    constructor
    · intro u v huv heq
      apply cast_ne_zero_of_abs_one (hstep u v huv)
      simp [Int.cast_sub,heq]
    · intro v hv
      change (h v : ZMod 3) = alternatingColor 0 1 v.1
      rw [(hb v hv).2]
      simp [alternatingColor,(hb v hv).1]⟩
  let g := colorToHeight E hE c
  have hgc (v : E) : (g.1 v : ZMod 3) = c.1 v := by
    have eq := (heightColorEquiv E hE).apply_symm_apply c
    exact congrArg (fun d : Coloring (squareLatticeModel E 0 1) => d.1 v) eq
  have hg0 (v : E) (hv : v ∈ internalBoundary E) : g.1 v = 0 := by
    rw [g.2.2 v hv]
    simp [parityHeight,(hb v hv).1]
  have ha0 : (h a : ZMod 3) = 0 := (hb a ha).2
  let g' : E → ℤ := fun v => g.1 v + h a
  have hconn : (RaySpinkaGeneralHeight.latticeGraph.induce (E : Set V)).Preconnected := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
    induction hE.domain.2 u hu v hv with
    | refl => exact .refl
    | tail _ huv ih => exact (ih huv.2.1).tail huv.1
  have hh : RaySpinkaGeneralHeight.IsHeightOn (E : Set V) h := fun {u v} huv => hstep u v huv
  have hg' : RaySpinkaGeneralHeight.IsHeightOn (E : Set V) g' := by
    intro u v huv
    change |g.1 u + h a - (g.1 v + h a)| = 1
    rw [show g.1 u + h a - (g.1 v + h a) = g.1 u - g.1 v by ring]
    exact g.2.1 u v huv
  have heq := RaySpinkaGeneralHeight.heightOn_ext_of_mod_three hconn
    (RaySpinkaGeneralHeight.heightOn_isProperColoringOn hh) hh hg'
    (fun _ => rfl) (fun v => by
      change ((g.1 v + h a : ℤ) : ZMod 3) = (h v : ZMod 3)
      simp only [Int.cast_add,hgc v,ha0,add_zero,c])
    a (by simp [g',hg0 a ha])
  intro v hv
  have hh' := congrFun heq v
  simpa [g',hg0 v hv] using hh'

end
end SquareIce.RaySpinka.MaximalEvenDomain
