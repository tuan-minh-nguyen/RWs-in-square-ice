import SquareIce.TorusLimit.PlanarExternalEnclosure

/-!
Source draft against bc0dfbf1d2df29e819774c4d5fb53a78b61bf43d;
elaboration repaired and checked privately at fffeaee8.
The physical component type is the existing BoundedOddComponent.
The proof compares the native zero-form paths of two actual components.
No nesting or probabilistic assumption is used in the deterministic core.
-/

open Set Classical
open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Components
open SquareIce.TorusLimit.PlanarExternalEnclosure

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section

variable {h : Lattice → ℤ}

abbrev Comp (h : Lattice → ℤ) := BoundedOddComponent h

def form (C : Comp h) : FaceOneForm :=
  componentForm 1 (evenSpin h) (complementComponent h C.representative)

def anchor (C : Comp h) : Lattice :=
  (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h)
    C.finite_complementComponent_representative).anchor

lemma gradient (C : Comp h) : HasGradient C.potential (form C) :=
  componentPotential_gradient h C.representative C.finite_complementComponent_representative

lemma potential_anchor (C : Comp h) : C.potential (anchor C) = 0 :=
  componentPotential_anchor h C.representative C.finite_complementComponent_representative

lemma representative_mem (C : Comp h) : C.representative ∈ C.1 := by
  rw [← C.complementComponent_representative]
  exact seed_mem_complementComponent h _

lemma odd_of_mem (C : Comp h) {v : Lattice} (hv : v ∈ C.1) : OddFace v := by
  apply oddFace_of_mem_complementComponent (h := h) (seed := C.representative)
    C.2.2.choose_spec.1
  rwa [C.complementComponent_representative]

lemma comp_eq_of_common_mem {C D : Comp h} {v : Lattice}
    (hvC : v ∈ C.1) (hvD : v ∈ D.1) : C = D := by
  have hc : v ∈ complementComponent h C.representative := by
    rwa [C.complementComponent_representative]
  have hd : v ∈ complementComponent h D.representative := by
    rwa [D.complementComponent_representative]
  have he : Relation.EqvGen (OddOpenStep h) C.representative D.representative :=
    Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.symm _ _ hd)
  apply Subtype.ext
  rw [← C.complementComponent_representative, ← D.complementComponent_representative]
  ext z
  exact ⟨fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ he) hz,
    fun hz => Relation.EqvGen.trans _ _ _ he hz⟩

/-- Every native potential is constant on every physical odd component. -/
lemma cross_const (C D : Comp h) {v : Lattice} (hv : v ∈ D.1) :
    C.potential v = C.potential D.representative := by
  have hp : Relation.EqvGen (OddOpenStep h) D.representative v := by
    change v ∈ complementComponent h D.representative
    rwa [D.complementComponent_representative]
  have aux : ∀ {x y : Lattice}, Relation.EqvGen (OddOpenStep h) x y →
      C.potential x = C.potential y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact componentPotential_eq_of_openStep_actual (gradient C) hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
  exact (aux hp).symm

/-- For distinct components the constancy extends to adjacent even faces. -/
lemma cross_const_neighbor {C D : Comp h} (hne : C ≠ D)
    {u v : Lattice} (hu : EvenFace u) (huv : Adjacent u v) (hv : v ∈ D.1) :
    C.potential u = C.potential D.representative := by
  have hvC : v ∉ complementComponent h C.representative := by
    rw [C.complementComponent_representative]
    intro hv'
    exact hne (comp_eq_of_common_mem hv' hv)
  have hg := gradient C huv
  change C.potential v - C.potential u =
    componentForm 1 (evenSpin h) (complementComponent h C.representative) u v at hg
  rw [componentForm_even_not_mem 1 _ hu hvC] at hg
  linarith [cross_const C D hv]

/-- The potential of C stays constant along a C-zero path. If that value
is different from its value on D, the path does not meet D and is also
D-zero. -/
lemma zeroPath_other (C D : Comp h) {x y : Lattice}
    (hne : C.potential x ≠ C.potential D.representative)
    (p : ZeroConnected (form C) x y) : ZeroConnected (form D) x y := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w z hxw hstep ih =>
    have hw : C.potential x = C.potential w := eq_of_zeroConnected (gradient C) hxw
    have hz : C.potential x = C.potential z :=
      eq_of_zeroConnected (gradient C) (hxw.tail hstep)
    have hwD : w ∉ complementComponent h D.representative := by
      rw [D.complementComponent_representative]
      intro hwmem
      exact hne (hw.trans (cross_const C D hwmem))
    have hzD : z ∉ complementComponent h D.representative := by
      rw [D.complementComponent_representative]
      intro hzmem
      exact hne (hz.trans (cross_const C D hzmem))
    exact ih.tail ⟨hstep.1, by simp [form, componentForm, hwD, hzD]⟩

lemma fill_iff (C : Comp h) (x : Lattice) :
    x ∈ C.fill ↔ ¬ ZeroConnected (form C) x (anchor C) := Iff.rfl

lemma path_symm (C : Comp h) {x y : Lattice} (p : ZeroConnected (form C) x y) :
    ZeroConnected (form C) y x :=
  zeroConnected_symm (componentForm_skew 1 (evenSpin h) _) p

/-- A common exterior vertex is available because both excluded sets are finite. -/
lemma exists_common_exterior (C D : Comp h) :
    ∃ a : Lattice, ZeroConnected (form C) a (anchor C) ∧
      ZeroConnected (form D) a (anchor D) := by
  let EC := exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h)
    C.finite_complementComponent_representative
  let ED := exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h)
    D.finite_complementComponent_representative
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (EC.excluded ∪ ED.excluded)
  refine ⟨a, EC.path a ?_, ED.path a ?_⟩
  · intro hc
    exact ha (Finset.mem_union_left _ hc)
  · intro hd
    exact ha (Finset.mem_union_right _ hd)

/-- A nonzero cross-potential forces actual discrete fill inclusion. -/
lemma fill_subset_of_cross_ne (C D : Comp h)
    (hne : C.potential D.representative ≠ 0) : D.fill ⊆ C.fill := by
  intro x hx
  apply (fill_iff C x).mpr
  intro px
  have hx0 : C.potential x = 0 :=
    (eq_of_zeroConnected (gradient C) px).trans (potential_anchor C)
  obtain ⟨a, paC, paD⟩ := exists_common_exterior C D
  have hxne : C.potential x ≠ C.potential D.representative := by
    rw [hx0]
    exact Ne.symm hne
  have path : ZeroConnected (form C) x a := px.trans (path_symm C paC)
  exact (fill_iff D x).mp hx ((zeroPath_other C D hxne path).trans paD)

/-- The inclusion is strict for distinct physical components. -/
lemma fill_ssubset_of_cross_ne {C D : Comp h} (hCD : C ≠ D)
    (hne : C.potential D.representative ≠ 0) : D.fill ⊂ C.fill := by
  have hsub := fill_subset_of_cross_ne C D hne
  refine ⟨hsub, ?_⟩
  intro hrev
  obtain ⟨u, v, hu, huv, hv, pu⟩ := exists_exterior_boundary_complementComponent h
    C.2.2.choose_spec.1 C.finite_complementComponent_representative
  have hvC : v ∈ C.1 := by rwa [← C.complementComponent_representative]
  have hvfill : v ∈ C.fill :=
    complementComponent_subset_dualFill C.2.2.choose_spec.1
      C.finite_complementComponent_representative hv
  have huNot : u ∉ C.fill := fun hh => (fill_iff C u).mp hh pu
  have huNotD : u ∉ D.fill := fun hh => huNot (hsub hh)
  have huPathD : ZeroConnected (form D) u (anchor D) := by
    by_contra hn
    exact huNotD ((fill_iff D u).mpr hn)
  have hvNotD : v ∉ complementComponent h D.representative := by
    rw [D.complementComponent_representative]
    intro hd
    exact hCD (comp_eq_of_common_mem hvC hd)
  have hzero : form D u v = 0 := componentForm_even_not_mem 1 _ hu hvNotD
  have hstep : ZeroStep (form D) v u := by
    refine ⟨adjacent_symm huv, ?_⟩
    change componentForm 1 (evenSpin h) (complementComponent h D.representative) v u = 0
    rw [componentForm_skew 1 (evenSpin h) _ huv]
    change -form D u v = 0
    rw [hzero, neg_zero]
  have hvPath : ZeroConnected (form D) v (anchor D) :=
    (Relation.ReflTransGen.single hstep).trans huPathD
  exact (fill_iff D v).mp (hrev hvfill) hvPath

lemma cross_not_both {C D : Comp h} (hCD : C ≠ D)
    (hne : C.potential D.representative ≠ 0) :
    D.potential C.representative = 0 := by
  by_contra hn
  exact (fill_ssubset_of_cross_ne hCD hne).2 (fill_subset_of_cross_ne D C hn)

/-- At an active face, C has a C-zero path to its odd component or an
adjacent even face. The exterior alternative is impossible. -/
lemma active_reaches (C : Comp h) {x : Lattice} (hx : C.potential x ≠ 0) :
    (∃ v ∈ C.1, ZeroConnected (form C) x v) ∨
    (∃ u v, EvenFace u ∧ Adjacent u v ∧ v ∈ C.1 ∧ ZeroConnected (form C) x u) := by
  rcases componentPotential_cover_actual h C.representative
      C.finite_complementComponent_representative x with hp | ⟨v,hv,hp⟩ | ⟨u,v,hu,huv,hv,hp⟩
  · exact (hx ((eq_of_zeroConnected (gradient C) hp).trans (potential_anchor C))).elim
  · exact Or.inl ⟨v, by rwa [← C.complementComponent_representative], hp⟩
  · exact Or.inr ⟨u,v,hu,huv,by rwa [← C.complementComponent_representative],hp⟩

/-- Comparing potentials at a face with the cross-potential on C. -/
lemma cross_value_at_active {C D : Comp h} (hCD : C ≠ D)
    {x : Lattice} (hx : C.potential x ≠ 0)
    (hd : C.potential x ≠ C.potential D.representative) :
    D.potential x = D.potential C.representative := by
  rcases active_reaches C hx with ⟨v,hv,p⟩ | ⟨u,v,hu,huv,hv,p⟩
  · exact (eq_of_zeroConnected (gradient D) (zeroPath_other C D hd p)).trans
      (cross_const D C hv)
  · exact (eq_of_zeroConnected (gradient D) (zeroPath_other C D hd p)).trans
      (cross_const_neighbor hCD.symm hu huv hv)

/-- The key dichotomy: at a common active face exactly one cross-potential
is nonzero. This works also for equal exterior signs. -/
lemma cross_ne_or_cross_ne {C D : Comp h} (hCD : C ≠ D) {x : Lattice}
    (hxC : C.potential x ≠ 0) (hxD : D.potential x ≠ 0) :
    C.potential D.representative ≠ 0 ∨ D.potential C.representative ≠ 0 := by
  by_cases hc : C.potential D.representative = 0
  · right
    have he := cross_value_at_active hCD hxC (by simpa only [hc] using hxC)
    exact fun hn => hxD (he.trans hn)
  · exact Or.inl hc

/-- Outer potential agrees at the common active face and on the inner
component. -/
lemma outer_value_at_active {C D : Comp h} (hCD : C ≠ D) {x : Lattice}
    (hxD : D.potential x ≠ 0) (hcross : C.potential D.representative ≠ 0) :
    C.potential x = C.potential D.representative := by
  have hzero := cross_not_both hCD hcross
  exact cross_value_at_active hCD.symm hxD (by simpa only [hzero] using hxD)

end
end SquareIce.TorusLimit.O1PhysicalNesting
