import SquareIce.TorusLimit.DualBoundaryCycle
import SquareIce.Components.Geometry.BoundedOddComponent
import SquareIce.TorusLimit.ActualComponentPotentialValues

/-! # Exterior interface seeds on an actual bounded odd component

A rightmost odd face of a finite component has an incident northeast interface
square.  Its outside odd cell has an explicit eastward zero-form path to the
native exterior anchor.  This selects a genuine exterior interface square,
not an arbitrary dual cycle, and normalizes the component potential at all of
its vertices.  Ordering the whole exterior boundary and comparing its edge set
with the planar external boundary are separate tasks, not asserted here. -/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.TorusLimit

open InfiniteVolume

/-- An oriented unit square separating an inside odd face from an exterior
odd face, together with a zero-form escape from that exterior face.  The
component is the actual `BoundedOddComponent`, not an arbitrary finite set. -/
structure ExteriorInterfaceSeed {h : Lattice → ℤ} (C : BoundedOddComponent h) where
  u : Lattice
  z : Lattice
  v : Lattice
  w : Lattice
  even_u : EvenFace u
  even_z : EvenFace z
  odd_v : OddFace v
  odd_w : OddFace w
  diagonal : DiagonalAdjacent v w
  adj_uv : Adjacent u v
  adj_uw : Adjacent u w
  adj_zv : Adjacent z v
  adj_zw : Adjacent z w
  ne_uz : u ≠ z
  inside : v ∈ C.1
  outside : w ∉ C.1
  escape : ZeroConnected
    (componentForm 1 (evenSpin h) (complementComponent h C.representative)) w
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h)
      C.finite_complementComponent_representative).anchor

namespace ExteriorInterfaceSeed

variable {h : Lattice → ℤ} {C : BoundedOddComponent h} (S : ExteriorInterfaceSeed C)

/-- The even diagonal of an exterior interface square. -/
lemma evenDiagonal : DiagonalAdjacent S.u S.z ∧ S.u + S.z = S.v + S.w :=
  common_neighbours_diagonal S.diagonal S.adj_uv S.adj_uw S.adj_zv S.adj_zw S.ne_uz

/-- An exterior interface square is an actual dual-interface edge. -/
lemma dualBoundaryAdj : dualBoundaryAdj C.1 S.u S.z :=
  ⟨S.evenDiagonal.1, S.even_u, S.even_z, S.v, S.w, S.odd_v, S.odd_w,
    ⟨S.diagonal, Or.inl ⟨S.inside, S.outside⟩⟩, S.evenDiagonal.2⟩

/-- In particular it is an edge of the finite dual-interface graph. -/
lemma graphAdj : (dualBoundaryGraph C.1).Adj S.u S.z := S.dualBoundaryAdj

/-- The selected sign agrees on both even endpoints. -/
lemma agreement : AgreementDiagonal h S.u S.z := by
  have hset : complementComponent h C.representative = C.1 :=
    C.complementComponent_representative
  have hd : SquareIce.TorusLimit.dualBoundaryAdj (complementComponent h C.representative) S.u S.z :=
    hset.symm ▸ S.dualBoundaryAdj
  exact agreementDiagonal_of_dualBoundaryAdj_component C.2.2.choose_spec.1 hd

/-- The escape also certifies that the outside face is not in the component. -/
lemma outside' : S.w ∉ complementComponent h C.representative := by
  rw [C.complementComponent_representative]
  exact S.outside

/-- One even endpoint joins to the outside cell by a zero-form step. -/
lemma zeroStep_uw : ZeroStep
    (componentForm 1 (evenSpin h) (complementComponent h C.representative)) S.u S.w := by
  refine ⟨S.adj_uw, ?_⟩
  exact componentForm_even_not_mem 1 _ S.even_u S.outside'

/-- The other even endpoint likewise joins to the outside cell by zero. -/
lemma zeroStep_zw : ZeroStep
    (componentForm 1 (evenSpin h) (complementComponent h C.representative)) S.z S.w := by
  refine ⟨S.adj_zw, ?_⟩
  exact componentForm_even_not_mem 1 _ S.even_z S.outside'

/-- The first even endpoint has a zero-form escape to the native anchor. -/
lemma escape_u : ZeroConnected
    (componentForm 1 (evenSpin h) (complementComponent h C.representative)) S.u
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h)
      C.finite_complementComponent_representative).anchor := by
  exact Relation.ReflTransGen.head S.zeroStep_uw S.escape

/-- The second even endpoint has the same zero-form escape. -/
lemma escape_z : ZeroConnected
    (componentForm 1 (evenSpin h) (complementComponent h C.representative)) S.z
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h)
      C.finite_complementComponent_representative).anchor := by
  exact Relation.ReflTransGen.head S.zeroStep_zw S.escape

/-- Exterior interface vertices have zero native component potential. -/
theorem potential_u : C.potential S.u = 0 := by
  have heq := eq_of_zeroConnected (componentPotential_gradient h C.representative
    C.finite_complementComponent_representative) S.escape_u
  rw [componentPotential_anchor h C.representative
    C.finite_complementComponent_representative] at heq
  exact heq

/-- Both exterior endpoints, not just a chosen root, have zero potential. -/
theorem potential_z : C.potential S.z = 0 := by
  have heq := eq_of_zeroConnected (componentPotential_gradient h C.representative
    C.finite_complementComponent_representative) S.escape_z
  rw [componentPotential_anchor h C.representative
    C.finite_complementComponent_representative] at heq
  exact heq

/-- The outside odd cell also has zero native component potential. -/
theorem potential_w : C.potential S.w = 0 := by
  have heq := eq_of_zeroConnected (componentPotential_gradient h C.representative
    C.finite_complementComponent_representative) S.escape
  rw [componentPotential_anchor h C.representative
    C.finite_complementComponent_representative] at heq
  exact heq

/-- The inside odd face has potential equal to the exterior selected sign. -/
theorem potential_v : C.potential S.v = evenSpin h S.u := by
  have heq := componentPotential_gradient h C.representative
    C.finite_complementComponent_representative S.adj_uv
  change componentPotential h C.representative
    C.finite_complementComponent_representative S.v -
    componentPotential h C.representative
    C.finite_complementComponent_representative S.u =
    componentForm 1 (evenSpin h) (complementComponent h C.representative) S.u S.v at heq
  rw [componentForm_even_mem 1 _ S.even_u (by
    rw [C.complementComponent_representative]
    exact S.inside)] at heq
  simp only [one_mul] at heq
  change componentPotential h C.representative
    C.finite_complementComponent_representative S.v = evenSpin h S.u
  have hu : componentPotential h C.representative
      C.finite_complementComponent_representative S.u = 0 := S.potential_u
  rw [hu, sub_zero] at heq
  exact heq

/-- The selected inside value is genuinely nonzero in every model. -/
theorem potential_v_ne_zero : C.potential S.v ≠ 0 := by
  rw [S.potential_v]
  rcases evenSpin_eq_or h S.u with hs | hs <;> rw [hs] <;> norm_num

end ExteriorInterfaceSeed

/-- Every horizontal nearest-neighbour face step strictly to the right of a
component's largest first coordinate is a zero component-form step. -/
lemma zeroStep_horizontal_right_of_forall_fst_le
    {h : Lattice → ℤ} {F : Set Lattice} {M x : ℤ} {y : ℤ}
    (hbound : ∀ q ∈ F, q.1 ≤ M) (hx : M < x) :
    ZeroStep (componentForm 1 (evenSpin h) F) (x, y) (x + 1, y) := by
  refine ⟨Or.inl (by ext <;> simp), ?_⟩
  have hnext : M < x + 1 := by omega
  have hnot_source : (x, y) ∉ F := by
    intro hm
    have hb := hbound (x, y) hm
    change x ≤ M at hb
    omega
  have hnot_target : (x + 1, y) ∉ F := by
    intro hm
    have hb := hbound (x + 1, y) hm
    change x + 1 ≤ M at hb
    omega
  rcases evenFace_or_oddFace (x, y) with he | ho
  · rw [componentForm_even_not_mem 1 _ he hnot_target]
  · have ht : EvenFace (x + 1, y) :=
      evenFace_of_odd_adjacent (adjacent_symm (Or.inl (by ext <;> simp))) ho
    have hn : ¬ EvenFace (x, y) := not_evenFace_of_oddFace ho
    simp [componentForm, hn, ht, hnot_source]

/-- Any number of eastward steps beyond a component's rightmost face stays in
the zero-form exterior. -/
lemma zeroConnected_east_of_forall_fst_le
    {h : Lattice → ℤ} {F : Set Lattice} {M x : ℤ} {y : ℤ}
    (hbound : ∀ q ∈ F, q.1 ≤ M) (hx : M < x) (n : ℕ) :
    ZeroConnected (componentForm 1 (evenSpin h) F) (x, y) (x + (n : ℤ), y) := by
  induction n with
  | zero =>
      simpa only [Nat.cast_zero, add_zero, ZeroConnected] using
        (Relation.ReflTransGen.refl : ZeroConnected (componentForm 1 (evenSpin h) F) (x, y) (x, y))
  | succ n ih =>
      have hn : M < x + (n : ℤ) := by omega
      have hs := zeroStep_horizontal_right_of_forall_fst_le (h := h) hbound hn (y := y)
      have he := Relation.ReflTransGen.tail ih hs
      simpa only [Nat.cast_succ, add_assoc, ZeroConnected] using he

/-- The eastward escape from the northeast cell of a rightmost component face. -/
lemma escape_northeast_of_rightmost
    {h : Lattice → ℤ} {seed v : Lattice} (_hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hv : v ∈ complementComponent h seed)
    (hmax : ∀ q ∈ complementComponent h seed, q.1 ≤ v.1) :
    ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed))
      (v + (1, 1))
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor := by
  let R := finiteCoordinateBound hC
  let A : ℤ := (R : ℤ) + 2
  let w : Lattice := v + (1, 1)
  have hvbox := containedInBox_finiteCoordinateBound hC v hv
  have hvR : v.1 ≤ (R : ℤ) := (le_abs_self v.1).trans hvbox.1
  have hwA : w.1 ≤ A := by
    dsimp [w, A]
    omega
  have hx : v.1 < w.1 := by dsimp [w]; simp
  let n : ℕ := (A - w.1).natAbs
  have hn : (n : ℤ) = A - w.1 := Int.natAbs_of_nonneg (by omega)
  have heast : ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed))
      w (A, w.2) := by
    have hp := zeroConnected_east_of_forall_fst_le (h := h) hmax hx n (y := w.2)
    have heq : w.1 + (n : ℤ) = A := by rw [hn]; omega
    rw [show w.1 + (n : ℤ) = A from heq] at hp
    have hpair : (w.1 + (n : ℤ), w.2) = (A, w.2) := by rw [heq]
    exact hpair ▸ hp
  have hout : OutsideBox R (A, w.2) := by
    apply Or.inl
    dsimp [A, R]
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (finiteCoordinateBound hC : ℤ) + 2)]
    omega
  exact heast.trans (zeroConnected_to_exteriorAnchor
    (containedInBox_finiteCoordinateBound hC) hout)

/-- Every nonempty actual bounded odd component has an oriented exterior
interface square with a certified zero-form escape. -/
theorem exists_exteriorInterfaceSeed {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    Nonempty (ExteriorInterfaceSeed C) := by
  classical
  have hrep : C.representative ∈ C.1 := by
    rw [← C.complementComponent_representative]
    exact seed_mem_complementComponent h C.representative
  obtain ⟨v, hv, hmax⟩ := C.2.1.toFinset.exists_max_image (fun q : Lattice => q.1)
    ⟨C.representative, C.2.1.mem_toFinset.mpr hrep⟩
  have hvC : v ∈ C.1 := C.2.1.mem_toFinset.mp hv
  have hvcomp : v ∈ complementComponent h C.representative := by
    rw [C.complementComponent_representative]
    exact hvC
  have hvOdd : OddFace v := by
    apply oddFace_of_mem_complementComponent C.2.2.choose_spec.1 hvcomp
  have hw : v + (1, 1) ∉ C.1 := by
    intro hm
    have hh := hmax (v + (1, 1)) (C.2.1.mem_toFinset.mpr hm)
    change v.1 + 1 ≤ v.1 at hh
    omega
  let u : Lattice := v + (1, 0)
  let z : Lattice := v + (0, 1)
  let w : Lattice := v + (1, 1)
  have hu : EvenFace u := evenFace_east_of_oddFace hvOdd
  have hz : EvenFace z := evenFace_north_of_oddFace hvOdd
  have hwOdd : OddFace w := oddFace_northeast_of_oddFace hvOdd
  have hne : u ≠ z := by
    intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp [u, z] at hx hy
    omega
  have hescape : ZeroConnected
      (componentForm 1 (evenSpin h) (complementComponent h C.representative)) w
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h)
        C.finite_complementComponent_representative).anchor := by
    have hp := escape_northeast_of_rightmost C.2.2.choose_spec.1
      C.finite_complementComponent_representative hvcomp (by
        intro q hq
        apply hmax
        apply C.2.1.mem_toFinset.mpr
        have hset : complementComponent h C.representative = C.1 :=
          C.complementComponent_representative
        exact (hset ▸ hq))
    simpa only [w, BoundedOddComponent.representative] using hp
  exact ⟨{
    u := u
    z := z
    v := v
    w := w
    even_u := hu
    even_z := hz
    odd_v := hvOdd
    odd_w := hwOdd
    diagonal := Or.inl rfl
    adj_uv := Or.inr (Or.inl rfl)
    adj_uw := Or.inr (Or.inr (Or.inl (by dsimp [u, w]; abel)))
    adj_zv := Or.inr (Or.inr (Or.inr rfl))
    adj_zw := Or.inl (by dsimp [z, w]; abel)
    ne_uz := hne
    inside := hvC
    outside := hw
    escape := hescape }⟩

/-- A direct native consumer: every actual bounded component has an exterior
signed interface whose even potential vanishes and whose inside potential is
exactly the selected exterior sign. -/
theorem exists_exterior_potential_reconstruction {h : Lattice → ℤ}
    (C : BoundedOddComponent h) :
    ∃ u z v : Lattice, (dualBoundaryGraph C.1).Adj u z ∧
      C.potential u = 0 ∧ C.potential z = 0 ∧
      v ∈ C.1 ∧ C.potential v = evenSpin h u :=
  let S := Classical.choice (exists_exteriorInterfaceSeed C)
  ⟨S.u, S.z, S.v, S.graphAdj, S.potential_u, S.potential_z, S.inside, S.potential_v⟩

/-- The canonical rightmost exterior interface selected by the proved
existence theorem. -/
noncomputable def canonicalExteriorInterfaceSeed {h : Lattice → ℤ}
    (C : BoundedOddComponent h) : ExteriorInterfaceSeed C :=
  Classical.choice (exists_exteriorInterfaceSeed C)

/-- The canonical selection is a native nonconstant exterior client on every
actual bounded component index. -/
theorem canonicalExteriorInterfaceSeed_client {h : Lattice → ℤ}
    (C : BoundedOddComponent h) :
    (dualBoundaryGraph C.1).Adj (canonicalExteriorInterfaceSeed C).u
      (canonicalExteriorInterfaceSeed C).z ∧
    C.potential (canonicalExteriorInterfaceSeed C).u = 0 ∧
    C.potential (canonicalExteriorInterfaceSeed C).z = 0 ∧
    (canonicalExteriorInterfaceSeed C).v ∈ C.1 ∧
    C.potential (canonicalExteriorInterfaceSeed C).v =
      evenSpin h (canonicalExteriorInterfaceSeed C).u ∧
    C.potential (canonicalExteriorInterfaceSeed C).v ≠ 0 :=
  let S := canonicalExteriorInterfaceSeed C
  ⟨S.graphAdj, S.potential_u, S.potential_z, S.inside, S.potential_v,
    S.potential_v_ne_zero⟩

end SquareIce.TorusLimit
