import SquareIce.Probability.DCKMOCycleConnectivity
import Mathlib.Data.Set.Finite.Powerset

/-!
# Extremal lattice crossings with a fixed closing arc

We enclose the region on one side of a crossing with a fixed arc on
the outer rectangle. The exposed sides of the union of two such
regions contain a crossing. That crossing encloses both regions and
runs through faces observed from the exterior of either region.
Maximising the number of enclosed cells therefore selects an extremal
crossing and makes the selection stable under interior resampling.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity
open SimpleGraph

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The primal cells of a rectangle whose face corners range from
`l` to `r` and from `s` to `t`. -/
def rectangularPrimalCells (l r s t : ℤ) : Set Lattice :=
  Set.Ioc l r ×ˢ Set.Ioc s t

theorem rectangularPrimalCells_finite (l r s t : ℤ) : (rectangularPrimalCells l r s t).Finite :=
  (Set.finite_Ioc l r).prod (Set.finite_Ioc s t)

noncomputable instance (l r s t : ℤ) : Fintype (rectangularPrimalCells l r s t) :=
  (rectangularPrimalCells_finite l r s t).fintype

/-- A fixed closing path on the outer sides of a rectangle. A crossing
in the opposite direction can be joined to this path to form a cycle. -/
structure RectangularClosingArc {a b : Lattice} (C : latticeGraph.Walk b a) (l r s t : ℤ) : Prop where
  isPath : C.IsPath
  endpoints_ne : a ≠ b
  one_lt_length : 1 < C.length
  support_mem : ∀ x ∈ C.support, x ∈ Set.Icc l r ×ˢ Set.Icc s t
  edges_outer : C.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges (rectangularPrimalCells l r s t)

/-- A crossing with allowed vertices whose closure is a simple cycle. -/
structure BoundaryCrossing {a b : Lattice} (C : latticeGraph.Walk b a) (U : Set Lattice)
    (E : Set (Sym2 Lattice)) (p : latticeGraph.Walk a b) : Prop where
  isCycle : (p.append C).IsCycle
  support_mem : ∀ x ∈ p.support, x ∈ U
  edges_mem : ∀ e ∈ p.edges, e ∈ E

private theorem enclosing_support_bound {a b : Lattice} (C : latticeGraph.Walk b a)
    (p : latticeGraph.Walk a b) {B : Set Lattice}
    (hC : ∀ x ∈ C.support, x ∈ B) (hp : ∀ x ∈ p.support, x ∈ B) :
    ∀ x ∈ (p.append C).support, x ∈ B := by
  intro x hx
  rw [Walk.support_append] at hx
  exact (List.mem_append.mp hx).elim (hp x) (fun h => hC x (List.mem_of_mem_tail h))

private theorem closingArc_edges_subset_int_boundary {a b : Lattice} (C : latticeGraph.Walk b a)
    (p : latticeGraph.Walk a b) (hp : (p.append C).IsCycle)
    [Fintype (latticeCycleInterior (p.append C))] :
    C.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges (latticeCycleInterior (p.append C)) := by
  classical
  rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hp.isTrail]
  intro e he
  exact List.mem_toFinset.mpr (by
    rw [Walk.edges_append, List.mem_append]
    exact Or.inr (List.mem_toFinset.mp he))

private theorem union_tail_disjoint_of_cycle {a b : Lattice} (C : latticeGraph.Walk b a)
    (p q w : latticeGraph.Walk a b) (hp : (p.append C).IsCycle)
    (hq : (q.append C).IsCycle) (hw : w.IsPath) (hab : a ≠ b)
    (hW : ∀ e ∈ w.edges, e ∈ p.edges ∨ e ∈ q.edges) :
    w.support.tail.Disjoint C.support.tail := by
  have tail_disjoint (v : latticeGraph.Walk a b) (hv : (v.append C).IsCycle) :
      v.support.tail.Disjoint C.support.tail := by
    have h := hv.support_nodup
    rw [Walk.tail_support_append, List.nodup_append'] at h
    exact h.2.2
  rw [List.disjoint_left]
  intro x hx hxC
  have hn := hw.support_nodup
  rw [← w.cons_tail_support, List.nodup_cons] at hn
  have hxa : x ≠ a := fun h => hn.1 (h ▸ hx)
  obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne hab : ¬ w.Nil)).mp (List.mem_of_mem_tail hx)
  have ht (v : latticeGraph.Walk a b) (he : e ∈ v.edges) : x ∈ v.support.tail := by
    have hz := v.mem_support_of_mem_edges he hxe
    rw [← v.cons_tail_support, List.mem_cons] at hz
    exact hz.resolve_left hxa
  exact (hW e he).elim (fun h => tail_disjoint p hp (ht p h) hxC)
    (fun h => tail_disjoint q hq (ht q h) hxC)

/-- The exposed sides of the union of two enclosed regions contain a
crossing whose enclosed region contains both. Every vertex of the
new crossing has a primal corner outside each original region. -/
theorem exists_boundaryCrossing_envelope {a b : Lattice} {l r s t : ℤ}
    (C : latticeGraph.Walk b a) (hC : RectangularClosingArc C l r s t)
    {E : Set (Sym2 Lattice)} (p q : latticeGraph.Walk a b)
    (hp : BoundaryCrossing C (Set.Icc l r ×ˢ Set.Icc s t) E p)
    (hq : BoundaryCrossing C (Set.Icc l r ×ˢ Set.Icc s t) E q) :
    ∃ w : latticeGraph.Walk a b,
      BoundaryCrossing C (Set.Icc l r ×ˢ Set.Icc s t) E w ∧
      (∀ x ∈ w.support, x ∈ p.support ∨ x ∈ q.support) ∧
      latticeCycleInterior (p.append C) ∪ latticeCycleInterior (q.append C) ⊆
        latticeCycleInterior (w.append C) ∧
      ∀ x ∈ w.support, ¬ faceCorners x ⊆ latticeCycleInterior (p.append C) := by
  classical
  let A := latticeCycleInterior (p.append C)
  let B := latticeCycleInterior (q.append C)
  let U := A ∪ B
  let T := rectangularPrimalCells l r s t
  have hAf : A.Finite := latticeCycleInterior_finite _
  have hBf : B.Finite := latticeCycleInterior_finite _
  let _ : Fintype A := hAf.fintype
  let _ : Fintype B := hBf.fintype
  let _ : Fintype U := (hAf.union hBf).fintype
  have hA : A ⊆ T := latticeCycleInterior_subset_rectangle _ (enclosing_support_bound C p hC.support_mem hp.support_mem)
  have hB : B ⊆ T := latticeCycleInterior_subset_rectangle _ (enclosing_support_bound C q hC.support_mem hq.support_mem)
  have hU : U ⊆ T := union_subset hA hB
  have hCA : C.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges A :=
    closingArc_edges_subset_int_boundary C p hp.isCycle
  have hCB : C.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges B :=
    closingArc_edges_subset_int_boundary C q hq.isCycle
  have hCU : C.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges U := by
    intro e he
    exact mem_ambientGeneratedFaceBoundaryEdges_of_outer (subset_union_left : A ⊆ U)
      hU (hCA he) (hC.edges_outer he)
  obtain ⟨w, hwPath, hwSide⟩ := exists_path_along_boundary_without_arc C hC.isPath.isTrail hCU
  have hEA : ambientGeneratedFaceBoundaryEdges A = (p.append C).edges.toFinset :=
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hp.isCycle.isTrail
  have hEB : ambientGeneratedFaceBoundaryEdges B = (q.append C).edges.toFinset :=
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hq.isCycle.isTrail
  have hwEdges (e : Sym2 Lattice) (he : e ∈ w.edges) : e ∈ p.edges ∨ e ∈ q.edges := by
    have hb := ambientGeneratedFaceBoundaryEdges_union_subset (hwSide e he).1
    rw [Finset.mem_union, hEA, hEB, List.mem_toFinset, List.mem_toFinset, Walk.edges_append,
      Walk.edges_append, List.mem_append, List.mem_append] at hb
    exact hb.elim (fun h => Or.inl (h.resolve_right (hwSide e he).2))
      (fun h => Or.inr (h.resolve_right (hwSide e he).2))
  have hwCycle : (w.append C).IsCycle :=
    hwPath.isCycle_append hC.isPath
      (union_tail_disjoint_of_cycle C p q w hp.isCycle hq.isCycle hwPath hC.endpoints_ne hwEdges)
      (Or.inr hC.one_lt_length)
  have hSupport (x : Lattice) (hx : x ∈ w.support) : x ∈ p.support ∨ x ∈ q.support := by
    obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (Walk.not_nil_of_ne hC.endpoints_ne : ¬ w.Nil)).mp hx
    exact (hwEdges e he).elim (fun h => Or.inl (p.mem_support_of_mem_edges h hxe))
      (fun h => Or.inr (q.mem_support_of_mem_edges h hxe))
  have hwBox (x : Lattice) (hx : x ∈ w.support) : x ∈ Set.Icc l r ×ˢ Set.Icc s t :=
    (hSupport x hx).elim (hp.support_mem x) (hq.support_mem x)
  let D := latticeCycleInterior (w.append C)
  let _ : Fintype D := (latticeCycleInterior_finite _).fintype
  have hD : D ⊆ T := latticeCycleInterior_subset_rectangle _ (enclosing_support_bound C w hC.support_mem hwBox)
  have hCD : C.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges D :=
    closingArc_edges_subset_int_boundary C w hwCycle
  have hDU : ambientGeneratedFaceBoundaryEdges D ⊆ ambientGeneratedFaceBoundaryEdges U := by
    rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hwCycle.isTrail]
    intro e he
    have he' := List.mem_toFinset.mp he
    rw [Walk.edges_append, List.mem_append] at he'
    rcases he' with h | h
    · exact (hwSide _ h).1
    · exact hCU (List.mem_toFinset.mpr h)
  have hCn : C.edges ≠ [] := by
    intro h
    have hz : C.length = 0 := by rw [← Walk.length_edges, h]; rfl
    have := hC.one_lt_length
    omega
  let e₀ := C.edges.head hCn
  have he₀ : e₀ ∈ C.edges.toFinset := List.mem_toFinset.mpr (List.head_mem hCn)
  have hiA : (A ∩ D).Nonempty := inter_nonempty_of_shared_outer_side hA hD (hCA he₀) (hCD he₀) (hC.edges_outer he₀)
  have hiB : (B ∩ D).Nonempty := inter_nonempty_of_shared_outer_side hB hD (hCB he₀) (hCD he₀) (hC.edges_outer he₀)
  have hAD : A ⊆ D := subset_of_preconnected_of_ambient_boundary_subset subset_union_left
    (latticeCycleInterior_preconnected _ hp.isCycle) hiA hDU
  have hBD : B ⊆ D := subset_of_preconnected_of_ambient_boundary_subset subset_union_right
    (latticeCycleInterior_preconnected _ hq.isCycle) hiB hDU
  have hAllowed (e : Sym2 Lattice) (he : e ∈ w.edges) : e ∈ E :=
    (hwEdges e he).elim (hp.edges_mem e) (hq.edges_mem e)
  refine ⟨w, ⟨hwCycle, hwBox, hAllowed⟩, hSupport, union_subset hAD hBD, ?_⟩
  intro x hx hxA
  obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne hC.endpoints_ne : ¬ w.Nil)).mp hx
  exact not_faceCorners_subset_of_ambient_boundary (hwSide e he).1 hxe
    (hxA.trans (subset_union_left : A ⊆ U))

/-- A crossing of largest enclosed area contains the enclosed region
of every admissible crossing. -/
theorem exists_greatest_boundaryCrossing {a b : Lattice} {l r s t : ℤ}
    (C : latticeGraph.Walk b a) (hC : RectangularClosingArc C l r s t)
    {U : Set Lattice} {E : Set (Sym2 Lattice)} (hU : U ⊆ Set.Icc l r ×ˢ Set.Icc s t)
    (h : ∃ p, BoundaryCrossing C U E p) :
    ∃ p, BoundaryCrossing C U E p ∧
      ∀ q, BoundaryCrossing C U E q → latticeCycleInterior (q.append C) ⊆ latticeCycleInterior (p.append C) := by
  classical
  let S : Set (Set Lattice) := {A | ∃ p, BoundaryCrossing C U E p ∧ A = latticeCycleInterior (p.append C)}
  have hfin : S.Finite := (rectangularPrimalCells_finite l r s t).finite_subsets.subset (by
    rintro _ ⟨p, hp, rfl⟩
    exact latticeCycleInterior_subset_rectangle _
      (enclosing_support_bound C p hC.support_mem (fun _ hx => hU (hp.support_mem _ hx))))
  have hn : S.Nonempty := by
    obtain ⟨p, hp⟩ := h
    exact ⟨_, p, hp, rfl⟩
  obtain ⟨A, ⟨p, hp, rfl⟩, hmax⟩ := Set.exists_max_image S Set.ncard hfin hn
  refine ⟨p, hp, ?_⟩
  intro q hq
  obtain ⟨w, hw, hsupport, hs, _⟩ := exists_boundaryCrossing_envelope C hC p q
    ⟨hp.isCycle, fun x hx => hU (hp.support_mem x hx), hp.edges_mem⟩
    ⟨hq.isCycle, fun x hx => hU (hq.support_mem x hx), hq.edges_mem⟩
  have hwU : BoundaryCrossing C U E w :=
    ⟨hw.isCycle, fun x hx => (hsupport x hx).elim (hp.support_mem x) (hq.support_mem x), hw.edges_mem⟩
  have hncard := hmax _ (show latticeCycleInterior (w.append C) ∈ S from ⟨w, hwU, rfl⟩)
  have heq := Set.eq_of_subset_of_ncard_le (subset_union_left.trans hs) hncard
    (latticeCycleInterior_finite (w.append C))
  exact subset_union_right.trans (hs.trans heq.ge)

/-- An extremal crossing remains admissible and extremal if the allowed
vertices are changed only strictly inside its enclosed region. -/
theorem greatest_boundaryCrossing_stable {a b : Lattice} {l r s t : ℤ}
    (C : latticeGraph.Walk b a) (hC : RectangularClosingArc C l r s t)
    {U U' : Set Lattice} {E : Set (Sym2 Lattice)} (hU : U ⊆ Set.Icc l r ×ˢ Set.Icc s t)
    (hU' : U' ⊆ Set.Icc l r ×ˢ Set.Icc s t) (p : latticeGraph.Walk a b)
    (hp : BoundaryCrossing C U E p)
    (hgreat : ∀ q, BoundaryCrossing C U E q →
      latticeCycleInterior (q.append C) ⊆ latticeCycleInterior (p.append C))
    (hobs : ∀ x, (¬ faceCorners x ⊆ latticeCycleInterior (p.append C)) → (x ∈ U ↔ x ∈ U')) :
    BoundaryCrossing C U' E p ∧ ∀ q, BoundaryCrossing C U' E q →
      latticeCycleInterior (q.append C) ⊆ latticeCycleInterior (p.append C) := by
  classical
  let A := latticeCycleInterior (p.append C)
  let _ : Fintype A := (latticeCycleInterior_finite _).fintype
  have hpU' : BoundaryCrossing C U' E p := by
    refine ⟨hp.isCycle, fun x hx => ?_, hp.edges_mem⟩
    obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (Walk.not_nil_of_ne hC.endpoints_ne : ¬ p.Nil)).mp hx
    have hside : e ∈ ambientGeneratedFaceBoundaryEdges A := by
      rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hp.isCycle.isTrail,
        List.mem_toFinset, Walk.edges_append, List.mem_append]
      exact Or.inl he
    exact (hobs x (not_faceCorners_subset_of_ambient_boundary hside hxe)).mp (hp.support_mem x hx)
  refine ⟨hpU', fun q hq => ?_⟩
  obtain ⟨w, hw, hsupport, hs, hout⟩ := exists_boundaryCrossing_envelope C hC p q
    ⟨hp.isCycle, fun x hx => hU (hp.support_mem x hx), hp.edges_mem⟩
    ⟨hq.isCycle, fun x hx => hU' (hq.support_mem x hx), hq.edges_mem⟩
  have hwU : BoundaryCrossing C U E w :=
    ⟨hw.isCycle, fun x hx => (hobs x (hout x hx)).mpr ((hsupport x hx).elim (hpU'.support_mem x) (hq.support_mem x)),
      hw.edges_mem⟩
  exact subset_union_right.trans (hs.trans (hgreat w hwU))

private theorem eq_of_isPath_edges_toFinset_eq {X : Type*} [DecidableEq X]
    {G : SimpleGraph X} {a b : X} (p q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (h : p.edges.toFinset = q.edges.toFinset) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h q => simp at *
  | @cons u v w huv p ih =>
    have he₀ : s(u, v) ∈ (Walk.cons huv p).edges.toFinset := by simp
    have he : s(u, v) ∈ q.edges := List.mem_toFinset.mp (h ▸ he₀)
    cases q with
    | nil => simp at he
    | @cons u' v' w' huv' q =>
      have hv : v = v' := by simpa only [Walk.snd_cons] using hq.eq_snd_of_mem_edges he
      subst v'
      have hp' : p.IsPath := Walk.IsPath.mk' (List.nodup_cons.mp hp.support_nodup).2
      have hq' : q.IsPath := Walk.IsPath.mk' (List.nodup_cons.mp hq.support_nodup).2
      have hpe : s(u, v) ∉ p.edges := (List.nodup_cons.mp hp.isTrail.edges_nodup).1
      have hqe : s(u, v) ∉ q.edges := (List.nodup_cons.mp hq.isTrail.edges_nodup).1
      have heq : p.edges.toFinset = q.edges.toFinset := by
        ext e
        have heq := Finset.ext_iff.mp h e
        simp only [List.mem_toFinset, Walk.edges_cons, List.mem_cons] at heq ⊢
        by_cases h₀ : e = s(u, v)
        · subst e
          simp only [hpe, hqe]
        · simpa only [h₀, false_or] using heq
      exact congrArg (Walk.cons huv) (ih q hp' hq' heq)

private theorem boundaryCrossing_eq_of_enclosed_eq {a b : Lattice} {l r s t : ℤ}
    (C : latticeGraph.Walk b a) (hC : RectangularClosingArc C l r s t)
    {U : Set Lattice} {E : Set (Sym2 Lattice)} (p q : latticeGraph.Walk a b)
    (hp : BoundaryCrossing C U E p) (hq : BoundaryCrossing C U E q)
    (h : latticeCycleInterior (p.append C) = latticeCycleInterior (q.append C)) :
    p = q := by
  classical
  let f (V : {X : Set Lattice // X.Finite}) : Finset (Sym2 Lattice) :=
    let _ : Fintype (V.1 : Set Lattice) := V.2.fintype
    ambientGeneratedFaceBoundaryEdges V.1
  have hsame : f ⟨_, latticeCycleInterior_finite (p.append C)⟩ =
      f ⟨_, latticeCycleInterior_finite (q.append C)⟩ := congrArg f (Subtype.ext h)
  let _ : Fintype (latticeCycleInterior (p.append C)) := (latticeCycleInterior_finite _).fintype
  let _ : Fintype (latticeCycleInterior (q.append C)) := (latticeCycleInterior_finite _).fintype
  change ambientGeneratedFaceBoundaryEdges (latticeCycleInterior (p.append C)) =
    ambientGeneratedFaceBoundaryEdges (latticeCycleInterior (q.append C)) at hsame
  rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hp.isCycle.isTrail,
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ hq.isCycle.isTrail] at hsame
  have h₁ : p.edges.Disjoint C.edges := by
    have h := hp.isCycle.isTrail.edges_nodup
    rw [Walk.edges_append, List.nodup_append'] at h
    exact h.2.2
  have h₂ : q.edges.Disjoint C.edges := by
    have h := hq.isCycle.isTrail.edges_nodup
    rw [Walk.edges_append, List.nodup_append'] at h
    exact h.2.2
  have hCn : ¬ C.Nil := Walk.not_nil_of_ne hC.endpoints_ne.symm
  apply eq_of_isPath_edges_toFinset_eq p q
    (Walk.IsCycle.isPath_of_append_left hCn hp.isCycle)
    (Walk.IsCycle.isPath_of_append_left hCn hq.isCycle)
  ext e
  have he := Finset.ext_iff.mp hsame e
  simp only [List.mem_toFinset, Walk.edges_append, List.mem_append] at he ⊢
  exact ⟨fun h => (he.mp (Or.inl h)).resolve_right (h₁ h),
    fun h => (he.mpr (Or.inl h)).resolve_right (h₂ h)⟩

/-- The greatest enclosed region determines a unique crossing from its
bottom endpoint to its top endpoint. -/
theorem existsUnique_greatest_boundaryCrossing {a b : Lattice} {l r s t : ℤ}
    (C : latticeGraph.Walk b a) (hC : RectangularClosingArc C l r s t)
    {U : Set Lattice} {E : Set (Sym2 Lattice)} (hU : U ⊆ Set.Icc l r ×ˢ Set.Icc s t)
    (h : ∃ p, BoundaryCrossing C U E p) :
    ∃! p, BoundaryCrossing C U E p ∧ ∀ q, BoundaryCrossing C U E q →
      latticeCycleInterior (q.append C) ⊆ latticeCycleInterior (p.append C) := by
  obtain ⟨p, hp, hm⟩ := exists_greatest_boundaryCrossing C hC hU h
  refine ⟨p, ⟨hp, hm⟩, fun q hq => ?_⟩
  exact boundaryCrossing_eq_of_enclosed_eq C hC q p hq.1 hp
    (Set.Subset.antisymm (hm q hq.1) (hq.2 p hp))

end SquareIce.RaySpinka.DCKMOBoundaryPushing
