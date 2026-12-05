import SquareIce.TorusLimit.PolarGeometry
import SquareIce.Components.O1CrossingWinding

set_option warningAsError true

/-! Unelaborated candidate. Close an actual finite polygon excursion by
its straight endpoint segment, and compute its winding. The closure is
only used for the deterministic separation argument; it is not asserted
to be a signed agreement circuit. -/

open scoped BigOperators
open Set Classical Pick Pick.LatticePolygon
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking
open SquareIce.TorusLimit SquareIce.OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.O1CrossingWinding

noncomputable section

/-- Indexing a closed nonempty vertex list before its final wrap. -/
lemma closedListPolygon_succ_val {γ : List Pick.Pt} (hγ : 2 ≤ γ.length)
    [NeZero γ.length] (i : ZMod γ.length) (hi : i.val+1 < γ.length) :
    (i+1).val = i.val+1 := by
  calc
    (i+1).val = i.val+(1 : ZMod γ.length).val :=
      ZMod.val_add_of_lt (by rw [ZMod.val_one'' (by omega : γ.length≠1)]; exact hi)
    _ = _ := by rw [ZMod.val_one'' (by omega : γ.length≠1)]

lemma closedListPolygon_wrap_val {γ : List Pick.Pt} (hγ : 2 ≤ γ.length)
    [NeZero γ.length] (i : ZMod γ.length) (hi : i.val+1 = γ.length) :
    (i+1).val = 0 := by
  rw [ZMod.val_add,ZMod.val_one'' (by omega : γ.length ≠ 1),hi,Nat.mod_self]

/-- The closure of an arbitrary nonempty list has the original path
trace plus just its closing segment. No simplicity or diagonality of
the closing segment is assumed. -/
theorem closedListPolygon_boundary_subset_trace_union
    (γ : List Pick.Pt) (hγ : 2 ≤ γ.length) :
    (closedListPolygon γ (by omega)).boundary ⊆
      PathTrace γ ∪ segment ℝ
        (Pick.toReal (γ[γ.length-1]'(by omega))) (Pick.toReal (γ[0]'(by omega))) := by
  classical
  let _ : NeZero γ.length := ⟨by omega⟩
  intro p hp
  rw [Pick.LatticePolygon.boundary,Set.mem_iUnion] at hp
  obtain ⟨i,hi⟩ := hp
  change ZMod γ.length at i
  have hval : i.val < γ.length := i.val_lt
  change p ∈ segment ℝ
    (Pick.toReal (γ[i.val]'hval))
    (Pick.toReal (γ[(i+1).val]'(i+1).val_lt)) at hi
  by_cases hnext : i.val+1 < γ.length
  · left
    have hs := closedListPolygon_succ_val hγ i hnext
    have hget : γ[(i+1).val]'(i+1).val_lt = γ[i.val+1]'hnext := by
      apply (List.getElem_eq_iff _).mpr
      rw [hs,List.getElem?_eq_getElem hnext]
    exact ⟨γ[i.val],γ[i.val+1],consecutive_getElem hnext,
      by simpa only [hget,toPlane,Pick.toReal] using hi⟩
  · right
    have he : i.val+1=γ.length := by omega
    have hi' : i.val=γ.length-1 := by omega
    have hs := closedListPolygon_wrap_val hγ i he
    have hget : γ[(i+1).val]'(i+1).val_lt = γ[0]'(by omega) := by
      apply (List.getElem_eq_iff _).mpr
      rw [hs,List.getElem?_eq_getElem (by omega)]
    simpa only [hi',hget] using hi

/-- The actual returning arc. All its intermediate vertices are strictly
on the interior side of the integer cut; its first contact is high and
its last contact is low. Only the original circuit is used for its trace. -/
structure ReturnArc (O : Pick.LatticePolygon) (l y : ℤ) where
  vertices : List Pick.Pt
  len : 3 ≤ vertices.length
  headLevel : (vertices[0]'(by omega)).2 = l
  lastLevel : (vertices[vertices.length-1]'(by omega)).2 = l
  headHigh : y+2 ≤ (vertices[0]'(by omega)).1
  lastLow : (vertices[vertices.length-1]'(by omega)).1+2 ≤ y
  interior : ∀ k (hk : k<vertices.length), 0<k → k+1<vertices.length →
    l < (vertices[k]'hk).2
  unitStep : ∀ k (hk : k+1<vertices.length),
    ((vertices[k+1]'hk).2=(vertices[k]'(by omega)).2+1 ∨
      (vertices[k]'(by omega)).2=(vertices[k+1]'hk).2+1) ∧
    (-1 ≤ (vertices[k+1]'hk).1-(vertices[k]'(by omega)).1 ∧
      (vertices[k+1]'hk).1-(vertices[k]'(by omega)).1 ≤ 1)
  trace : PathTrace vertices ⊆ O.boundary
  diagonal : vertices.IsChain DiagonalAdjacent
  onVertices : ∀ z∈vertices, ∃ i : ZMod O.n, z=O.vert i

def ReturnArc.polygon {O : Pick.LatticePolygon} {l y : ℤ}
    (A : ReturnArc O l y) : Pick.LatticePolygon :=
  closedListPolygon A.vertices (by have := A.len; omega)

/-- The explicit two contacts of the constructed closing polygon
are the only edges spanning the first half-integer line. -/
theorem ReturnArc.winding_one {O : Pick.LatticePolygon} {l y : ℤ}
    (A : ReturnArc O l y) (δ : ℝ) (hδ : -(1/2 : ℝ)≤δ ∧ δ≤1/2) :
    A.polygon.winding ((y : ℝ)+δ,(l : ℝ)+1/2)=1 := by
  classical
  have hlen : 3≤A.vertices.length := A.len
  have hn0 : A.polygon.n≠0 := by change A.vertices.length≠0; omega
  have hn1 : A.polygon.n≠1 := by change A.vertices.length≠1; omega
  let _ : NeZero A.polygon.n := ⟨hn0⟩
  have hsucc (i : ZMod A.polygon.n) (hi : i.val+1<A.vertices.length) :
      (i+1).val=i.val+1 := by
    calc
      (i+1).val = i.val+(1 : ZMod A.polygon.n).val :=
        ZMod.val_add_of_lt (by
          rw [ZMod.val_one'' hn1]
          exact hi)
      _ = _ := by rw [ZMod.val_one'' hn1]
  have hwrap (i : ZMod A.polygon.n) (hi : i.val+1=A.vertices.length) :
      (i+1).val=0 := by
    rw [ZMod.val_add,ZMod.val_one'' hn1,hi]
    exact Nat.mod_self _
  let j : ZMod A.polygon.n := (A.vertices.length-2 : ℕ)
  have hjval : j.val=A.vertices.length-2 :=
    ZMod.val_natCast_of_lt (by
      change A.vertices.length-2<A.vertices.length
      omega)
  have hjlt : j.val+1<A.vertices.length := by omega
  have hnextj : (j+1).val=A.vertices.length-1 := by
    calc
      (j+1).val = j.val+1 := hsucc j hjlt
      _ = _ := by omega
  have hnext0 : ((0 : ZMod A.polygon.n)+1).val=1 := by
    simp only [zero_add,ZMod.val_one'' hn1]
  have hv (i : ZMod A.polygon.n) : A.polygon.vert i=A.vertices[i.val]'i.val_lt := rfl
  have hfirst := A.unitStep 0 (by omega)
  have hlast := A.unitStep (A.vertices.length-2) (by omega)
  simp only [Nat.zero_add] at hfirst
  have hfirstIn := A.interior 1 (by omega) (by omega) (by omega)
  have hlastIn := A.interior (A.vertices.length-2) (by omega) (by omega) (by omega)
  have hfirstLevel : (A.vertices[1]'(by omega)).2=l+1 := by
    have h0 := A.headLevel
    rcases hfirst.1 with h|h <;> omega
  have hlastLevel : (A.vertices[A.vertices.length-2]'(by omega)).2=l+1 := by
    have h0 := A.lastLevel
    have he : A.vertices.length-2+1=A.vertices.length-1 := by omega
    simp only [he] at hlast
    rcases hlast.1 with h|h <;> omega
  change A.polygon.winding _=1
  apply winding_returnPolygon_eq_one A.polygon l y δ hδ 0 j
  · simp only [hv 0,ZMod.val_zero]
    exact A.headLevel
  · simp only [hv (0+1),hnext0]
    exact hfirstLevel
  · simp only [hv 0,hv (0+1),hnext0,ZMod.val_zero]
    exact hfirst.2
  · simp only [hv 0,ZMod.val_zero]
    exact A.headHigh
  · simp only [hv (j+1),hnextj]
    exact A.lastLevel
  · simp only [hv j,hjval]
    exact hlastLevel
  · simp only [hv j,hv (j+1),hjval,hnextj]
    have he : A.vertices.length-2+1=A.vertices.length-1 := by omega
    simp only [he] at hlast
    constructor <;> linarith [hlast.2.1,hlast.2.2]
  · simp only [hv (j+1),hnextj]
    exact A.lastLow
  · intro i hi0 hij
    have hil : i.val<A.vertices.length := i.val_lt
    have hip : 0 < i.val := by
      by_contra hn
      apply hi0
      exact (ZMod.val_eq_zero _).mp (by omega)
    have hne : i.val≠A.vertices.length-2 := by
      intro he
      apply hij
      exact ZMod.val_injective _ (he.trans hjval.symm)
    by_cases hn : i.val+1<A.vertices.length
    · right
      have hs := hsucc i hn
      simp only [hv i,hv (i+1),hs]
      have h1 := A.interior i.val hil hip (by omega)
      have h2 := A.interior (i.val+1) hn (by omega) (by omega)
      exact ⟨by omega,by omega⟩
    · left
      have he : i.val+1=A.vertices.length := by omega
      have hi : i.val=A.vertices.length-1 := by omega
      have hs := hwrap i he
      simp only [hv i,hv (i+1),hi,hs]
      exact ⟨A.lastLevel.le,A.headLevel.le⟩

/-- An actual return arc reaches the far side of the inner crossing.
S is the connected part of the inner crossing after its initial
point, so it avoids the original circuit and the closing segment. -/
theorem ReturnArc.exists_vertex_reaches_farSide
    {O : Pick.LatticePolygon} {l y b : ℤ} (A : ReturnArc O l y)
    (δ : ℝ) (hδ : -(1/2 : ℝ)≤δ ∧ δ≤1/2)
    (S : Set (ℝ × ℝ)) (hS : IsPreconnected S) (hdis : S ⊆ O.boundaryᶜ)
    (hprogress : ∀ z∈S,(l : ℝ)<z.2)
    (hp : ((y : ℝ)+δ,(l : ℝ)+1/2)∈S)
    (q : ℝ × ℝ) (hq : q∈S) (hfar : (b : ℝ)=q.2) :
    ∃ k : ℕ, ∃ hk : k<A.vertices.length, b≤(A.vertices[k]'hk).2 := by
  classical
  by_contra hn
  have havoid : S ⊆ A.polygon.boundaryᶜ := by
    intro z hz hzb
    have hh := closedListPolygon_boundary_subset_trace_union A.vertices
      (by have := A.len; omega) hzb
    rcases hh with ht|hs
    · exact hdis hz (A.trace ht)
    · rw [segment_eq_image] at hs
      obtain ⟨t,ht,he⟩ := hs
      have he2 := congrArg Prod.snd he
      simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,Pick.toReal_snd,
        A.headLevel,A.lastLevel] at he2
      have hline : z.2=(l : ℝ) := by nlinarith
      exact (not_lt_of_ge hline.le) (hprogress z hz)
  apply not_returnPolygon_below_farSide A.polygon hS havoid hp hq
    (A.winding_one δ hδ)
  intro i
  have hk : i.val<A.vertices.length := i.val_lt
  have hb : (A.vertices[i.val]'hk).2<b := by
    by_contra hn'
    exact hn ⟨i.val,hk,by omega⟩
  change ((A.vertices[i.val]'hk).2 : ℝ)≤q.2
  rw [← hfar]
  exact_mod_cast hb.le

/-- Append one genuine adjacent vertex at the last entry of a chain. -/
lemma isChain_append_singleton_of_last {α : Type*} {R : α → α → Prop}
    {γ : List α} {a b : α} (hγ : γ.IsChain R)
    (hlast : γ.getLast?=some a) (hab : R a b) :
    (γ++[b]).IsChain R := by
  induction γ with
  | nil => simp at hlast
  | cons c cs ih =>
      cases cs with
      | nil =>
          have he : c=a := by simpa using hlast
          subst c
          exact List.isChain_cons_cons.mpr ⟨hab,by simp⟩
      | cons d ds =>
          have hs := (List.isChain_cons_cons.mp hγ).1
          have ht := (List.isChain_cons_cons.mp hγ).2
          have hlast' : (d::ds).getLast?=some a := by
            simpa only [List.getLast?_cons_cons] using hlast
          exact List.isChain_cons_cons.mpr ⟨hs,ih ht hlast'⟩

lemma cycleAdj_diagonal {O : Pick.LatticePolygon}
    (hdiag : ∀ i, DiagonalAdjacent (O.vert i) (O.vert (i+1)))
    {i j : ZMod O.n} (h : CycleAdj O i j) :
    DiagonalAdjacent (O.vert i) (O.vert j) := by
  rcases h with h|h
  · subst j; exact hdiag i
  · subst i; exact diagonalAdjacent_symm (hdiag j)

lemma cycleAdj_segment_subset {O : Pick.LatticePolygon}
    {i j : ZMod O.n} (h : CycleAdj O i j) :
    segment ℝ (Pick.toReal (O.vert i)) (Pick.toReal (O.vert j)) ⊆ O.boundary := by
  rcases h with h|h
  · subst j
    intro p hp
    exact Set.mem_iUnion.mpr ⟨i,hp⟩
  · subst i
    rw [segment_symm]
    intro p hp
    exact Set.mem_iUnion.mpr ⟨j,hp⟩

lemma diagonal_step_bounds {u v : Pick.Pt} (h : DiagonalAdjacent u v) :
    (v.2=u.2+1 ∨ u.2=v.2+1) ∧ (-1≤v.1-u.1 ∧ v.1-u.1≤1) := by
  rw [diagonalAdjacent_iff_coords] at h
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> omega

/-- Construct the returning arc from the actual outer polygon and its
nonzero winding, not from an assumed family of ordered contacts.
Coordinates here are (transverse, progress). The parity condition is
exactly the common even sublattice of the two signed paths. -/
theorem exists_returnArc_of_winding
    (O : Pick.LatticePolygon) (l y : ℤ)
    (hdiag : ∀ i, DiagonalAdjacent (O.vert i) (O.vert (i+1)))
    (heven : ∀ i, EvenFace (O.vert i)) (hy : EvenFace (y,l))
    (hnot : ∀ i, O.vert i≠(y,l))
    (hw : O.winding (Pick.toReal (y,l))≠0) :
    Nonempty (ReturnArc O l y) := by
  classical
  obtain ⟨i,j,γ,hi,hj,hhead,hlast,hchain,hall⟩ :=
    exists_high_low_list_of_winding_ne_zero O (Pick.toReal (y,l)) hw
  obtain ⟨hi,u,hu,huadj,huwind⟩ := hi
  obtain ⟨hj,v,hv,hvadj,hvwind⟩ := hj
  have hule : (O.vert u).2≤l := by
    have hu' : ¬ (l : ℝ)<(O.vert u).2 := hu
    exact_mod_cast (le_of_not_gt hu')
  have hilt : l<(O.vert i).2 := by
    have hi' : (l : ℝ)<(O.vert i).2 := hi
    exact_mod_cast hi'
  have hvle : (O.vert v).2≤l := by
    have hv' : ¬ (l : ℝ)<(O.vert v).2 := hv
    exact_mod_cast (le_of_not_gt hv')
  have hjlt : l<(O.vert j).2 := by
    have hj' : (l : ℝ)<(O.vert j).2 := hj
    exact_mod_cast hj'
  obtain ⟨hul,hil⟩ := levels_of_cut_edge (O.vert u) (O.vert i) l hule hilt
    (diagonal_step_bounds (cycleAdj_diagonal hdiag huadj)).1
  obtain ⟨hvl,hjl⟩ := levels_of_cut_edge (O.vert v) (O.vert j) l hvle hjlt
    (diagonal_step_bounds (cycleAdj_diagonal hdiag hvadj)).1
  have huY : y<(O.vert u).1 := by
    rw [edgeWind_integer_cut _ _ l y hul hil] at huwind
    by_contra h
    simp [h] at huwind
  have hvY : (O.vert v).1<y := by
    rw [edgeWind_integer_cut _ _ l y hvl hjl] at hvwind
    have hle : (O.vert v).1≤y := by
      by_contra h
      have hlt : y<(O.vert v).1 := by omega
      simp [hlt] at hvwind
    have hne : (O.vert v).1≠y := by
      intro he
      exact hnot v (Prod.ext he hvl)
    omega
  have huGap : y+2≤(O.vert u).1 := gap_two_of_even_side hy (heven u) hul.symm huY
  have hvGap : (O.vert v).1+2≤y := gap_two_of_even_side (heven v) hy hvl hvY
  have hγne : γ≠[] := by intro h; simp [h] at hhead
  have hγlen : 0<γ.length := by cases γ <;> simp_all
  have hc : γ.IsChain (CycleAdj O) :=
    List.IsChain.imp_of_mem_imp (fun _ _ _ _ h => h.1) hchain
  have happ : (γ++[v]).IsChain (CycleAdj O) :=
    isChain_append_singleton_of_last hc hlast (cycleAdj_symm O hvadj)
  let indices := u::(γ++[v])
  have hindices : indices.IsChain (CycleAdj O) := by
    cases γ with
    | nil => exact (hγne rfl).elim
    | cons a as =>
        have he : a=i := by simpa using hhead
        subst a
        exact List.isChain_cons_cons.mpr ⟨huadj,happ⟩
  let L := indices.map O.vert
  have hlen : 3≤L.length := by
    simp only [L,indices,List.length_map,List.length_cons,List.length_append]
    omega
  have hL0 : L[0]'(by omega)=O.vert u := rfl
  have hLlen : L.length=γ.length+2 := by simp [L,indices]
  have hLlastOpt : L.getLast?=some (O.vert v) := by
    simp only [L,List.getLast?_map,indices,
      List.getLast?_cons_of_ne_nil (by simp : γ++[v]≠[]),
      List.getLast?_append_of_ne_nil _ (by simp : [v]≠[])]
    rfl
  have hLlast : L[L.length-1]'(by omega)=O.vert v := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hLlastOpt
    exact Option.some.inj hLlastOpt
  have hLchain : L.IsChain (fun a b =>
      DiagonalAdjacent a b ∧ segment ℝ (Pick.toReal a) (Pick.toReal b) ⊆ O.boundary) := by
    apply (List.isChain_map O.vert).mpr
    exact List.IsChain.imp_of_mem_imp
      (fun a b _ _ h => ⟨cycleAdj_diagonal hdiag h,cycleAdj_segment_subset h⟩) hindices
  refine ⟨{
    vertices := L
    len := hlen
    headLevel := ?_
    lastLevel := ?_
    headHigh := ?_
    lastLow := ?_
    interior := ?_
    unitStep := ?_
    trace := ?_
    diagonal := ?_
    onVertices := ?_ }⟩
  · simpa only [hL0] using hul
  · simpa only [hLlast] using hvl
  · convert huGap using 1
    all_goals first | exact congrArg Prod.fst hL0 | exact hL0 | norm_num
  · simpa only [hLlast] using hvGap
  · intro k hk hkp hkl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have hkγ : k<γ.length := by
      rw [hLlen] at hkl
      omega
    simp only [L,indices,List.getElem_map,List.getElem_cons_succ,
      List.getElem_append_left hkγ]
    have hh := hall (γ[k]'hkγ) (List.getElem_mem hkγ)
    change (l : ℝ)<((O.vert (γ[k]'hkγ)).2 : ℝ) at hh
    exact_mod_cast hh
  · intro k hk
    exact diagonal_step_bounds (List.isChain_iff_getElem.mp hLchain k hk).1
  · rintro p ⟨a,b,hab,hp⟩
    exact (Consecutive.rel hLchain hab).2 hp
  · exact List.IsChain.imp_of_mem_imp (fun _ _ _ _ h => h.1) hLchain
  · intro z hz
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hz
    exact ⟨i,he.symm⟩

/-- The extracted returning arc must actually reach the far side of the
disjoint inner crossing. This combines the finite winding argument and
the constructed closing polygon; the only remaining geometric input is
the actual connected inner trace after its initial point. -/
theorem exists_returnArc_reaching_farSide
    (O : Pick.LatticePolygon) (l y b : ℤ)
    (hdiag : ∀ i, DiagonalAdjacent (O.vert i) (O.vert (i+1)))
    (heven : ∀ i, EvenFace (O.vert i)) (hy : EvenFace (y,l))
    (hnot : ∀ i, O.vert i≠(y,l))
    (hw : O.winding (Pick.toReal (y,l))≠0)
    (δ : ℝ) (hδ : -(1/2 : ℝ)≤δ ∧ δ≤1/2)
    (S : Set (ℝ × ℝ)) (hS : IsPreconnected S) (hdis : S ⊆ O.boundaryᶜ)
    (hprogress : ∀ z∈S,(l : ℝ)<z.2)
    (hp : ((y : ℝ)+δ,(l : ℝ)+1/2)∈S)
    (q : ℝ × ℝ) (hq : q∈S) (hfar : (b : ℝ)=q.2) :
    ∃ A : ReturnArc O l y, ∃ k : ℕ, ∃ hk : k<A.vertices.length, b≤(A.vertices[k]'hk).2 := by
  obtain ⟨A⟩ := exists_returnArc_of_winding O l y hdiag heven hy hnot hw
  exact ⟨A,A.exists_vertex_reaches_farSide δ hδ S hS hdis hprogress hp q hq hfar⟩

/-- All vertices and all diagonal steps of the return arc are actual.
If its original polygon is signed, the complete arc is signed as well;
the artificial closing segment is not included. -/
theorem ReturnArc.signedPath {h : Pick.Pt → ℤ} {sign : ℤ} {γ : List Pick.Pt}
    (C : SignedAgreementCircuit h sign γ) {l y : ℤ}
    (A : ReturnArc (agreementCircuitPolygon C) l y) :
    SignedAgreementPath h sign A.vertices := by
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast]
    have := C.2.2.2
    omega⟩
  have hmem (z : Pick.Pt) (hz : z∈A.vertices) : z∈γ := by
    obtain ⟨i,rfl⟩ := A.onVertices z hz
    exact agreementCircuitPolygon_vert_mem' C i
  refine ⟨List.forall_iff_forall_mem.mpr (fun z hz =>
    List.forall_iff_forall_mem.mp C.path.1 z (hmem z hz)),?_⟩
  apply List.IsChain.imp_of_mem_imp _ A.diagonal
  intro u v hu hv huv
  exact ⟨huv,evenFace_mem_signedAgreementPath C.path (hmem u hu),
    (evenSpin_mem_signedAgreementPath C.path (hmem u hu)).trans
      (evenSpin_mem_signedAgreementPath C.path (hmem v hv)).symm⟩

/-- A far-side vertex forces an exact contact by unit steps.
No subsequent start-side contact is possible before this contact. -/
theorem ReturnArc.exists_cleanEnd {O : Pick.LatticePolygon} {l y b : ℤ}
    (A : ReturnArc O l y) (hb : l<b)
    {k : ℕ} (hk : k<A.vertices.length) (hfar : b≤(A.vertices[k]'hk).2) :
    ∃ j : ℕ, ∃ hj : j<A.vertices.length,
      (A.vertices[j]'hj).2=b ∧
      (∀ i (hi : i<A.vertices.length), 0 < i → i ≤ j → l<(A.vertices[i]'hi).2) := by
  let f : ℕ → ℤ := fun i => if hi : i<A.vertices.length then
    (A.vertices[i]'hi).2 else 0
  have hval (i : ℕ) (hi : i<A.vertices.length) :
      f i=(A.vertices[i]'hi).2 := by simp [f,hi]
  have hstep : ∀ i, 0 ≤ i → i < k →
      f (i+1)=f i+1 ∨ f (i+1)=f i-1 := by
    intro i _ hi
    rw [hval i (by omega),hval (i+1) (by omega)]
    rcases (A.unitStep i (by omega)).1 with h|h <;> omega
  have hstart : f 0≤b := by
    rw [hval 0 (by have := A.len; omega),A.headLevel]
    exact hb.le
  have hend : b≤f k := by rwa [hval k hk]
  obtain ⟨j,_,hjk,hj⟩ := exists_index_eq_of_unitSteps f hstep (Nat.zero_le k) hstart hend
  have hjlen : j<A.vertices.length := by omega
  rw [hval j hjlen] at hj
  have hjne : j≠A.vertices.length-1 := by
    intro h
    subst j
    have hl := A.lastLevel
    omega
  refine ⟨j,hjlen,hj,?_⟩
  intro i hi hip hij
  exact A.interior i hi hip (by omega)

end
end SquareIce.O1CrossingWinding
