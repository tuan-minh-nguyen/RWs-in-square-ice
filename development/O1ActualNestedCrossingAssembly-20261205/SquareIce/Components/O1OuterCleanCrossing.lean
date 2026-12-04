import SquareIce.Components.O1CrossingRectification
import SquareIce.Components.O1CommonRectangle

set_option warningAsError true

/-! Development candidate. Extend a clean crossing to an enclosing actual
signed circuit, preserving strict start order in the published direction.
The previously constructed return arc is pulled back to the original
lattice before the actual signed path is cut. -/

open Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.RaySpinka.PlanarDuality SquareIce.PartialCircuitBlocking
open SquareIce.OrderedRectangleCrossings
open SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.O1CrossingWinding

noncomputable section

theorem exists_outer_cleanCrossing
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {si so : ℤ} {γi γo : List Lattice}
    (C : SignedAgreementCircuit h so γo)
    (A : CleanCrossing h x n d si γi)
    (hn : 0<n) (hneq : so≠si)
    (hinside : Pick.toReal A.first∈boundedComplementInterior (agreementCircuitPolygon C))
    (horder : ∀ v∈γo,
      -(24*(n : ℤ))≤crossingOrder d (v-x) ∧ crossingOrder d (v-x)≤24*(n : ℤ)) :
    ∃ B : CleanCrossing h x n d so γo,
      crossingOrder d (B.first-x)<crossingOrder d (A.first-x) := by
  classical
  letI : NeZero γo.dropLast.length := ⟨by
    simp only [List.length_dropLast]
    have := C.2.2.2
    omega⟩
  let P := agreementCircuitPolygon C
  let O := orientedPolygon P d
  let y := (orient d A.first).1
  let l := (orient d A.first).2
  let b := l+(n : ℤ)
  have hfirstMem := List.mem_of_head? A.head_eq
  have hfirstSpin := evenSpin_mem_signedAgreementPath A.signed hfirstMem
  have hstart : l-(orient d x).2=crossingStart n d :=
    (orient_progress d A.first x).trans A.start_eq
  have hlastProgress : (orient d A.last).2=b := by
    have he := (orient_progress d A.last x).trans A.end_eq
    dsimp [b]
    omega
  have hpar : EvenFace (y,l) := by
    change EvenFace (orient d A.first)
    exact orient_even d (evenFace_mem_signedAgreementPath A.signed hfirstMem)
  have hdiag : ∀ i : ZMod O.n,DiagonalAdjacent (O.vert i) (O.vert (i+1)) :=
    fun i => orient_diagonal d (agreementCircuitPolygon_cyclic_agreement C i).1
  have heven : ∀ i : ZMod O.n,EvenFace (O.vert i) := fun i =>
    orient_even d (evenFace_mem_signedAgreementPath C.path (agreementCircuitPolygon_vert_mem' C i))
  have hnot : ∀ i : ZMod O.n,O.vert i≠(y,l) := by
    intro i hi
    have he : P.vert i=A.first := orient_injective d hi
    have hm := agreementCircuitPolygon_vert_mem' C i
    change P.vert i∈γo at hm
    rw [he] at hm
    exact hneq ((evenSpin_mem_signedAgreementPath C.path hm).symm.trans hfirstSpin)
  have hz : Pick.toReal (y,l)∈boundedComplementInterior O := by
    change Pick.toReal (orient d A.first)∈_
    rw [orient_toReal]
    exact orientedPolygon_inside P d hinside
  have hw : O.winding (Pick.toReal (y,l))≠0 :=
    ((mem_boundedComplementInterior_iff_winding O
      (orientedPolygon_simple P d (agreementCircuitPolygon_isSimple C)) _).mp hz).2
  let L := A.vertices.map (orient d)
  have hlen : 2≤L.length := by simpa only [L,List.length_map] using A.length_ge
  have hhead : L.head?=some (orient d A.first) := by
    simp only [L,List.head?_map,A.head_eq,Option.map_some]
  have hlast : L.getLast?=some (orient d A.last) := by
    simp only [L,List.getLast?_map,A.last_eq,Option.map_some]
  have hchain : L.IsChain DiagonalAdjacent := by
    apply (List.isChain_map (orient d)).mpr
    exact List.IsChain.imp_of_mem_imp
      (fun _ _ _ _ hR => orient_diagonal d hR.1) A.signed.2
  have hstrict : ∀ k (hk : k<L.length),0<k → l<(L[k]'hk).2 := by
    intro k hk hk0
    have hkA : k<A.vertices.length := by simpa only [L,List.length_map] using hk
    by_cases hkint : k+1<A.vertices.length
    · have hh := (A.interior k hkA hk0 hkint).1
      have he := orient_progress d (A.vertices[k]'hkA) x
      simp only [L,List.getElem_map]
      omega
    · have hkLast : k=L.length-1 := by
        simp only [L,List.length_map] at hk ⊢
        omega
      have he : L[k]'hk=orient d A.last := by
        rw [List.getLast?_eq_getElem?,← hkLast,List.getElem?_eq_getElem hk] at hlast
        exact Option.some.inj hlast
      rw [he,hlastProgress]
      dsimp [b]
      omega
  obtain ⟨δ,S,hδl,hδu,hS,hSsub,hSprogress,hp,hq⟩ :=
    exists_innerTrace L (orient d A.first) (orient d A.last) l hlen hhead hlast
      rfl hchain hstrict
  have hdis : S⊆O.boundaryᶜ := by
    intro q hqS hqO
    have hqL := hSsub hqS
    change q∈PathTrace (A.vertices.map (orient d)) at hqL
    rw [orient_pathTrace] at hqL
    change q∈(orientedPolygon P d).boundary at hqO
    rw [orientedPolygon_boundary] at hqO
    obtain ⟨u,hu,huq⟩ := hqL
    obtain ⟨v,hv,hvq⟩ := hqO
    have huv := orientReal_injective d (huq.trans hvq.symm)
    rw [← huv] at hv
    obtain ⟨z,hzo,hzi⟩ :=
      exists_common_vertex_of_signedAgreementPath_trace_intersection C.path A.signed
        ⟨agreementCircuitPolygon_boundary_subset_pathTrace C hv,hu⟩
    exact hneq ((evenSpin_mem_signedAgreementPath C.path hzo).symm.trans
      (evenSpin_mem_signedAgreementPath A.signed hzi))
  have hfar : (b : ℝ)=(Pick.toReal (orient d A.last)).2 := by
    exact_mod_cast hlastProgress.symm
  obtain ⟨R,k,hk,hkfar⟩ :=
    exists_returnArc_reaching_farSide O l y b hdiag heven hpar hnot hw δ
      ⟨hδl,hδu⟩ S hS hdis hSprogress hp (Pick.toReal (orient d A.last)) hq hfar
  have hlb : l<b := by dsimp [b]; omega
  obtain ⟨j,hj,hend,hclean⟩ := R.exists_cleanEnd hlb hk hkfar
  let W := R.vertices.map (orient d)
  have hWlen : W.length=R.vertices.length := List.length_map _
  have hW0 : 0<W.length := by rw [hWlen]; have := R.len; omega
  have hWj : j<W.length := by rwa [hWlen]
  have hflip (i : ℕ) (hi : i<W.length) :
      orient d (W[i]'hi)=R.vertices[i]'(by rwa [← hWlen]) := by
    simp [W,orient_involutive]
  have hWsub : ∀ v∈W,v∈γo := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi⟩ := R.onVertices u hu
    rw [hi]
    change orient d (orient d (P.vert i))∈γo
    rw [orient_involutive]
    exact agreementCircuitPolygon_vert_mem' C i
  have hWchain : W.IsChain DiagonalAdjacent := by
    apply (List.isChain_map (orient d)).mpr
    exact List.IsChain.imp_of_mem_imp
      (fun _ _ _ _ hR => orient_diagonal d hR) R.diagonal
  have hWsigned : SignedAgreementPath h so W := by
    refine ⟨List.forall_iff_forall_mem.mpr (fun v hv =>
      List.forall_iff_forall_mem.mp C.path.1 v (hWsub v hv)),?_⟩
    apply List.IsChain.imp_of_mem_imp _ hWchain
    intro u v hu hv huv
    exact ⟨huv,evenFace_mem_signedAgreementPath C.path (hWsub u hu),
      (evenSpin_mem_signedAgreementPath C.path (hWsub u hu)).trans
        (evenSpin_mem_signedAgreementPath C.path (hWsub v hv)).symm⟩
  have hstartW : crossingProgress d (W[0]'hW0-x)=crossingStart n d := by
    rw [← orient_progress,hflip,R.headLevel]
    exact hstart
  have hendW : crossingProgress d (W[j]'hWj-x)=crossingStart n d+(n : ℤ) := by
    rw [← orient_progress,hflip,hend]
    dsimp [b]
    omega
  have hcleanW : ∀ i (hi : i<W.length),0<i → i≤j →
      crossingProgress d (W[i]'hi-x)≠crossingStart n d := by
    intro i hi hi0 hij
    rw [← orient_progress,hflip]
    have hh := hclean i (by rwa [← hWlen]) hi0 hij
    omega
  obtain ⟨B,hB⟩ := exists_cleanCrossing_at_start hWsigned hn hW0 hWj (Nat.zero_le j)
    hstartW hendW hcleanW (fun v hv => horder v (hWsub v hv))
  have hhigh : y+2≤(orient d B.first).1 := by
    rw [hB,hflip]
    exact R.headHigh
  refine ⟨B.changeSource hWsub,?_⟩
  change crossingOrder d (B.first-x)<crossingOrder d (A.first-x)
  rw [← orient_order,← orient_order]
  dsimp [y] at hhigh
  omega

/-- Choose the earliest admissible clean crossing on a fixed actual
circuit. The finite set consists of its literal vertices. -/
theorem exists_minimal_cleanCrossing
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {γ : List Lattice}
    (hA : Nonempty (CleanCrossing h x n d sign γ)) :
    ∃ A : CleanCrossing h x n d sign γ,
      ∀ B : CleanCrossing h x n d sign γ,
        crossingOrder d (A.first-x)≤crossingOrder d (B.first-x) := by
  classical
  let s := γ.toFinset.filter fun v =>
    ∃ A : CleanCrossing h x n d sign γ,A.first=v
  have hmem (B : CleanCrossing h x n d sign γ) : B.first∈s := by
    apply Finset.mem_filter.mpr
    exact ⟨List.mem_toFinset.mpr (B.onVertices _ (List.mem_of_head? B.head_eq)),B,rfl⟩
  let A0 := Classical.choice hA
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image s
    (fun v => crossingOrder d (v-x)) ⟨A0.first,hmem A0⟩
  obtain ⟨A,hAv⟩ := (Finset.mem_filter.mp hv).2
  exact ⟨A,fun B => by rw [hAv]; exact hmin B.first (hmem B)⟩

end
end SquareIce.O1CrossingWinding
