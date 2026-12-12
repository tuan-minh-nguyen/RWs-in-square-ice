import SquareIce.TorusLimit.PlanarBoundary.OrderedCircuit

/-!
# Local regularity of the exact planar external boundary

This module proves the filled/exterior compatibility of adjacent odd side
cells.  The remaining noncrossing input for two-regularity is kept separate
from this local topological argument.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Filter Topology
namespace SquareIce.TorusLimit
open InfiniteVolume

namespace PlanarExternalLocal

/-- The Euclidean midpoint of two odd-face centres. -/
noncomputable def oddInterfaceMidpoint (v w : Lattice) : ℝ × ℝ :=
  (((v.1 : ℝ) + (w.1 : ℝ)) / 2, ((v.2 : ℝ) + (w.2 : ℝ)) / 2)

lemma oddInterfaceMidpoint_eq_northeast (v : Lattice) :
    oddInterfaceMidpoint v (v + (1, 1)) = interfaceMidpoint v := by
  apply Prod.ext <;> simp only [oddInterfaceMidpoint, interfaceMidpoint,
    Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one] <;> ring

lemma oddInterfaceMidpoint_mem_left {v w : Lattice} (hvw : DiagonalAdjacent v w) :
    oddInterfaceMidpoint v w ∈ closedOddDiamond v := by
  rw [DiagonalAdjacent] at hvw
  rcases hvw with rfl | rfl | rfl | rfl <;>
    change |(_ : ℝ)| + |(_ : ℝ)| ≤ 1 <;>
    simp [oddInterfaceMidpoint]
  all_goals
    conv_lhs => lhs; arg 1; ring_nf
    conv_lhs => rhs; arg 1; ring_nf
    norm_num

lemma oddInterfaceMidpoint_mem_right {v w : Lattice} (hvw : DiagonalAdjacent v w) :
    oddInterfaceMidpoint v w ∈ closedOddDiamond w := by
  have hm := oddInterfaceMidpoint_mem_left (diagonalAdjacent_symm hvw)
  simpa only [oddInterfaceMidpoint, add_comm] using hm

/-- Only the two side diamonds of a diagonal interface contain its midpoint. -/
lemma odd_eq_or_eq_of_mem_sideMidpointDiamond {v w a : Lattice}
    (hvw : DiagonalAdjacent v w) (hv : OddFace v) (ha : OddFace a)
    (hp : oddInterfaceMidpoint v w ∈ closedOddDiamond a) : a = v ∨ a = w := by
  have hvp : l1Dist (Pick.toReal v) (oddInterfaceMidpoint v w) ≤ 1 := by
    rw [l1Dist_comm]
    exact oddInterfaceMidpoint_mem_left hvw
  have hpa : l1Dist (oddInterfaceMidpoint v w) (Pick.toReal a) ≤ 1 := hp
  have ht := l1Dist_triangle (Pick.toReal v) (oddInterfaceMidpoint v w)
    (Pick.toReal a)
  have hcenter : l1Dist (Pick.toReal v) (Pick.toReal a) ≤ 2 := by linarith
  rw [l1Dist_toReal_eq_abs_add_abs] at hcenter
  have hcenter' : |v.1 - a.1| + |v.2 - a.2| ≤ 2 := by exact_mod_cast hcenter
  rw [abs_sub_comm v.1 a.1, abs_sub_comm v.2 a.2] at hcenter'
  obtain ⟨k, hk⟩ := hv
  obtain ⟨j, hj⟩ := ha
  have hshape :
      (a.1 = v.1 ∧ a.2 = v.2) ∨
      (a.1 = v.1 + 1 ∧ a.2 = v.2 + 1) ∨
      (a.1 = v.1 - 1 ∧ a.2 = v.2 - 1) ∨
      (a.1 = v.1 + 1 ∧ a.2 = v.2 - 1) ∨
      (a.1 = v.1 - 1 ∧ a.2 = v.2 + 1) ∨
      (a.1 = v.1 + 2 ∧ a.2 = v.2) ∨
      (a.1 = v.1 - 2 ∧ a.2 = v.2) ∨
      (a.1 = v.1 ∧ a.2 = v.2 + 2) ∨
      (a.1 = v.1 ∧ a.2 = v.2 - 2) := by
    have hpar : Even (v.1 + v.2 - (a.1 + a.2)) := ⟨k - j, by omega⟩
    obtain ⟨c, hc⟩ := hpar
    rcases abs_cases (a.1 - v.1) with hx | hx <;>
      rcases abs_cases (a.2 - v.2) with hy | hy <;>
      simp only [hx, hy] at hcenter' <;> omega
  rw [DiagonalAdjacent] at hvw
  rcases hvw with rfl | rfl | rfl | rfl <;>
    rcases hshape with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact Or.inl (Prod.ext h.1 h.2)
    | exact Or.inr (Prod.ext h.1 h.2)
    | exfalso
  all_goals
    change |(_ : ℝ)| + |(_ : ℝ)| ≤ 1 at hp
    simp [oddInterfaceMidpoint] at hp
    rw [h.1, h.2] at hp
  all_goals
    conv at hp => lhs; lhs; arg 1; ring_nf
    conv at hp => lhs; rhs; arg 1; ring_nf
    norm_num at hp

/-- The midpoint between two noncomponent side cells is outside the closure of
an actual finite component. -/
lemma sideMidpoint_notMem_closure_of_notMem_component {h : Lattice → ℤ}
    {r v w : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) (hvw : DiagonalAdjacent v w)
    (hv : OddFace v) (hvC : v ∉ complementComponent h r)
    (hwC : w ∉ complementComponent h r) :
    oddInterfaceMidpoint v w ∉ closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
  intro hp
  have hsub : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r) ⊆
      oddComponentDiamondCover h r :=
    (oddComponent_subset_carrier h hr).trans (oddComponentCarrier_subset_diamondCover h r)
  have hpK := closure_minimal hsub (isClosed_oddComponentDiamondCover hF) hp
  obtain ⟨a, haC, hpa⟩ := mem_oddComponentDiamondCover_iff.mp hpK
  have ha : OddFace a := oddFace_of_mem_complementComponent hr haC
  rcases odd_eq_or_eq_of_mem_sideMidpointDiamond hvw hv ha hpa with rfl | rfl
  · exact hvC haC
  · exact hwC haC

/-- Two noncomponent side cells sharing a diagonal interface lie in the same
connected component of the complement of the actual component closure. -/
lemma connectedComponentIn_closure_compl_eq_of_sideMidpoint {h : Lattice → ℤ}
    {r v w : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) (hvw : DiagonalAdjacent v w)
    (hv : OddFace v) (hw : OddFace w)
    (hvC : v ∉ complementComponent h r) (hwC : w ∉ complementComponent h r) :
    connectedComponentIn (closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))ᶜ
        (Pick.toReal v) =
      connectedComponentIn (closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))ᶜ
        (Pick.toReal w) := by
  let C := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)
  let Pv := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal v)
  let Pw := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w)
  let p := oddInterfaceMidpoint v w
  have hv0 : Pick.toReal v ∈ Pv :=
    toReal_mem_planarComponent_of_mem_complementComponent hv
      (seed_mem_complementComponent h v)
  have hw0 : Pick.toReal w ∈ Pw :=
    toReal_mem_planarComponent_of_mem_complementComponent hw
      (seed_mem_complementComponent h w)
  have hvsub : Pv ⊆ (closure C)ᶜ := by
    intro q hq hqc
    exact Set.disjoint_left.mp (other_planarComponent_disjoint_closure
      hr hv hF hvC) hq hqc
  have hwsub : Pw ⊆ (closure C)ᶜ := by
    intro q hq hqc
    exact Set.disjoint_left.mp (other_planarComponent_disjoint_closure
      hr hw hF hwC) hq hqc
  have hpout : p ∈ (closure C)ᶜ :=
    sideMidpoint_notMem_closure_of_notMem_component hr hF hvw hv hvC hwC
  have hpv : p ∈ closure Pv := by
    have hd : closedOddDiamond v ⊆ closure Pv :=
      closedOddDiamond_subset_closure hv fun q hqD hqXi =>
        planarComponent_of_mem_closedOddDiamond hv hv
          (seed_mem_complementComponent h v) hqXi hqD
    exact hd (oddInterfaceMidpoint_mem_left hvw)
  have hpw : p ∈ closure Pw := by
    have hd : closedOddDiamond w ⊆ closure Pw :=
      closedOddDiamond_subset_closure hw fun q hqD hqXi =>
        planarComponent_of_mem_closedOddDiamond hw hw
          (seed_mem_complementComponent h w) hqXi hqD
    exact hd (oddInterfaceMidpoint_mem_right hvw)
  have hPv : IsPreconnected (Pv ∪ {p}) := by
    apply isPreconnected_connectedComponentIn.subset_closure Set.subset_union_left
    intro q hq
    rcases hq with hq | hq
    · exact subset_closure hq
    · simp only [mem_singleton_iff] at hq
      subst q
      exact hpv
  have hPw : IsPreconnected (Pw ∪ {p}) := by
    apply isPreconnected_connectedComponentIn.subset_closure Set.subset_union_left
    intro q hq
    rcases hq with hq | hq
    · exact subset_closure hq
    · simp only [mem_singleton_iff] at hq
      subst q
      exact hpw
  have hjoin : IsPreconnected ((Pv ∪ {p}) ∪ (Pw ∪ {p})) :=
    IsPreconnected.union p (Or.inr rfl) (Or.inr rfl) hPv hPw
  have hsub : (Pv ∪ {p}) ∪ (Pw ∪ {p}) ⊆ (closure C)ᶜ := by
    rintro q ((hq | hq) | (hq | hq))
    · exact hvsub hq
    · simp only [mem_singleton_iff] at hq
      subst q
      exact hpout
    · exact hwsub hq
    · simp only [mem_singleton_iff] at hq
      subst q
      exact hpout
  have hwin := hjoin.subset_connectedComponentIn
    (x := Pick.toReal v) (Or.inl (Or.inl hv0)) hsub
  have hww : Pick.toReal w ∈ (Pv ∪ {p}) ∪ (Pw ∪ {p}) := Or.inr (Or.inl hw0)
  exact connectedComponentIn_eq (hwin hww)

/-- Filled-hole versus unbounded-exterior status is constant across every
shared diagonal interface between two noncomponent cells. -/
lemma mem_filledPlanarRegion_iff_of_sideMidpoint {h : Lattice → ℤ}
    {r v w : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) (hvw : DiagonalAdjacent v w)
    (hv : OddFace v) (hw : OddFace w)
    (hvC : v ∉ complementComponent h r) (hwC : w ∉ complementComponent h r) :
    Pick.toReal v ∈ filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
    Pick.toReal w ∈ filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
  unfold filledPlanarRegion
  change Bornology.IsBounded (connectedComponentIn (closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))ᶜ
        (Pick.toReal v)) ↔
    Bornology.IsBounded (connectedComponentIn (closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))ᶜ
        (Pick.toReal w))
  rw [connectedComponentIn_closure_compl_eq_of_sideMidpoint
    hr hF hvw hv hw hvC hwC]

/-- The northeast ray of the actual external graph is the northwest normal
form for its two odd side cells. -/
lemma adj_northeast_iff {h : Lattice → ℤ} (C : BoundedOddComponent h)
    {u : Lattice} (hu : EvenFace u) :
    (planarExternalBoundaryGraph C).Adj u (u + (1, 1)) ↔
      planarExteriorSideCut h C.representative (u + (1, 0)) (u + (0, 1)) := by
  have hn := mem_planarExternalBoundary_northwest_iff_planarExteriorSideCut
    (r := C.representative) C.2.2.choose_spec.1 C.finite_complementComponent_representative
    (oddFace_east hu)
  have h1 : u + (1, 0) + (-1, 0) = u := by abel
  have h2 : u + (1, 0) + (0, 1) = u + (1, 1) := by abel
  have h3 : u + (1, 0) + (-1, 1) = u + (0, 1) := by abel
  change (u, u + (1, 1)) ∈ planarExternalBoundaryEdges h
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative)) ↔ _
  simpa only [h1, h2, h3] using hn

/-- The northwest ray, with east/west side cells exchanged in the native
northeast normal form. -/
lemma adj_northwest_iff {h : Lattice → ℤ} (C : BoundedOddComponent h)
    {u : Lattice} (hu : EvenFace u) :
    (planarExternalBoundaryGraph C).Adj u (u + (-1, 1)) ↔
      planarExteriorSideCut h C.representative (u + (-1, 0)) (u + (0, 1)) := by
  have hn := mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut
    (r := C.representative) C.2.2.choose_spec.1 C.finite_complementComponent_representative
    (oddFace_west hu)
  have h1 : u + (-1, 0) + (1, 0) = u := by abel
  have h2 : u + (-1, 0) + (0, 1) = u + (-1, 1) := by abel
  have h3 : u + (-1, 0) + (1, 1) = u + (0, 1) := by abel
  change (u, u + (-1, 1)) ∈ planarExternalBoundaryEdges h
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative)) ↔ _
  simpa only [h1, h2, h3] using hn

/-- The southwest ray, obtained from the same northwest normal form in the
opposite ordered-edge orientation. -/
lemma adj_southwest_iff {h : Lattice → ℤ} (C : BoundedOddComponent h)
    {u : Lattice} (hu : EvenFace u) :
    (planarExternalBoundaryGraph C).Adj u (u + (-1, -1)) ↔
      planarExteriorSideCut h C.representative (u + (0, -1)) (u + (-1, 0)) := by
  have hn := mem_planarExternalBoundary_northwest_iff_planarExteriorSideCut
    (r := C.representative) C.2.2.choose_spec.1 C.finite_complementComponent_representative
    (oddFace_south hu)
  have h1 : u + (0, -1) + (-1, 0) = u + (-1, -1) := by abel
  have h2 : u + (0, -1) + (0, 1) = u := by abel
  have h3 : u + (0, -1) + (-1, 1) = u + (-1, 0) := by abel
  have heNorm_iff : (u + (0, -1) + (-1, 0), u + (0, -1) + (0, 1)) ∈
      planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)) ↔
      planarExteriorSideCut h C.representative (u + (0, -1))
        (u + (0, -1) + (-1, 1)) := hn
  constructor
  · intro he
    have he' := planarExternalBoundaryEdges_swap he
    change (u + (-1, -1), u) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)) at he'
    have heNorm : (u + (0, -1) + (-1, 0), u + (0, -1) + (0, 1)) ∈
        planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) := by
      simpa only [h1, h2] using he'
    have hs := heNorm_iff.mp heNorm
    simpa only [h3] using hs
  · intro he
    have hs : planarExteriorSideCut h C.representative (u + (0, -1))
        (u + (0, -1) + (-1, 1)) := by simpa only [h3] using he
    have heNorm := heNorm_iff.mpr hs
    have he' : (u + (-1, -1), u) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) := by
      simpa only [h1, h2] using heNorm
    exact planarExternalBoundaryEdges_swap he'


/-- The southeast ray in the native southwest normal form. -/
lemma adj_southeast_iff {h : Lattice → ℤ} (C : BoundedOddComponent h)
    {u : Lattice} (hu : EvenFace u) :
    (planarExternalBoundaryGraph C).Adj u (u + (1, -1)) ↔
      planarExteriorSideCut h C.representative (u + (1, 0)) (u + (0, -1)) := by
  have hn := mem_planarExternalBoundary_southwest_iff_planarExteriorSideCut
    (r := C.representative) C.2.2.choose_spec.1 C.finite_complementComponent_representative
    (oddFace_east hu)
  have h1 : u + (1, 0) + (-1, 0) = u := by abel
  have h2 : u + (1, 0) + (0, -1) = u + (1, -1) := by abel
  have h3 : u + (1, 0) + (-1, -1) = u + (0, -1) := by abel
  change (u, u + (1, -1)) ∈ planarExternalBoundaryEdges h
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative)) ↔ _
  simpa only [h1, h2, h3] using hn

/-- A finite candidate set for the actual external neighbours of an even
vertex.  Its four members are exactly the four diagonal directions. -/
noncomputable def planarExternalNeighborFinset {h : Lattice → ℤ}
    (C : BoundedOddComponent h) (u : Lattice) : Finset Lattice := by
  classical
  exact ({u + (1, 1), u + (-1, 1), u + (-1, -1), u + (1, -1)} :
    Finset Lattice).filter ((planarExternalBoundaryGraph C).Adj u)

@[simp] lemma mem_planarExternalNeighborFinset {h : Lattice → ℤ}
    {C : BoundedOddComponent h} {u z : Lattice} :
    z ∈ planarExternalNeighborFinset C u ↔ (planarExternalBoundaryGraph C).Adj u z := by
  classical
  simp only [planarExternalNeighborFinset, Finset.mem_filter]
  constructor
  · exact And.right
  · intro hz
    exact ⟨dualBoundaryGraph_adj_mem_candidates
      (planarExternalBoundaryGraph_adj_dual C hz), hz⟩

lemma neighborSet_eq_coe_planarExternalNeighborFinset {h : Lattice → ℤ}
    (C : BoundedOddComponent h) (u : Lattice) :
    (planarExternalBoundaryGraph C).neighborSet u =
      (planarExternalNeighborFinset C u : Set Lattice) := by
  ext z
  exact mem_planarExternalNeighborFinset.symm

/-- At an even vertex, the literal external neighbour count is zero, two or
four.  Odd counts and counts above four are excluded by the exact side data
and filled-neighbourhood compatibility. -/
lemma external_neighbor_ncard_eq_zero_or_two_or_four {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {u : Lattice} (hu : EvenFace u) :
    Set.ncard ((planarExternalBoundaryGraph C).neighborSet u) = 0 ∨
      Set.ncard ((planarExternalBoundaryGraph C).neighborSet u) = 2 ∨
      Set.ncard ((planarExternalBoundaryGraph C).neighborSet u) = 4 := by
  classical
  let E := u + (1, 0)
  let N := u + (0, 1)
  let W := u + (-1, 0)
  let S := u + (0, -1)
  let F := complementComponent h C.representative
  let U := filledPlanarRegion
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative))
  have hE : OddFace E := oddFace_east hu
  have hN : OddFace N := oddFace_north hu
  have hW : OddFace W := oddFace_west hu
  have hS : OddFace S := oddFace_south hu
  have hdEN : DiagonalAdjacent E N := by
    rw [diagonalAdjacent_iff_coords]
    simp [E, N]
  have hdWN : DiagonalAdjacent W N := by
    rw [diagonalAdjacent_iff_coords]
    simp [W, N]
  have hdSW : DiagonalAdjacent S W := by
    rw [diagonalAdjacent_iff_coords]
    simp [S, W]
    omega
  have hdES : DiagonalAdjacent E S := by
    rw [diagonalAdjacent_iff_coords]
    simp [E, S]
    omega
  have hfill (a : Lattice) (ha : a ∈ F) : Pick.toReal a ∈ U := by
    apply subset_filledPlanarRegion
    exact toReal_mem_planarComponent_of_mem_complementComponent
      C.2.2.choose_spec.1 ha
  have hcompat (a b : Lattice) (hab : DiagonalAdjacent a b)
      (ha : OddFace a) (hb : OddFace b) :
      a ∉ F → b ∉ F → (Pick.toReal a ∈ Uᶜ ↔ Pick.toReal b ∈ Uᶜ) := by
    intro haC hbC
    have hc := mem_filledPlanarRegion_iff_of_sideMidpoint
      (r := C.representative) C.2.2.choose_spec.1 C.finite_complementComponent_representative
      hab ha hb haC hbC
    simpa only [mem_compl_iff] using not_congr hc
  have hEN := hcompat E N hdEN hE hN
  have hWN := hcompat W N hdWN hW hN
  have hSW := hcompat S W hdSW hS hW
  have hES := hcompat E S hdES hE hS
  rw [neighborSet_eq_coe_planarExternalNeighborFinset, Set.ncard_coe_finset]
  unfold planarExternalNeighborFinset
  simp only [Finset.filter_insert, Finset.filter_singleton]
  rw [adj_northeast_iff C hu, adj_northwest_iff C hu,
    adj_southwest_iff C hu, adj_southeast_iff C hu]
  have eE : u + (1, 0) = E := rfl
  have eN : u + (0, 1) = N := rfl
  have eW : u + (-1, 0) = W := rfl
  have eS : u + (0, -1) = S := rfl
  have eF : complementComponent h C.representative = F := rfl
  have eU : filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)) = U := rfl
  simp only [eE, eN, eW, eS, eF, eU, planarExteriorSideCut] at *
  by_cases hcE : E ∈ F <;> by_cases hcN : N ∈ F <;>
    by_cases hcW : W ∈ F <;> by_cases hcS : S ∈ F <;>
    by_cases hoE : Pick.toReal E ∈ Uᶜ <;> by_cases hoN : Pick.toReal N ∈ Uᶜ <;>
    by_cases hoW : Pick.toReal W ∈ Uᶜ <;> by_cases hoS : Pick.toReal S ∈ Uᶜ
  all_goals simp_all [Prod.ext_iff]

lemma evenFace_of_external_adj_left {h : Lattice → ℤ}
    {C : BoundedOddComponent h} {u z : Lattice}
    (hz : (planarExternalBoundaryGraph C).Adj u z) : EvenFace u :=
  (planarExternalBoundaryGraph_adj_dual C hz).2.1

/-- Every nonempty external neighbour set has exactly two or exactly four
members. -/
lemma external_neighbor_ncard_eq_two_or_four_of_nonempty {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {u : Lattice}
    (hn : ((planarExternalBoundaryGraph C).neighborSet u).Nonempty) :
    Set.ncard ((planarExternalBoundaryGraph C).neighborSet u) = 2 ∨
      Set.ncard ((planarExternalBoundaryGraph C).neighborSet u) = 4 := by
  obtain ⟨z, hz⟩ := hn
  have hfin : ((planarExternalBoundaryGraph C).neighborSet u).Finite := by
    rw [neighborSet_eq_coe_planarExternalNeighborFinset]
    exact Finset.finite_toSet _
  have hpos : 0 < Set.ncard ((planarExternalBoundaryGraph C).neighborSet u) :=
    (Set.ncard_pos hfin).mpr ⟨z, hz⟩
  rcases external_neighbor_ncard_eq_zero_or_two_or_four C
    (evenFace_of_external_adj_left hz) with h0 | h2 | h4
  · omega
  · exact Or.inl h2
  · exact Or.inr h4

/-- Cardinality four is exactly the explicit four-ray exterior cross. -/
lemma external_neighbor_ncard_eq_four_iff {h : Lattice → ℤ}
    (C : BoundedOddComponent h) (u : Lattice) :
    Set.ncard ((planarExternalBoundaryGraph C).neighborSet u) = 4 ↔
      (planarExternalBoundaryGraph C).Adj u (u + (1, 1)) ∧
      (planarExternalBoundaryGraph C).Adj u (u + (-1, 1)) ∧
      (planarExternalBoundaryGraph C).Adj u (u + (-1, -1)) ∧
      (planarExternalBoundaryGraph C).Adj u (u + (1, -1)) := by
  classical
  have hneNW : u + (1, 1) ≠ u + (-1, 1) := by
    intro he
    have he' := add_left_cancel he
    norm_num [Prod.ext_iff] at he'
  have hneSW : u + (1, 1) ≠ u + (-1, -1) := by
    intro he
    have he' := add_left_cancel he
    norm_num [Prod.ext_iff] at he'
  have hneSE : u + (1, 1) ≠ u + (1, -1) := by
    intro he
    have he' := add_left_cancel he
    norm_num [Prod.ext_iff] at he'
  have hnwSW : u + (-1, 1) ≠ u + (-1, -1) := by
    intro he
    have he' := add_left_cancel he
    norm_num [Prod.ext_iff] at he'
  have hnwSE : u + (-1, 1) ≠ u + (1, -1) := by
    intro he
    have he' := add_left_cancel he
    norm_num [Prod.ext_iff] at he'
  have hswSE : u + (-1, -1) ≠ u + (1, -1) := by
    intro he
    have he' := add_left_cancel he
    norm_num [Prod.ext_iff] at he'
  rw [neighborSet_eq_coe_planarExternalNeighborFinset, Set.ncard_coe_finset]
  unfold planarExternalNeighborFinset
  simp only [Finset.filter_insert, Finset.filter_singleton]
  by_cases hne : (planarExternalBoundaryGraph C).Adj u (u + (1, 1)) <;>
    by_cases hnw : (planarExternalBoundaryGraph C).Adj u (u + (-1, 1)) <;>
    by_cases hsw : (planarExternalBoundaryGraph C).Adj u (u + (-1, -1)) <;>
    by_cases hse : (planarExternalBoundaryGraph C).Adj u (u + (1, -1))
  all_goals simp_all [Prod.ext_iff]

/-- The ordered-circuit `IsCycles` input is equivalent to excluding the
explicit four-ray exterior cross.  No replacement cycle or extra global
reachability assumption is introduced here. -/
lemma planarExternalBoundaryGraph_isCycles_iff_no_four_ray_cross
    {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    (planarExternalBoundaryGraph C).IsCycles ↔ ∀ u : Lattice, ¬
      ((planarExternalBoundaryGraph C).Adj u (u + (1, 1)) ∧
       (planarExternalBoundaryGraph C).Adj u (u + (-1, 1)) ∧
       (planarExternalBoundaryGraph C).Adj u (u + (-1, -1)) ∧
       (planarExternalBoundaryGraph C).Adj u (u + (1, -1))) := by
  constructor
  · intro hcyc u hcross
    have hn : ((planarExternalBoundaryGraph C).neighborSet u).Nonempty :=
      ⟨u + (1, 1), hcross.1⟩
    have h2 := hcyc hn
    have h4 := (external_neighbor_ncard_eq_four_iff C u).mpr hcross
    omega
  · intro hno u hn
    rcases external_neighbor_ncard_eq_two_or_four_of_nonempty C hn with h2 | h4
    · exact h2
    · exact (hno u ((external_neighbor_ncard_eq_four_iff C u).mp h4)).elim

end PlanarExternalLocal
end SquareIce.TorusLimit
