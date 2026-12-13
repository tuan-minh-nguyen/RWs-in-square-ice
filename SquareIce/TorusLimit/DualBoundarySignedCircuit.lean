import SquareIce.TorusLimit.DualBoundaryCycle
import SquareIce.Components.Geometry.BoundedOddComponent
import SquareIce.TorusLimit.SourceJordanArm

/-! # Ordered signed circuits from finite dual-interface cycles

A simple cycle in the actual dual-interface graph is already a closed list of
vertices. This module records that list in the project's native
`SignedAgreementCircuit` carrier. In particular, the sign is read from the
cycle root and is constant along every edge; no sign field is assigned by
choice. On a `BoundedOddComponent`, every dual-interface edge is an actual
agreement edge, so the existing existential cycle theorem yields an ordered
simple agreement circuit on that same component index.

Exterior selection is a separate issue: an arbitrary dual-interface cycle can
be a hole boundary. The exterior client therefore retains the exact planar
external-edge identification as its geometric input rather than calling every
such cycle external.
-/

set_option warningAsError true

open Set
namespace SquareIce.TorusLimit

open InfiniteVolume

lemma oddFace_of_mem_boundedOddComponent {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {v : Lattice} (hv : v ∈ C.1) : OddFace v := by
  rw [← C.complementComponent_representative] at hv
  exact oddFace_of_mem_complementComponent C.2.2.choose_spec.1 hv

lemma boundedOddComponent_nonempty {h : Lattice → ℤ} (C : BoundedOddComponent h) : C.1.Nonempty := by
  refine ⟨C.representative, ?_⟩
  rw [← C.complementComponent_representative]
  exact seed_mem_complementComponent h C.representative

/-- Every finite square-ice odd component has a simple cycle of literal agreement
edges in its finite F/T dual interface. This does not yet identify that interface
with the ordered external boundary. -/
lemma exists_agreementCycle_boundedOddComponent {h : Lattice → ℤ}
    (C : BoundedOddComponent h) :
    ∃ (u : Lattice) (p : (dualBoundaryGraph C.1).Walk u u), p.IsCycle ∧
      (∀ {a b : Lattice}, (dualBoundaryGraph C.1).Adj a b → AgreementDiagonal h a b) := by
  obtain ⟨u, p, hp⟩ := exists_isCycle_dualBoundaryGraph_of_finite C.2.1
    (fun _ hv => oddFace_of_mem_boundedOddComponent C hv) (boundedOddComponent_nonempty C)
  have hs : OddFace C.representative := C.2.2.choose_spec.1
  have hC := C.complementComponent_representative
  refine ⟨u, p, hp, ?_⟩
  intro a b hab
  apply agreementDiagonal_of_dualBoundaryAdj_component hs
  rw [hC]
  exact hab

/-- The dual-interface graph has no triangle: its diagonal steps reverse the
parity of the first coordinate. -/
lemma not_triangle_dualBoundaryGraph {F : Set Lattice} {u v w : Lattice}
    (huv : (dualBoundaryGraph F).Adj u v)
    (hvw : (dualBoundaryGraph F).Adj v w)
    (hwu : (dualBoundaryGraph F).Adj w u) : False := by
  have huv' := huv.1
  have hvw' := hvw.1
  have hwu' := hwu.1
  rw [diagonalAdjacent_iff_coords] at huv' hvw' hwu'
  rcases huv' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hvw' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases hwu' with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> omega

/-- A simple dual-interface cycle has at least four edges. The graph-cycle
API permits triangles in general, whereas the native polygon carrier quite
correctly requires at least four vertices. -/
lemma four_le_length_of_isCycle_dualBoundaryGraph {F : Set Lattice} {u : Lattice}
    {p : (dualBoundaryGraph F).Walk u u} (hp : p.IsCycle) : 4 ≤ p.length := by
  have hthree : 3 ≤ p.length := hp.isCircuit.three_le_length
  by_contra h
  have hlen : p.length = 3 := by omega
  have hsupp : p.support.length = 4 := by
    rw [SimpleGraph.Walk.length_support, hlen]
  obtain ⟨a, b, c, d, hs⟩ := List.length_eq_four.mp hsupp
  have hhead : a = u := by
    have hh : p.support.head? = some u := by
      rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
    rw [hs] at hh
    simpa using hh
  have hlast : d = u := by
    have hh : p.support.getLast? = some u := by
      rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
    rw [hs] at hh
    simpa using hh
  subst a
  subst d
  have hchain := p.isChain_adj_support
  rw [hs] at hchain
  have hab : (dualBoundaryGraph F).Adj u b := by
    simpa using List.isChain_iff_getElem.mp hchain 0 (by simp)
  have hbc : (dualBoundaryGraph F).Adj b c := by
    simpa using List.isChain_iff_getElem.mp hchain 1 (by simp)
  have hcu : (dualBoundaryGraph F).Adj c u := by
    simpa using List.isChain_iff_getElem.mp hchain 2 (by simp)
  exact not_triangle_dualBoundaryGraph hab hbc hcu

/-- Every edge of a dual-interface cycle in an actual bounded odd component is
an agreement diagonal of its height. -/
lemma agreementDiagonal_of_dualBoundaryAdj_boundedOddComponent
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {u z : Lattice}
    (hu : (dualBoundaryGraph C.1).Adj u z) : AgreementDiagonal h u z := by
  have hC : complementComponent h C.2.2.choose = C.1 := C.2.2.choose_spec.2
  apply agreementDiagonal_of_dualBoundaryAdj_component C.2.2.choose_spec.1
  rw [hC]
  exact hu

/-- A simple cycle in a dual interface of agreement edges is an ordered
signed circuit. -/
theorem signedAgreementCircuit_support_of_agreementDualCycle
    {h : Lattice → ℤ} {F : Set Lattice} {u : Lattice}
    {p : (dualBoundaryGraph F).Walk u u} (hp : p.IsCycle)
    (hA : ∀ {a b : Lattice}, (dualBoundaryGraph F).Adj a b → AgreementDiagonal h a b) :
    SignedAgreementCircuit h (evenSpin h u) p.support := by
  have huEven : EvenFace u := by
    have huv : (dualBoundaryGraph F).Adj u p.snd := p.adj_snd hp.not_nil
    exact (hA huv).2.1
  have hEven : ∀ z ∈ p.support, EvenFace z := by
    intro z hz
    exact p.isChain_adj_support.induction (fun z => EvenFace z) p.support
      (fun {_ _} hab ha => evenFace_of_diagonal (hA hab).1 ha)
      (fun _ => by simpa only [p.head_support] using huEven) z hz
  have hspin : ∀ z ∈ p.support, evenSpin h z = evenSpin h u := by
    intro z hz
    have hz' : evenSpin h z = evenSpin h (p.support.head p.support_ne_nil) := by
      apply p.isChain_adj_support.induction
        (fun z => evenSpin h z = evenSpin h (p.support.head p.support_ne_nil))
        p.support (fun {_ _} hab ha => (hA hab).2.2.symm.trans ha) (fun _ => rfl) z hz
    rwa [p.head_support] at hz'
  refine ⟨⟨?_, p.isChain_adj_support.imp (fun {_ _} hab => hA hab)⟩, ?_,
    hp.nodup_dropLast_support, ?_⟩
  · exact List.forall_iff_forall_mem.mpr (fun z hz => ⟨hEven z hz, hspin z hz⟩)
  · rw [List.head?_eq_some_head p.support_ne_nil,
      List.getLast?_eq_some_getLast p.support_ne_nil, p.head_support,
      p.getLast_support]
  · rw [SimpleGraph.Walk.length_support]
    have := four_le_length_of_isCycle_dualBoundaryGraph hp
    omega

/-- The root sign is constant on every vertex of a simple dual-interface
cycle of a bounded odd component. -/
theorem signedAgreementCircuit_support_of_dualBoundaryCycle
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {u : Lattice}
    {p : (dualBoundaryGraph C.1).Walk u u} (hp : p.IsCycle) :
    SignedAgreementCircuit h (evenSpin h u) p.support :=
  signedAgreementCircuit_support_of_agreementDualCycle hp
    (fun hab => agreementDiagonal_of_dualBoundaryAdj_boundedOddComponent C hab)

/-- The sign attached to the converted cycle has the two literal exterior
values, since it is an actual `evenSpin`, not a newly chosen parameter. -/
lemma rootSign_values_of_dualBoundaryCycle {h : Lattice → ℤ} {u : Lattice} :
    evenSpin h u = 1 ∨ evenSpin h u = -1 := by
  exact signPow_eq_or _

/-- Every bounded odd component has a native ordered signed agreement circuit
arising from its existing finite dual-interface cycle. This is not yet an
assertion that the selected cycle is the external rather than a hole boundary. -/
theorem exists_signedAgreementCircuit_boundedOddComponent
    {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    ∃ (u : Lattice) (p : (dualBoundaryGraph C.1).Walk u u),
      p.IsCycle ∧ SignedAgreementCircuit h (evenSpin h u) p.support := by
  obtain ⟨u, p, hp, _⟩ := exists_agreementCycle_boundedOddComponent C
  exact ⟨u, p, hp, signedAgreementCircuit_support_of_dualBoundaryCycle C hp⟩

end SquareIce.TorusLimit
