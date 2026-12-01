import SquareIce.TorusLimit.DualBoundaryCycle
import SquareIce.Components.BoundedOddComponent

/-! # Literal square-ice clients of the finite dual-interface cycle theorem -/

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

/-- A concrete nonempty odd cell used to check that the interface client is not vacuous. -/
def unitOddCell : Set Lattice := {(1, 0)}

lemma oddFace_mem_unitOddCell : ∀ v ∈ unitOddCell, OddFace v := by
  intro v hv
  rw [unitOddCell, Set.mem_singleton_iff] at hv
  subst v
  exact ⟨0, rfl⟩

lemma unitOddCell_finite : unitOddCell.Finite := Set.finite_singleton _

lemma unitOddCell_nonempty : unitOddCell.Nonempty := Set.singleton_nonempty _

/-- The actual dual interface of one concrete odd cell contains a simple cycle. -/
lemma exists_isCycle_unitOddCell_dualBoundaryGraph :
    ∃ (u : Lattice) (p : (dualBoundaryGraph unitOddCell).Walk u u), p.IsCycle :=
  exists_isCycle_dualBoundaryGraph_of_finite unitOddCell_finite oddFace_mem_unitOddCell
    unitOddCell_nonempty

lemma unitOddCell_adj_AB :
    (dualBoundaryGraph unitOddCell).Adj (2, 0) (1, 1) := by
  apply (dualBoundaryGraph_adj_northwest unitOddCell (2, 0) ⟨1, rfl⟩).mpr
  exact Or.inl ⟨by norm_num [unitOddCell], by norm_num [unitOddCell, Prod.ext_iff]⟩

lemma unitOddCell_adj_BC :
    (dualBoundaryGraph unitOddCell).Adj (1, 1) (0, 0) := by
  apply (dualBoundaryGraph_adj_southwest unitOddCell (1, 1) ⟨1, rfl⟩).mpr
  exact Or.inl ⟨by norm_num [unitOddCell], by norm_num [unitOddCell, Prod.ext_iff]⟩

lemma unitOddCell_adj_CD :
    (dualBoundaryGraph unitOddCell).Adj (0, 0) (1, -1) := by
  apply (dualBoundaryGraph_adj_southeast unitOddCell (0, 0) ⟨0, rfl⟩).mpr
  exact Or.inl ⟨by norm_num [unitOddCell], by norm_num [unitOddCell, Prod.ext_iff]⟩

lemma unitOddCell_adj_DA :
    (dualBoundaryGraph unitOddCell).Adj (1, -1) (2, 0) := by
  apply (dualBoundaryGraph_adj_northeast unitOddCell (1, -1) ⟨0, rfl⟩).mpr
  exact Or.inr ⟨by norm_num [unitOddCell], by norm_num [unitOddCell, Prod.ext_iff]⟩

/-- The literal boundary square of one odd cell, in the native even-diagonal
coordinates, is a nonempty simple cycle. -/
lemma unitOddCellBoundaryWalk_isCycle :
    (SimpleGraph.Walk.cons unitOddCell_adj_AB (.cons unitOddCell_adj_BC
      (.cons unitOddCell_adj_CD (.cons unitOddCell_adj_DA .nil))) :
      (dualBoundaryGraph unitOddCell).Walk (2, 0) (2, 0)).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · decide
  · simp
  · decide

end SquareIce.TorusLimit
