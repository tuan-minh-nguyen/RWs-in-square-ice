import SquareIce.TorusLimit.O1PhysicalNesting
import SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalization
import SquareIce.TorusLimit.PlanarComponentPotentials

/-!
# Jordan nesting of the exterior circuits

At a face where two component potentials are nonzero, the two exterior
circuits are disjoint and strictly nested. We prove strict nesting of both
the planar fill and the lattice dual fill.
-/

open Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.PlanarExternalEnclosure
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section
variable {h : Lattice → ℤ}

/-- An endpoint of any dual boundary edge has a nearest neighbour in the
component. Arithmetic is the same as the existing private adjacent-sides
lemma in PlanarExternalEnclosure. -/
lemma exists_adjacent_mem_of_dualBoundaryAdj {F : Set Lattice} {u z : Lattice}
    (hd : dualBoundaryAdj F u z) : ∃ v ∈ F, Adjacent u v := by
  obtain ⟨huz, hue, _hz, v, w, hv, hw, hcut, hmid⟩ := hd
  obtain ⟨a, ha⟩ := hue
  obtain ⟨b, hb⟩ := hv
  have hvw := hcut.1
  rw [diagonalAdjacent_iff_coords] at huz hvw
  have hs1 : u.1 + z.1 = v.1 + w.1 := congrArg Prod.fst hmid
  have hs2 : u.2 + z.2 = v.2 + w.2 := congrArg Prod.snd hmid
  have huv : Adjacent u v := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      rcases hvw with ⟨k1,k2⟩ | ⟨k1,k2⟩ | ⟨k1,k2⟩ | ⟨k1,k2⟩ <;> omega
  have huw : Adjacent u w := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      rcases hvw with ⟨k1,k2⟩ | ⟨k1,k2⟩ | ⟨k1,k2⟩ | ⟨k1,k2⟩ <;> omega
  rcases hcut.2 with ⟨hvF,_⟩ | ⟨hwF,_⟩
  · exact ⟨v,hvF,huv⟩
  · exact ⟨w,hwF,huw⟩

lemma exterior_vertex_adjacent {C : Comp h} (E : NativeExteriorEnclosure C)
    {a : Lattice} (ha : a ∈ E.walk.support) : ∃ v ∈ C.1, Adjacent a v := by
  rw [E.walk.mem_support_iff_exists_mem_edges_of_not_nil E.isCycle.not_nil] at ha
  obtain ⟨e,he,hae⟩ := ha
  induction e using Sym2.ind with
  | _ u z =>
    have hmem : Sym2.Mem a s(u,z) := hae
    rw [Sym2.mem_iff'] at hmem
    have hd : (dualBoundaryGraph C.1).Adj u z := E.walk.adj_of_mem_edges he
    rcases hmem with rfl | rfl
    · exact exists_adjacent_mem_of_dualBoundaryAdj hd
    · exact exists_adjacent_mem_of_dualBoundaryAdj hd.symm

/-- A different component's potential is constant on an entire exterior
circuit, and equals its value on the enclosed physical component. -/
lemma cross_const_exterior {C D : Comp h} (hCD : C ≠ D)
    (E : NativeExteriorEnclosure D) {a : Lattice} (ha : a ∈ E.walk.support) :
    C.potential a = C.potential D.representative := by
  obtain ⟨v,hv,hav⟩ := exterior_vertex_adjacent E ha
  exact cross_const_neighbor hCD (evenFace_mem_signedAgreementPath E.signedCircuit.path ha) hav hv

lemma traces_disjoint_of_active {C D : Comp h} (hCD : C ≠ D)
    (E : NativeExteriorEnclosure C) (F : NativeExteriorEnclosure D)
    {x : Lattice} (hxC : C.potential x ≠ 0) (hxD : D.potential x ≠ 0) :
    Disjoint (RaySpinka.PlanarDuality.PathTrace E.walk.support)
      (RaySpinka.PlanarDuality.PathTrace F.walk.support) := by
  apply Set.disjoint_left.mpr
  intro z hzE hzF
  obtain ⟨a,haE,haF⟩ :=
    PartialCircuitBlocking.exists_common_vertex_of_signedAgreementPath_trace_intersection
      E.signedCircuit.path F.signedCircuit.path ⟨hzE,hzF⟩
  have hc : C.potential D.representative = 0 :=
    (cross_const_exterior hCD F haF).symm.trans (E.potential_eq_zero_of_mem_walk_support haE)
  have hd : D.potential C.representative = 0 :=
    (cross_const_exterior hCD.symm E haE).symm.trans (F.potential_eq_zero_of_mem_walk_support haF)
  rcases cross_ne_or_cross_ne hCD hxC hxD with hne | hne
  · exact hne hc
  · exact hne hd

def interior {C : Comp h} (E : NativeExteriorEnclosure C) : Set (ℝ × ℝ) :=
  boundedComplementInterior (agreementCircuitPolygon E.signedCircuit)

lemma interiors_strictly_nested {C D : Comp h} (hCD : C ≠ D)
    (E : NativeExteriorEnclosure C) (F : NativeExteriorEnclosure D)
    {x : Lattice} (hxC : C.potential x ≠ 0) (hxD : D.potential x ≠ 0) :
    interior E ⊂ interior F ∨ interior F ⊂ interior E := by
  have hd := traces_disjoint_of_active hCD E F hxC hxD
  rcases DKKLMIntermediateLevelGeometry.boundedComplementInterior_nested_of_disjoint
      E.signedCircuit F.signedCircuit hd
      (E.mem_interior_of_potential_ne_zero hxC) (F.mem_interior_of_potential_ne_zero hxD) with hs | hs
  · exact Or.inl (ssubset_of_exterior_subset_of_disjoint C D E.isCycle E.externalEdges
      E.signedCircuit F.signedCircuit hd hs)
  · exact Or.inr (ssubset_of_exterior_subset_of_disjoint D C F.isCycle F.externalEdges
      F.signedCircuit E.signedCircuit hd.symm hs)

/-- Every retained exterior circuit has positive polygon length. -/
instance nativeExteriorEnclosure_neZero {C : Comp h} (E : NativeExteriorEnclosure C) :
    NeZero E.walk.support.dropLast.length := ⟨by
  simp only [List.length_dropLast]
  have := E.signedCircuit.2.2.2
  omega⟩

/-- The first vertex of the component's exterior polygon. -/
def polygonVertex {C : Comp h} (E : NativeExteriorEnclosure C) : Lattice :=
  (agreementCircuitPolygon E.signedCircuit).vert 0

lemma polygonVertex_mem_support {C : Comp h} (E : NativeExteriorEnclosure C) :
    polygonVertex E ∈ E.walk.support := agreementCircuitPolygon_vert_mem' E.signedCircuit 0

lemma polygonVertex_not_mem_interior {C : Comp h} (E : NativeExteriorEnclosure C) :
    Pick.toReal (polygonVertex E) ∉ interior E := by
  intro hi
  apply hi.1
  rw [Pick.LatticePolygon.boundary]
  exact Set.mem_iUnion.mpr ⟨0, left_mem_segment ℝ _ _⟩

/-- The cross-potential determines the direction of the strict Jordan order. -/
lemma interior_ssubset_of_cross_ne {C D : Comp h} (hCD : C ≠ D)
    (E : NativeExteriorEnclosure C) (F : NativeExteriorEnclosure D)
    {x : Lattice} (hxC : C.potential x ≠ 0) (hxD : D.potential x ≠ 0)
    (hcross : C.potential D.representative ≠ 0) : interior F ⊂ interior E := by
  have hv : C.potential (polygonVertex F) ≠ 0 := by
    rw [cross_const_exterior hCD F (polygonVertex_mem_support F)]
    exact hcross
  have hi := E.mem_interior_of_potential_ne_zero hv
  rcases interiors_strictly_nested hCD E F hxC hxD with hs | hs
  · exact (polygonVertex_not_mem_interior F (hs.1 hi)).elim
  · exact hs

lemma cross_ne_of_interior_ssubset {C D : Comp h} (hCD : C ≠ D)
    (E : NativeExteriorEnclosure C) (F : NativeExteriorEnclosure D)
    {x : Lattice} (hxC : C.potential x ≠ 0) (hxD : D.potential x ≠ 0)
    (hs : interior F ⊂ interior E) : C.potential D.representative ≠ 0 := by
  rcases cross_ne_or_cross_ne hCD hxC hxD with hn | hn
  · exact hn
  · exact (hs.2 (interior_ssubset_of_cross_ne hCD.symm F E hxD hxC hn).1).elim

/-- The literal planar fill of the inner component is strictly inside the
filled region of the outer component. -/
theorem filledPlanarRegion_ssubset_of_interior_ssubset {C D : Comp h} (hCD : C ≠ D)
    (E : NativeExteriorEnclosure C) (F : NativeExteriorEnclosure D)
    {x : Lattice} (hxC : C.potential x ≠ 0) (hxD : D.potential x ≠ 0)
    (hnest : interior E ⊂ interior F) :
    filledPlanarRegion (boundedOddPlanarComponent C) ⊂
      filledPlanarRegion (boundedOddPlanarComponent D) := by
  let P := agreementCircuitPolygon E.signedCircuit
  let Q := agreementCircuitPolygon F.signedCircuit
  have hfillC : filledPlanarRegion (boundedOddPlanarComponent C) = interior E ∪ P.boundary :=
    filledPlanarRegion_eq_interior_union_boundary C E.isCycle E.externalEdges E.signedCircuit
  have hfillD : filledPlanarRegion (boundedOddPlanarComponent D) = interior F ∪ Q.boundary :=
    filledPlanarRegion_eq_interior_union_boundary D F.isCycle F.externalEdges F.signedCircuit
  have hva : D.potential (polygonVertex E) ≠ 0 := by
    rw [cross_const_exterior hCD.symm E (polygonVertex_mem_support E)]
    exact cross_ne_of_interior_ssubset hCD.symm F E hxD hxC hnest
  have hvi := F.mem_interior_of_potential_ne_zero hva
  have htraceE := PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace
    E.signedCircuit
  have htraceF := PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace
    F.signedCircuit
  have hdis := Set.disjoint_left.mp (traces_disjoint_of_active hCD E F hxC hxD)
  have htrace : RaySpinka.PlanarDuality.PathTrace E.walk.support ⊆ Q.boundaryᶜ :=
    fun _ hz hq => hdis hz (htraceF hq)
  have hvE : Pick.toReal (polygonVertex E) ∈ P.boundary :=
    toReal_mem_agreementCircuitPolygon_boundary_of_mem E.signedCircuit (polygonVertex_mem_support E)
  have hpre := RaySpinka.PlanarDuality.isPreconnected_pathTrace E.walk.support
  have hinside : P.boundary ⊆ interior F := by
    intro z hz
    have hz' := hpre.subset_connectedComponentIn (htraceE hvE) htrace (htraceE hz)
    refine ⟨connectedComponentIn_subset _ _ hz', ?_⟩
    change Bornology.IsBounded (connectedComponentIn Q.boundaryᶜ z)
    rw [← connectedComponentIn_eq hz']
    exact hvi.2
  have hinner : interior E ∪ P.boundary ⊆ interior F := union_subset hnest.1 hinside
  rw [hfillC, hfillD]
  refine ⟨hinner.trans subset_union_left, fun hreverse => ?_⟩
  have hvF : Pick.toReal (polygonVertex F) ∈ Q.boundary :=
    toReal_mem_agreementCircuitPolygon_boundary_of_mem F.signedCircuit (polygonVertex_mem_support F)
  exact polygonVertex_not_mem_interior F (hinner (hreverse (Or.inr hvF)))

/-- Component geometry with the lattice dual fill. -/
def physicalGeometry (E : ∀ C : Comp h, NativeExteriorEnclosure C) :
    Geometry (Comp h) (ℝ × ℝ) Lattice where
  toAmbient := integerToPlane
  potential C := C.potential
  fill C := integerToPlane '' C.fill
  interior C := interior (E C)
  boundarySign C := C.potential C.representative
  boundarySign_values C := componentPotential_seed_eq_one_or_neg_one h
    C.2.2.choose_spec.1 C.finite_complementComponent_representative
  fill_bounded C := planeFill_bounded h C.representative C.finite_complementComponent_representative

lemma physicalGeometry_nested (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    (x : Lattice) {C D : Comp h} (hC : (physicalGeometry E).Active C x)
    (hD : (physicalGeometry E).Active D x) :
    C = D ∨ (physicalGeometry E).Prec C D ∨ (physicalGeometry E).Prec D C := by
  by_cases he : C = D
  · exact Or.inl he
  · exact Or.inr (interiors_strictly_nested he (E C) (E D) hC hD)

lemma physicalGeometry_fill_ssubset (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    {x : Lattice} {C D : Comp h} (hC : (physicalGeometry E).Active C x)
    (hD : (physicalGeometry E).Active D x) (hprec : (physicalGeometry E).Prec C D) :
    (physicalGeometry E).fill C ⊂ (physicalGeometry E).fill D := by
  have hne : C ≠ D := by
    intro he
    subst D
    exact hprec.2 Set.Subset.rfl
  have hc := cross_ne_of_interior_ssubset hne.symm (E D) (E C) hD hC hprec
  have hf := fill_ssubset_of_cross_ne hne.symm hc
  change integerToPlane '' C.fill ⊂ integerToPlane '' D.fill
  refine ⟨Set.image_mono hf.1, ?_⟩
  intro hr
  apply hf.2
  intro z hz
  have him : integerToPlane z ∈ integerToPlane '' C.fill := hr ⟨z,hz,rfl⟩
  obtain ⟨w,hw,he⟩ := him
  have hinj : Function.Injective integerToPlane :=
    (Real.isometry_intCast.prodMap Real.isometry_intCast).injective
  rwa [hinj he] at hw

/-- At an exterior vertex of C the active physical components are exactly
the strict outer active components of C at the original face x. -/
lemma active_at_exterior_iff (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    {C D : Comp h} {x : Lattice} (hx : (physicalGeometry E).Active C x)
    {a : Lattice} (ha : a ∈ (E C).walk.support) :
    D.potential a ≠ 0 ↔ (physicalGeometry E).Active D x ∧ (physicalGeometry E).Prec C D := by
  by_cases he : D = C
  · subst D
    have hz := (E C).potential_eq_zero_of_mem_walk_support ha
    constructor
    · exact fun hn => (hn hz).elim
    · exact fun hh => (hh.2.2 Set.Subset.rfl).elim
  · have hc := cross_const_exterior he (E C) ha
    constructor
    · intro hn
      have hcross : D.potential C.representative ≠ 0 := by simpa only [hc] using hn
      have hv := outer_value_at_active he hx hcross
      have hd : D.potential x ≠ 0 := fun hz => hcross (hv.symm.trans hz)
      exact ⟨hd, interior_ssubset_of_cross_ne he (E D) (E C) hd hx hcross⟩
    · rintro ⟨hd,hprec⟩
      rw [hc]
      exact cross_ne_of_interior_ssubset he (E D) (E C) hd hx hprec

end
end SquareIce.TorusLimit.O1PhysicalNesting
