import SquareIce.TorusLimit.PlanarExternalBoundaryExhaustion

set_option warningAsError true

/-!
# The radius-three `NestedTent` component and its two dual interfaces

The radius-three odd shell is identified exactly.  Its dual interface has an
inner radius-two cycle and an outer radius-four cycle.  A simple cycle rooted
at `(4,0)` exhausts precisely the outer interface; no assertion is made that
an arbitrary cycle of an arbitrary component is external.
-/

open Set Metric
open scoped Topology

namespace SquareIce
namespace FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent

/-- The twelve odd faces on the Manhattan sphere of radius three. -/
def radiusThreeOddFaces : Set Lattice :=
  {(3,0),(2,1),(1,2),(0,3),(-1,2),(-2,1),(-3,0),(-2,-1),(-1,-2),(0,-3),
    (1,-2),(2,-1)}

private lemma radiusThree_open_0_1 :
    OddOpenStep NestedTent.height (3, 0) (2, 1) := by
  refine ⟨?_, ?_, (2, 0), (3, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_1_2 :
    OddOpenStep NestedTent.height (2, 1) (1, 2) := by
  refine ⟨?_, ?_, (1, 1), (2, 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_2_3 :
    OddOpenStep NestedTent.height (1, 2) (0, 3) := by
  refine ⟨?_, ?_, (0, 2), (1, 3), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_3_4 :
    OddOpenStep NestedTent.height (0, 3) (-1, 2) := by
  refine ⟨?_, ?_, (-1, 3), (0, 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_4_5 :
    OddOpenStep NestedTent.height (-1, 2) (-2, 1) := by
  refine ⟨?_, ?_, (-2, 2), (-1, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_5_6 :
    OddOpenStep NestedTent.height (-2, 1) (-3, 0) := by
  refine ⟨?_, ?_, (-3, 1), (-2, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_6_7 :
    OddOpenStep NestedTent.height (-3, 0) (-2, -1) := by
  refine ⟨?_, ?_, (-2, 0), (-3, -1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_7_8 :
    OddOpenStep NestedTent.height (-2, -1) (-1, -2) := by
  refine ⟨?_, ?_, (-1, -1), (-2, -2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_8_9 :
    OddOpenStep NestedTent.height (-1, -2) (0, -3) := by
  refine ⟨?_, ?_, (0, -2), (-1, -3), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_9_10 :
    OddOpenStep NestedTent.height (0, -3) (1, -2) := by
  refine ⟨?_, ?_, (1, -3), (0, -2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma radiusThree_open_10_11 :
    OddOpenStep NestedTent.height (1, -2) (2, -1) := by
  refine ⟨?_, ?_, (2, -2), (1, -1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

lemma mem_radiusThreeOddFaces_iff_radius {z : Lattice} :
    z ∈ radiusThreeOddFaces ↔ NestedTent.radius z = 3 := by
  simp only [radiusThreeOddFaces, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      norm_num [NestedTent.radius]
  · intro hr
    unfold NestedTent.radius at hr
    rcases abs_cases z.1 with hx | hx <;> rcases abs_cases z.2 with hy | hy <;>
      simp only [hx, hy] at hr <;> (try simp only [Prod.ext_iff]) <;> omega

/-- Every face of the explicit radius-three shell lies in the actual component. -/
theorem radiusThreeOddFaces_subset_component :
    radiusThreeOddFaces ⊆ complementComponent NestedTent.height NestedTent.seedInner := by
  have h01 : Relation.EqvGen (OddOpenStep NestedTent.height) (3,0) (2,1) :=
    oddOpenStep_connected radiusThree_open_0_1
  have h02 := Relation.EqvGen.trans _ _ _ h01 (oddOpenStep_connected radiusThree_open_1_2)
  have h03 := Relation.EqvGen.trans _ _ _ h02 (oddOpenStep_connected radiusThree_open_2_3)
  have h04 := Relation.EqvGen.trans _ _ _ h03 (oddOpenStep_connected radiusThree_open_3_4)
  have h05 := Relation.EqvGen.trans _ _ _ h04 (oddOpenStep_connected radiusThree_open_4_5)
  have h06 := Relation.EqvGen.trans _ _ _ h05 (oddOpenStep_connected radiusThree_open_5_6)
  have h07 := Relation.EqvGen.trans _ _ _ h06 (oddOpenStep_connected radiusThree_open_6_7)
  have h08 := Relation.EqvGen.trans _ _ _ h07 (oddOpenStep_connected radiusThree_open_7_8)
  have h09 := Relation.EqvGen.trans _ _ _ h08 (oddOpenStep_connected radiusThree_open_8_9)
  have h010 := Relation.EqvGen.trans _ _ _ h09 (oddOpenStep_connected radiusThree_open_9_10)
  have h011 := Relation.EqvGen.trans _ _ _ h010 (oddOpenStep_connected radiusThree_open_10_11)
  intro z hz
  simp only [radiusThreeOddFaces, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_mem_complementComponent _ _
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · exact h07
  · exact h08
  · exact h09
  · exact h010
  · exact h011

/-- The radius-three component is exactly the twelve-face odd shell. -/
theorem radiusThreeComplementComponent_eq :
    complementComponent NestedTent.height NestedTent.seedInner = radiusThreeOddFaces := by
  apply Set.Subset.antisymm
  · intro z hz
    exact mem_radiusThreeOddFaces_iff_radius.mpr (NestedTent.mem_inner_of_radius_three hz)
  · exact radiusThreeOddFaces_subset_component

/-- Membership in the actual component is decided by Manhattan radius. -/
theorem mem_radiusThreeComponent_iff_radius {z : Lattice} :
    z ∈ complementComponent NestedTent.height NestedTent.seedInner ↔
      NestedTent.radius z = 3 := by
  rw [radiusThreeComplementComponent_eq]
  exact mem_radiusThreeOddFaces_iff_radius

/-- Every dual-interface edge is an agreement edge on exactly one of the two
Manhattan spheres of radii two and four. -/
theorem radiusThreeDualBoundaryAdj_iff {u z : Lattice} :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner) u z ↔
      AgreementDiagonal NestedTent.height u z ∧
        (NestedTent.radius u = 2 ∨ NestedTent.radius u = 4) ∧
          NestedTent.radius z = NestedTent.radius u := by
  constructor
  · intro h
    have ha : AgreementDiagonal NestedTent.height u z :=
      agreementDiagonal_of_dualBoundaryAdj_component oddFace_seedInner h
    refine ⟨ha, ?_, nestedTent_radius_eq_of_agreementDiagonal ha⟩
    rcases h.1 with hd | hd | hd | hd
    · subst z
      have hc := (dualBoundaryGraph_adj_northeast _ u h.2.1).mp h
      simp only [mem_radiusThreeComponent_iff_radius, NestedTent.radius,
        Prod.fst_add, Prod.snd_add, add_zero] at hc ⊢
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        rcases abs_cases (u.1 + 1) with hx1 | hx1 <;>
        rcases abs_cases (u.2 + 1) with hy1 | hy1 <;>
        simp only [hx.1, hy.1, hx1.1, hy1.1] at * <;> omega
    · subst z
      have h' : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).Adj u (u + (-1,-1)) := by
        change dualBoundaryAdj _ u (u + (-1,-1))
        simpa only [sub_eq_add_neg, Prod.neg_mk, neg_neg] using h
      have hc := (dualBoundaryGraph_adj_southwest _ u h.2.1).mp h'
      simp only [mem_radiusThreeComponent_iff_radius, NestedTent.radius,
        Prod.fst_add, Prod.snd_add, add_zero] at hc ⊢
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        rcases abs_cases (u.1 + -1) with hx1 | hx1 <;>
        rcases abs_cases (u.2 + -1) with hy1 | hy1 <;>
        simp only [hx.1, hy.1, hx1.1, hy1.1] at * <;> omega
    · subst z
      have hc := (dualBoundaryGraph_adj_southeast _ u h.2.1).mp h
      simp only [mem_radiusThreeComponent_iff_radius, NestedTent.radius,
        Prod.fst_add, Prod.snd_add, add_zero] at hc ⊢
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        rcases abs_cases (u.1 + 1) with hx1 | hx1 <;>
        rcases abs_cases (u.2 + -1) with hy1 | hy1 <;>
        simp only [hx.1, hy.1, hx1.1, hy1.1] at * <;> omega
    · subst z
      have h' : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).Adj u
          (u + (-1,1)) := by
        change dualBoundaryAdj _ u (u + (-1,1))
        simpa only [sub_eq_add_neg, Prod.neg_mk, neg_neg] using h
      have hc := (dualBoundaryGraph_adj_northwest _ u h.2.1).mp h'
      simp only [mem_radiusThreeComponent_iff_radius, NestedTent.radius,
        Prod.fst_add, Prod.snd_add, add_zero] at hc ⊢
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        rcases abs_cases (u.1 + -1) with hx1 | hx1 <;>
        rcases abs_cases (u.2 + 1) with hy1 | hy1 <;>
        simp only [hx.1, hy.1, hx1.1, hy1.1] at * <;> omega
  · rintro ⟨ha, hu, hz⟩
    rcases ha.1 with hd | hd | hd | hd
    · subst z
      apply (dualBoundaryGraph_adj_northeast _ u ha.2.1).mpr
      simp only [mem_radiusThreeComponent_iff_radius, NestedTent.radius,
        Prod.fst_add, Prod.snd_add, add_zero] at hu hz ⊢
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        rcases abs_cases (u.1 + 1) with hx1 | hx1 <;>
        rcases abs_cases (u.2 + 1) with hy1 | hy1 <;>
        simp only [hx.1, hy.1, hx1.1, hy1.1] at * <;> omega
    · subst z
      apply (dualBoundaryGraph_adj_southwest _ u ha.2.1).mpr
      simp only [mem_radiusThreeComponent_iff_radius, NestedTent.radius,
        Prod.fst_add, Prod.snd_add,
        sub_eq_add_neg, Prod.neg_mk, add_zero] at hu hz ⊢
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        rcases abs_cases (u.1 + -1) with hx1 | hx1 <;>
        rcases abs_cases (u.2 + -1) with hy1 | hy1 <;>
        simp only [hx.1, hy.1, hx1.1, hy1.1] at * <;> omega
    · subst z
      apply (dualBoundaryGraph_adj_southeast _ u ha.2.1).mpr
      simp only [mem_radiusThreeComponent_iff_radius, NestedTent.radius,
        Prod.fst_add, Prod.snd_add, add_zero] at hu hz ⊢
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        rcases abs_cases (u.1 + 1) with hx1 | hx1 <;>
        rcases abs_cases (u.2 + -1) with hy1 | hy1 <;>
        simp only [hx.1, hy.1, hx1.1, hy1.1] at * <;> omega
    · subst z
      apply (dualBoundaryGraph_adj_northwest _ u ha.2.1).mpr
      simp only [mem_radiusThreeComponent_iff_radius, NestedTent.radius,
        Prod.fst_add, Prod.snd_add,
        sub_eq_add_neg, Prod.neg_mk, neg_neg, add_zero] at hu hz ⊢
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        rcases abs_cases (u.1 + -1) with hx1 | hx1 <;>
        rcases abs_cases (u.2 + 1) with hy1 | hy1 <;>
        simp only [hx.1, hy.1, hx1.1, hy1.1] at * <;> omega


/-- The eight even vertices on the inner interface sphere. -/
def radiusThreeInnerVertices : Set Lattice :=
  {(2,0),(1,1),(0,2),(-1,1),(-2,0),(-1,-1),(0,-2),(1,-1)}

/-- The sixteen even vertices on the outer interface sphere. -/
def radiusThreeOuterVertices : Set Lattice :=
  {(4,0),(3,1),(2,2),(1,3),(0,4),(-1,3),(-2,2),(-3,1),(-4,0),(-3,-1),(-2,-2),(-1,-3),(0,-4),(1,-3),(2,-2),(3,-1)}

lemma mem_radiusThreeInnerVertices_iff_radius {u : Lattice} :
    u ∈ radiusThreeInnerVertices ↔ NestedTent.radius u = 2 := by
  simp only [radiusThreeInnerVertices, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num [NestedTent.radius]
  · intro hr
    have hc : (u.1 = 2 ∧ u.2 = 0) ∨
      (u.1 = 1 ∧ u.2 = 1) ∨
      (u.1 = 0 ∧ u.2 = 2) ∨
      (u.1 = -1 ∧ u.2 = 1) ∨
      (u.1 = -2 ∧ u.2 = 0) ∨
      (u.1 = -1 ∧ u.2 = -1) ∨
      (u.1 = 0 ∧ u.2 = -2) ∨
      (u.1 = 1 ∧ u.2 = -1) := by
      unfold NestedTent.radius at hr
      rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
        simp only [hx.1, hy.1] at hr <;> omega
    simp only [Prod.ext_iff]
    exact hc

lemma mem_radiusThreeOuterVertices_iff_radius {u : Lattice} :
    u ∈ radiusThreeOuterVertices ↔ NestedTent.radius u = 4 := by
  simp only [radiusThreeOuterVertices, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl) <;> norm_num [NestedTent.radius]
  · intro hr
    simp only [Prod.ext_iff]
    unfold NestedTent.radius at hr
    have hx0 := abs_nonneg u.1
    have hy0 := abs_nonneg u.2
    have hx : |u.1| ≤ 4 := by omega
    have hy : |u.2| ≤ 4 := by omega
    rcases abs_le.mp hx with ⟨hxl, hxu⟩
    rcases abs_le.mp hy with ⟨hyl, hyu⟩
    interval_cases u.1 <;> interval_cases u.2 <;> norm_num at hr <;> norm_num

lemma radiusThreeDualBoundaryAdj_left_mem {u z : Lattice}
    (h : dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner) u z) :
    u ∈ radiusThreeInnerVertices ∪ radiusThreeOuterVertices := by
  have hr := (radiusThreeDualBoundaryAdj_iff.mp h).2.1
  exact hr.imp mem_radiusThreeInnerVertices_iff_radius.mpr
    mem_radiusThreeOuterVertices_iff_radius.mpr

lemma radiusThreeDualBoundaryAdj_right_mem {u z : Lattice}
    (h : dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner) u z) :
    z ∈ radiusThreeInnerVertices ∪ radiusThreeOuterVertices := by
  have hd := radiusThreeDualBoundaryAdj_iff.mp h
  have hr := hd.2.2
  have hr' : NestedTent.radius z = 2 ∨ NestedTent.radius z = 4 := by
    rcases hd.2.1 with hu | hu
    · exact Or.inl (hr.trans hu)
    · exact Or.inr (hr.trans hu)
  exact hr'.imp mem_radiusThreeInnerVertices_iff_radius.mpr
    mem_radiusThreeOuterVertices_iff_radius.mpr

/-- The oriented outer agreement edges.  They form sixteen undirected edges. -/
def radiusThreeOuterAgreementEdges : Set (Lattice × Lattice) :=
  {e | AgreementDiagonal NestedTent.height e.1 e.2 ∧
    NestedTent.radius e.1 = 4 ∧ NestedTent.radius e.2 = 4}

/-- On the outer sphere, agreement and actual dual-interface adjacency coincide. -/
theorem radiusThreeOuterAgreementEdges_iff {u z : Lattice} :
    (u,z) ∈ radiusThreeOuterAgreementEdges ↔
      dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner) u z ∧
        u ∈ radiusThreeOuterVertices := by
  constructor
  · intro he
    have hd := radiusThreeDualBoundaryAdj_iff.mpr
      ⟨he.1, Or.inr he.2.1, he.2.2.trans he.2.1.symm⟩
    exact ⟨hd, mem_radiusThreeOuterVertices_iff_radius.mpr he.2.1⟩
  · intro hd
    have h := radiusThreeDualBoundaryAdj_iff.mp hd.1
    have hu := mem_radiusThreeOuterVertices_iff_radius.mp hd.2
    exact ⟨h.1, hu, h.2.2.trans hu⟩

private lemma radiusThreeOuter_adj_0 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (4,0) (3,1) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_1 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (3,1) (2,2) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_2 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (2,2) (1,3) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_3 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (1,3) (0,4) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_4 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (0,4) (-1,3) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_5 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (-1,3) (-2,2) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_6 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (-2,2) (-3,1) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_7 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (-3,1) (-4,0) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_8 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (-4,0) (-3,-1) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_9 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (-3,-1) (-2,-2) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_10 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (-2,-2) (-1,-3) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_11 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (-1,-3) (0,-4) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_12 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (0,-4) (1,-3) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_13 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (1,-3) (2,-2) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_14 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (2,-2) (3,-1) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

private lemma radiusThreeOuter_adj_15 :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (3,-1) (4,0) := by
  apply radiusThreeDualBoundaryAdj_iff.mpr
  norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
    NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

/-- Every outer vertex is reachable from the root `(4,0)`. -/
lemma radiusThreeOuterVertices_reachable {u : Lattice}
    (hu : u ∈ radiusThreeOuterVertices) :
    (dualBoundaryGraph (complementComponent NestedTent.height NestedTent.seedInner)).Reachable
      (4,0) u := by
  let G := dualBoundaryGraph (complementComponent NestedTent.height NestedTent.seedInner)
  have h0 : G.Adj (4,0) (3,1) := radiusThreeOuter_adj_0
  have h1 : G.Adj (3,1) (2,2) := radiusThreeOuter_adj_1
  have h2 : G.Adj (2,2) (1,3) := radiusThreeOuter_adj_2
  have h3 : G.Adj (1,3) (0,4) := radiusThreeOuter_adj_3
  have h4 : G.Adj (0,4) (-1,3) := radiusThreeOuter_adj_4
  have h5 : G.Adj (-1,3) (-2,2) := radiusThreeOuter_adj_5
  have h6 : G.Adj (-2,2) (-3,1) := radiusThreeOuter_adj_6
  have h7 : G.Adj (-3,1) (-4,0) := radiusThreeOuter_adj_7
  have h8 : G.Adj (-4,0) (-3,-1) := radiusThreeOuter_adj_8
  have h9 : G.Adj (-3,-1) (-2,-2) := radiusThreeOuter_adj_9
  have h10 : G.Adj (-2,-2) (-1,-3) := radiusThreeOuter_adj_10
  have h11 : G.Adj (-1,-3) (0,-4) := radiusThreeOuter_adj_11
  have h12 : G.Adj (0,-4) (1,-3) := radiusThreeOuter_adj_12
  have h13 : G.Adj (1,-3) (2,-2) := radiusThreeOuter_adj_13
  have h14 : G.Adj (2,-2) (3,-1) := radiusThreeOuter_adj_14
  simp only [radiusThreeOuterVertices, mem_insert_iff, mem_singleton_iff] at hu
  change G.Reachable (4,0) u
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact SimpleGraph.Reachable.rfl
  · exact h0.reachable
  · exact h0.reachable.trans (h1.reachable)
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable)))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable)))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable))))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable.trans (h7.reachable)))))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable.trans (h7.reachable.trans (h8.reachable))))))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable.trans (h7.reachable.trans (h8.reachable.trans (h9.reachable)))))))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable.trans (h7.reachable.trans (h8.reachable.trans (h9.reachable.trans (h10.reachable))))))))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable.trans (h7.reachable.trans (h8.reachable.trans (h9.reachable.trans (h10.reachable.trans (h11.reachable)))))))))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable.trans (h7.reachable.trans (h8.reachable.trans (h9.reachable.trans (h10.reachable.trans (h11.reachable.trans (h12.reachable))))))))))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable.trans (h7.reachable.trans (h8.reachable.trans (h9.reachable.trans (h10.reachable.trans (h11.reachable.trans (h12.reachable.trans (h13.reachable)))))))))))))
  · exact h0.reachable.trans (h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (h4.reachable.trans (h5.reachable.trans (h6.reachable.trans (h7.reachable.trans (h8.reachable.trans (h9.reachable.trans (h10.reachable.trans (h11.reachable.trans (h12.reachable.trans (h13.reachable.trans (h14.reachable))))))))))))))

/-- Reachability from `(4,0)` cannot cross to the inner sphere. -/
lemma radiusThree_reachable_mem_outer {u : Lattice}
    (hr : (dualBoundaryGraph (complementComponent NestedTent.height NestedTent.seedInner)).Reachable
      (4,0) u) : u ∈ radiusThreeOuterVertices := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at hr
  induction hr with
  | refl => exact mem_radiusThreeOuterVertices_iff_radius.mpr (by norm_num [NestedTent.radius])
  | tail hxy huv ih =>
      have hz := (radiusThreeDualBoundaryAdj_iff.mp huv).2.2
      exact mem_radiusThreeOuterVertices_iff_radius.mpr
        (hz.trans (mem_radiusThreeOuterVertices_iff_radius.mp ih))


/-- Both spheres have degree two, so the full dual interface is a disjoint
union of cycles. -/
theorem radiusThreeDualBoundaryGraph_isCycles :
    (dualBoundaryGraph (complementComponent NestedTent.height NestedTent.seedInner)).IsCycles := by
  intro v hv
  obtain ⟨w, hvw⟩ := hv
  have hv' := radiusThreeDualBoundaryAdj_left_mem hvw
  rcases hv' with hv' | hv'
  · simp only [radiusThreeInnerVertices, mem_insert_iff, mem_singleton_iff] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (2,0) =
          {(1,1), (1,-1)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (1,1) =
          {(0,2), (2,0)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (0,2) =
          {(-1,1), (1,1)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-1,1) =
          {(-2,0), (0,2)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-2,0) =
          {(-1,-1), (-1,1)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-1,-1) =
          {(0,-2), (-2,0)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (0,-2) =
          {(1,-1), (-1,-1)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (1,-1) =
          {(2,0), (0,-2)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
  · simp only [radiusThreeOuterVertices, mem_insert_iff, mem_singleton_iff] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (4,0) =
          {(3,1), (3,-1)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (3,1) =
          {(2,2), (4,0)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (2,2) =
          {(1,3), (3,1)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (1,3) =
          {(0,4), (2,2)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (0,4) =
          {(-1,3), (1,3)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-1,3) =
          {(-2,2), (0,4)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-2,2) =
          {(-3,1), (-1,3)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-3,1) =
          {(-4,0), (-2,2)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-4,0) =
          {(-3,-1), (-3,1)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-3,-1) =
          {(-2,-2), (-4,0)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-2,-2) =
          {(-1,-3), (-3,-1)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (-1,-3) =
          {(0,-4), (-2,-2)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (0,-4) =
          {(1,-3), (-1,-3)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (1,-3) =
          {(2,-2), (0,-4)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (2,-2) =
          {(3,-1), (1,-3)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num
    · have hN : (dualBoundaryGraph
          (complementComponent NestedTent.height NestedTent.seedInner)).neighborSet (3,-1) =
          {(4,0), (2,-2)} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
        change dualBoundaryAdj _ _ _ ↔ _
        rw [radiusThreeDualBoundaryAdj_iff]
        constructor
        · intro h
          have hd := h.1.1
          have hr := h.2.2
          rcases hd with hd | hd | hd | hd <;> subst z <;>
            norm_num [NestedTent.radius] at hr <;> norm_num [Prod.ext_iff]
        · intro h
          rcases h with rfl | rfl <;>
            norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
              NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
      rw [hN]
      norm_num


/-- The concrete closed outer walk. -/
def radiusThreeOuterCycle :
    (dualBoundaryGraph (complementComponent NestedTent.height NestedTent.seedInner)).Walk
      (4,0) (4,0) :=
  (SimpleGraph.Walk.cons radiusThreeOuter_adj_0
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_1
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_2
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_3
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_4
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_5
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_6
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_7
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_8
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_9
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_10
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_11
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_12
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_13
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_14
    (SimpleGraph.Walk.cons radiusThreeOuter_adj_15 SimpleGraph.Walk.nil))))))))))))))))

/-- The explicit outer walk has no repeated vertex except its closing root. -/
theorem radiusThreeOuterCycle_isCycle : radiusThreeOuterCycle.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide⟩
  · rw [ne_eq, SimpleGraph.Walk.eq_nil_iff_nil]
    exact SimpleGraph.Walk.not_nil_cons
  · decide

/-- **Radius-three outer-circuit exhaustion.**  Every simple interface cycle
rooted at `(4,0)` has exactly the edge support of the outer agreement circuit.
The separate inner radius-two cycle is deliberately not called external. -/
theorem radiusThreeOuterDualBoundary_cycle_exhausts
    {p : (dualBoundaryGraph (complementComponent NestedTent.height NestedTent.seedInner)).Walk
      (4,0) (4,0)} (hp : p.IsCycle) {u z : Lattice} :
    s(u,z) ∈ p.edges ↔ (u,z) ∈ radiusThreeOuterAgreementEdges := by
  constructor
  · intro he
    have hsub : p.toSubgraph.Adj u z :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
    have hd := p.toSubgraph.adj_sub hsub
    have hu : u ∈ p.support :=
      p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hsub)
    obtain ⟨q, r, hqr⟩ := p.mem_support_iff_exists_append.mp hu
    have hout := radiusThree_reachable_mem_outer q.reachable
    exact radiusThreeOuterAgreementEdges_iff.mpr ⟨hd, hout⟩
  · intro he
    have hd := radiusThreeOuterAgreementEdges_iff.mp he
    have hr := radiusThreeOuterVertices_reachable hd.2
    have hu : u ∈ p.support := mem_support_of_reachable_of_isCycle hp
      radiusThreeDualBoundaryGraph_isCycles hr
    have hsub : p.toSubgraph.Adj u z :=
      (hp.adj_toSubgraph_iff_of_isCycles radiusThreeDualBoundaryGraph_isCycles
        (p.mem_verts_toSubgraph.mpr hu) z).mpr hd.1
    exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hsub

/-- The concrete cycle client is nonvacuous: its edges are exactly the outer
agreement edges, not merely the edges of an existentially quantified walk. -/
theorem radiusThreeOuterCycle_edge_support {u z : Lattice} :
    s(u,z) ∈ radiusThreeOuterCycle.edges ↔ (u,z) ∈ radiusThreeOuterAgreementEdges :=
  radiusThreeOuterDualBoundary_cycle_exhausts radiusThreeOuterCycle_isCycle

/-- A concrete inner interface edge is excluded from the outer circuit. -/
theorem radiusThree_inner_edge_not_outer :
    dualBoundaryAdj (complementComponent NestedTent.height NestedTent.seedInner)
      (2,0) (1,1) ∧ ((2,0),(1,1)) ∉ radiusThreeOuterAgreementEdges := by
  constructor
  · apply radiusThreeDualBoundaryAdj_iff.mpr
    norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
      NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]
  · intro he
    have hr := he.2.1
    norm_num [NestedTent.radius] at hr

/-- Precise planar client.  The only remaining input is the literal planar
external-boundary identification; no such general theorem is asserted here. -/
theorem radiusThree_externalBoundaryCircuit_unique_of_planar_eq
    (hplanar : planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal NestedTent.seedInner)) = radiusThreeOuterAgreementEdges)
    {p : (dualBoundaryGraph (complementComponent NestedTent.height NestedTent.seedInner)).Walk
      (4,0) (4,0)} (hp : p.IsCycle) {u z : Lattice} :
    s(u,z) ∈ p.edges ↔
      (u,z) ∈ planarExternalBoundaryEdges NestedTent.height
        (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
          (Pick.toReal NestedTent.seedInner)) := by
  rw [hplanar]
  exact radiusThreeOuterDualBoundary_cycle_exhausts hp

end FiniteParentExternalBoundary
end SquareIce
