import SquareIce.Components.HeightGauge
import SquareIce.InfiniteVolume.Basic
import SquareIce.TorusLimit.AgreementDiagonalGeometry

/-! # Discrete odd-face components in the embedded agreement graph -/

open Set

namespace SquareIce.TorusLimit

open InfiniteVolume

/-- The union of the straight segments representing the agreement edges.
Face centres are placed at their integer indices, a common translation of
the embedding with half-integer centres. -/
def embeddedAgreementEdges (h : Lattice → ℤ) : Set (ℝ × ℝ) :=
  {p | ∃ u z : Lattice, AgreementDiagonal h u z ∧
    p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z)}

theorem embeddedAgreementEdges_sub_even {h : Lattice → ℤ} {a : ℤ} (ha : Even a) :
    embeddedAgreementEdges (fun z => h z - a) = embeddedAgreementEdges h := by
  ext p
  simp only [embeddedAgreementEdges, Set.mem_ofPred_eq, agreementDiagonal_sub_even_iff ha]

private theorem oddFace_mem_agreementComplement
    (h : Lattice → ℤ) {v : Lattice} (hv : OddFace v) :
    Pick.toReal v ∈ (embeddedAgreementEdges h)ᶜ := by
  rintro ⟨u, z, ha, hseg⟩
  have hp : DiagonalAdjacent v (v + (1, 1)) := Or.inl rfl
  have hm : DiagonalAdjacent v (v + (-1, -1)) := Or.inr (Or.inl (by abel))
  have hmidp := even_odd_segment_intersection_eq_midpoint ha.1 ha.2.1 hp hv
    ⟨hseg, left_mem_segment ℝ _ _⟩
  have hmidm := even_odd_segment_intersection_eq_midpoint ha.1 ha.2.1 hm hv
    ⟨hseg, left_mem_segment ℝ _ _⟩
  have h := congrArg Prod.fst (hmidp.symm.trans hmidm)
  simp only [Prod.fst_add] at h
  omega

/-- An open edge of the odd-face lattice lies entirely in the complement of
the embedded even agreement edges. -/
theorem oddOpenStep_segment_subset_agreementComplement
    {h : Lattice → ℤ} {v w : Lattice} (hs : OddOpenStep h v w) :
    segment ℝ (Pick.toReal v) (Pick.toReal w) ⊆ (embeddedAgreementEdges h)ᶜ := by
  obtain ⟨hd, hv, u', z', hu', _, huv, huw, hzv, hzw, hspin⟩ := hs
  have hne : u' ≠ z' := fun heq => hspin (congrArg (evenSpin h) heq)
  have hsquare := common_neighbours_diagonal hd huv huw hzv hzw hne
  rintro p hp ⟨u, z, ha, hseg⟩
  have hmid := even_odd_segment_intersection_eq_midpoint ha.1 ha.2.1 hd hv ⟨hseg, hp⟩
  rcases eq_or_swap_of_diagonal_midpoint ha.1 hsquare.1 ha.2.1 hu'
      (hmid.trans hsquare.2.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hspin ha.2.2
  · exact hspin ha.2.2.symm

/-- An even diagonal crossing a step from a component to an odd face outside
it belongs to the agreement graph. -/
theorem agreementDiagonal_of_componentBoundary
    {h : Lattice → ℤ} {seed v w u z : Lattice} (hseed : OddFace seed)
    (hv : v ∈ complementComponent h seed) (hw : w ∉ complementComponent h seed)
    (hvw : DiagonalAdjacent v w) (huv : Adjacent u v) (huw : Adjacent u w)
    (hzv : Adjacent z v) (hzw : Adjacent z w) (huz : u ≠ z) :
    AgreementDiagonal h u z := by
  have hvodd := oddFace_of_mem_complementComponent hseed hv
  have hu := evenFace_of_odd_adjacent huv hvodd
  have hz := evenFace_of_odd_adjacent hzv hvodd
  refine ⟨(common_neighbours_diagonal hvw huv huw hzv hzw huz).1, hu, ?_⟩
  by_contra hne
  have hstep : OddOpenStep h v w := ⟨hvw, hvodd, u, z, hu, hz, huv, huw, hzv, hzw, hne⟩
  exact hw ((mem_complementComponent_iff_of_openStep seed v w hstep).mp hv)

/-- Every odd face in an actual discrete complementary component belongs to
the same planar complementary component as its seed. -/
theorem toReal_mem_planarComponent_of_mem_complementComponent
    {h : Lattice → ℤ} {seed v : Lattice} (hs : OddFace seed)
    (hv : v ∈ complementComponent h seed) :
    Pick.toReal v ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) := by
  change Relation.EqvGen (OddOpenStep h) seed v at hv
  induction hv with
  | rel a b hab =>
    have hseg : Convex ℝ (segment ℝ (Pick.toReal a) (Pick.toReal b)) :=
      convex_segment _ _
    exact hseg.isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ _ _)
      (oddOpenStep_segment_subset_agreementComplement hab) (right_mem_segment ℝ _ _)
  | refl a =>
    exact mem_connectedComponentIn (oddFace_mem_agreementComplement h hs)
  | symm a b hab ih =>
    have ha : OddFace a :=
      oddFace_of_mem_complementComponent hs (Relation.EqvGen.symm _ _ hab)
    rw [← connectedComponentIn_eq (ih ha)]
    exact mem_connectedComponentIn (oddFace_mem_agreementComplement h ha)
  | trans a b c hab _ ihab ihbc =>
    have hb : OddFace b := oddFace_of_mem_complementComponent hs hab
    rw [connectedComponentIn_eq (ihab hs)]
    exact ihbc hb

/-- Physical boundedness of the planar component at an odd face entails
finiteness of the corresponding component of the odd-face lattice. -/
theorem finite_complementComponent_of_isBounded_planar
    {h : Lattice → ℤ} {seed : Lattice} (hs : OddFace seed)
    (hb : Bornology.IsBounded
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))) :
    (complementComponent h seed).Finite := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hb
  refine (boxFaces ⌈r⌉₊).finite_toSet.subset ?_
  intro v hv
  have hball := hr (toReal_mem_planarComponent_of_mem_complementComponent hs hv)
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal,
    Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at hball
  have hxR : |(v.1 : ℝ)| ≤ (⌈r⌉₊ : ℝ) := hball.1.trans (Nat.le_ceil r)
  have hyR : |(v.2 : ℝ)| ≤ (⌈r⌉₊ : ℝ) := hball.2.trans (Nat.le_ceil r)
  have hx : |v.1| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast hxR
  have hy : |v.2| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast hyR
  change v ∈ boxFaces ⌈r⌉₊
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc]
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩

end SquareIce.TorusLimit
