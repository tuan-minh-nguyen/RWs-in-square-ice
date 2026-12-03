import SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
import SquareIce.TorusLimit.GeometricHighestPathInterface
import SquareIce.TorusLimit.PlanarExternalEnclosure
import SquareIce.TorusLimit.PlanarExternalNoncrossing
import SquareIce.TorusLimit.PlanarExteriorSeedIdentification
import SquareIce.TorusLimit.AgreementPlanarGeometry
import SquareIce.TorusLimit.DKKLMIntermediateLevelGeometry

/-!
# Exact two-annulus component localization ingredients

This module keeps the two annuli of `main.tex`, lines 2710--2724, separate.
The older `JordanNestedSignedCircuits` interface has a common pair of radii;
the conversion below weakens only the lower annulus bounds, never a component
or radius conclusion.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory InnerProductSpace
open MeasureTheory Filter Set Classical

namespace SquareIce.Analysis.O2NativeCelwideTwoCircuit

open SquareIce Components InfiniteVolume TorusLimit
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.O1O3ProtectiveBatch

noncomputable section

/-- The literal nested opposite-signed event at manuscript scale `A`.
The inner circuit is in `Q_{4A} \ Q_A`, the outer one is in
`Q_{32A} \ Q_{8A}`, and their bounded Jordan sides are nested around `seed`. -/
structure ManuscriptNestedSignedCircuits (h : Lattice → ℤ) (seed : Lattice)
    (A : ℕ) (outerSign innerSign : ℤ) where
  outer : List Lattice
  inner : List Lattice
  outer_ann : CircuitInAnnulus seed (8 * A) (32 * A) outer
  inner_ann : CircuitInAnnulus seed A (4 * A) inner
  outer_signed : SignedAgreementCircuit h outerSign outer
  inner_signed : SignedAgreementCircuit h innerSign inner
  inner_inside : Pick.toReal seed ∈
    boundedComplementInterior (agreementCircuitPolygon inner_signed)
  nested : boundedComplementInterior (agreementCircuitPolygon inner_signed) ⊆
    boundedComplementInterior (agreementCircuitPolygon outer_signed)

/-- Weaken the two literal annuli to the common-annulus interface used by the
integrated component reconstruction theorem. -/
def ManuscriptNestedSignedCircuits.toJordanNestedSignedCircuits
    {h : Lattice → ℤ} {seed : Lattice} {A : ℕ} {outerSign innerSign : ℤ}
    (G : ManuscriptNestedSignedCircuits h seed A outerSign innerSign) :
    JordanNestedSignedCircuits h seed A (32 * A) outerSign innerSign where
  outer := G.outer
  inner := G.inner
  outer_ann := by
    apply List.forall_iff_forall_mem.mpr
    intro z hz
    have hz' := List.forall_iff_forall_mem.mp G.outer_ann z hz
    exact ⟨hz'.1, (show A ≤ 8 * A by omega).trans hz'.2⟩
  inner_ann := by
    apply List.forall_iff_forall_mem.mpr
    intro z hz
    have hz' := List.forall_iff_forall_mem.mp G.inner_ann z hz
    have hbox : z ∈ centeredFaceBox seed (4 * A) := hz'.1
    rw [mem_centeredFaceBox] at hbox ⊢
    exact ⟨by push_cast at *; omega, hz'.2⟩
  outer_signed := G.outer_signed
  inner_signed := G.inner_signed
  inner_inside := G.inner_inside
  nested := G.nested

/-- The exact fixed-ratio event supplies a genuine component with unequal
potentials at the prescribed inner and outer circuit faces. -/
theorem exists_componentPotential_ne_of_manuscriptNestedSignedCircuits
    {ω : Environment} (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {seed : Lattice} {A : ℕ} {outerSign innerSign : ℤ}
    (G : ManuscriptNestedSignedCircuits (normalizedHeight ω) seed A outerSign innerSign)
    (hsign : outerSign ≠ innerSign) {u v : Lattice}
    (hu : u ∈ G.outer) (hv : v ∈ G.inner) :
    ∃ i : OddFaceIndex,
      componentPotential (normalizedHeight ω) i.1 (hfinite i) v ≠
        componentPotential (normalizedHeight ω) i.1 (hfinite i) u := by
  exact exists_componentPotential_ne_of_jordanNestedSignedCircuits hfinite
    G.toJordanNestedSignedCircuits hsign hu hv

/-- Unequal values at even circuit faces have exactly two possibilities:
inner `2c` and outer zero, or inner zero and outer `2c`, where `c` is the
actual seed potential.  No normalization of `c` is discarded. -/
theorem componentPotential_ne_of_evenFaces_cases_native
    {ω : Environment} (i : OddFaceIndex) (hfinite : FiniteComponentAt i.1 ω)
    {u v : Lattice} (hu : EvenFace u) (hv : EvenFace v)
    (hne : componentPotential (normalizedHeight ω) i.1 hfinite v ≠
      componentPotential (normalizedHeight ω) i.1 hfinite u) :
    (componentPotential (normalizedHeight ω) i.1 hfinite v =
        2 * componentPotential (normalizedHeight ω) i.1 hfinite i.1 ∧
      componentPotential (normalizedHeight ω) i.1 hfinite u = 0) ∨
    (componentPotential (normalizedHeight ω) i.1 hfinite v = 0 ∧
      componentPotential (normalizedHeight ω) i.1 hfinite u =
        2 * componentPotential (normalizedHeight ω) i.1 hfinite i.1) := by
  rcases componentPotential_eq_zero_or_two_mul_seed_of_evenFace i hfinite hv with hv0 | hv2
  · rcases componentPotential_eq_zero_or_two_mul_seed_of_evenFace i hfinite hu with hu0 | hu2
    · exact (hne (hv0.trans hu0.symm)).elim
    · exact Or.inr ⟨hv0, hu2⟩
  · rcases componentPotential_eq_zero_or_two_mul_seed_of_evenFace i hfinite hu with hu0 | hu2
    · exact Or.inl ⟨hv2, hu0⟩
    · exact (hne (hv2.trans hu2.symm)).elim

/-- The two odd side cells of an even diagonal, together with all ordinary
adjacencies used by the component gradient. -/
theorem exists_oddSideCells_of_diagonalAdjacent {u z : Lattice}
    (hd : DiagonalAdjacent u z) (hu : EvenFace u) :
    ∃ q w : Lattice, OddFace q ∧ OddFace w ∧ DiagonalAdjacent q w ∧
      u + z = q + w ∧ Adjacent u q ∧ Adjacent u w ∧
      Adjacent z q ∧ Adjacent z w := by
  rw [diagonalAdjacent_iff_coords] at hd
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hz : z = u + (1, 1) := by apply Prod.ext <;> simp [h1, h2]
    subst z
    let q := u + (1, 0)
    let w := u + (0, 1)
    refine ⟨q, w, oddFace_east hu, oddFace_north hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [diagonalAdjacent_iff_coords]
      dsimp [q, w]
      omega
    · apply Prod.ext <;> dsimp [q, w] <;> abel
    · rw [adjacent_iff_coords]
      dsimp [q]
      omega
    · rw [adjacent_iff_coords]
      dsimp [w]
      omega
    · rw [adjacent_iff_coords]
      dsimp [q]
      omega
    · rw [adjacent_iff_coords]
      dsimp [w]
      omega
  · have hz : z = u + (-1, -1) := by apply Prod.ext <;> simp [h1, h2, sub_eq_add_neg]
    subst z
    let q := u + (-1, 0)
    let w := u + (0, -1)
    refine ⟨q, w, oddFace_west hu, oddFace_south hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [diagonalAdjacent_iff_coords]
      dsimp [q, w]
      omega
    · apply Prod.ext <;> dsimp [q, w] <;> abel
    · rw [adjacent_iff_coords]
      dsimp [q]
      omega
    · rw [adjacent_iff_coords]
      dsimp [w]
      omega
    · rw [adjacent_iff_coords]
      dsimp [q]
      omega
    · rw [adjacent_iff_coords]
      dsimp [w]
      omega
  · have hz : z = u + (1, -1) := by apply Prod.ext <;> simp [h1, h2, sub_eq_add_neg]
    subst z
    let q := u + (1, 0)
    let w := u + (0, -1)
    refine ⟨q, w, oddFace_east hu, oddFace_south hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [diagonalAdjacent_iff_coords]
      dsimp [q, w]
      omega
    · apply Prod.ext <;> dsimp [q, w] <;> abel
    · rw [adjacent_iff_coords]
      dsimp [q]
      omega
    · rw [adjacent_iff_coords]
      dsimp [w]
      omega
    · rw [adjacent_iff_coords]
      dsimp [q]
      omega
    · rw [adjacent_iff_coords]
      dsimp [w]
      omega
  · have hz : z = u + (-1, 1) := by apply Prod.ext <;> simp [h1, h2, sub_eq_add_neg]
    subst z
    let q := u + (-1, 0)
    let w := u + (0, 1)
    refine ⟨q, w, oddFace_west hu, oddFace_north hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [diagonalAdjacent_iff_coords]
      dsimp [q, w]
      omega
    · apply Prod.ext <;> dsimp [q, w] <;> abel
    · rw [adjacent_iff_coords]
      dsimp [q]
      omega
    · rw [adjacent_iff_coords]
      dsimp [w]
      omega
    · rw [adjacent_iff_coords]
      dsimp [q]
      omega
    · rw [adjacent_iff_coords]
      dsimp [w]
      omega

/-- Every member of a signed circuit is incident to one of its agreement
diagonals. -/
theorem exists_circuitDiagonal_of_mem {h : Lattice → ℤ} {κ : ℤ}
    {γ : List Lattice} (C : SignedAgreementCircuit h κ γ)
    {v : Lattice} (hv : v ∈ γ) :
    ∃ u z : Lattice, CircuitDiagonal h γ u z ∧ (v = u ∨ v = z) := by
  obtain ⟨u, z, hpair, hvu⟩ :=
    SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.exists_consecutivePair_of_mem_of_one_lt_length (by have := C.2.2.2; omega) hv
  have hagree_of_pair {a b : Lattice} (hp : ConsecutivePair γ a b) :
      AgreementDiagonal h a b := by
    obtain ⟨pre, post, rfl⟩ := hp
    exact (List.isChain_cons_cons.mp C.path.2.right_of_append).1
  refine ⟨u, z, ⟨?_, hpair⟩, hvu⟩
  exact hpair.elim hagree_of_pair (fun hp => agreementDiagonal_symm (hagree_of_pair hp))

/-- An odd face is never on the boundary of an actual agreement circuit. -/
theorem toReal_oddFace_not_mem_agreementCircuitPolygon_boundary
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {q : Lattice} (hq : OddFace q) :
    Pick.toReal q ∉ (agreementCircuitPolygon C).boundary := by
  intro hb
  obtain ⟨k, hk, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hb
  have ha := List.isChain_iff_getElem.mp C.path.2 k hk
  have hp : DiagonalAdjacent q (q + (1, 1)) := Or.inl rfl
  have hm : DiagonalAdjacent q (q + (-1, -1)) := Or.inr (Or.inl (by abel))
  have hmidp := even_odd_segment_intersection_eq_midpoint ha.1 ha.2.1 hp hq
    ⟨hseg, left_mem_segment ℝ _ _⟩
  have hmidm := even_odd_segment_intersection_eq_midpoint ha.1 ha.2.1 hm hq
    ⟨hseg, left_mem_segment ℝ _ _⟩
  have h := congrArg Prod.fst (hmidp.symm.trans hmidm)
  simp only [Prod.fst_add] at h
  omega

/-- Exactly one odd side cell of every circuit diagonal lies in the bounded
Jordan interior; the other is outside that interior. -/
theorem oddSideCells_jordan_separated {h : Lattice → ℤ} {κ : ℤ}
    {γ : List Lattice} (C : SignedAgreementCircuit h κ γ)
    {u z : Lattice} (hd : CircuitDiagonal h γ u z) :
    ∃ q w : Lattice, OddFace q ∧ OddFace w ∧ DiagonalAdjacent q w ∧
      u + z = q + w ∧ Adjacent u q ∧ Adjacent u w ∧
      Adjacent z q ∧ Adjacent z w ∧
      ((Pick.toReal q ∈ boundedComplementInterior (agreementCircuitPolygon C) ∧
        Pick.toReal w ∉ boundedComplementInterior (agreementCircuitPolygon C)) ∨
       (Pick.toReal w ∈ boundedComplementInterior (agreementCircuitPolygon C) ∧
        Pick.toReal q ∉ boundedComplementInterior (agreementCircuitPolygon C))) := by
  obtain ⟨q, w, hq, hw, hqw, hmid, huq, huw, hzq, hzw⟩ :=
    exists_oddSideCells_of_diagonalAdjacent hd.1.1 hd.1.2.1
  refine ⟨q, w, hq, hw, hqw, hmid, huq, huw, hzq, hzw, ?_⟩
  have hqoff := toReal_oddFace_not_mem_agreementCircuitPolygon_boundary C hq
  have hwoff := toReal_oddFace_not_mem_agreementCircuitPolygon_boundary C hw
  have hne := winding_ne_of_circuitDiagonal C hd hqw hq hmid
  obtain ⟨s, hs, hvalue⟩ := Pick.winding_mem_zero_or_witness_of_isSimple
    (agreementCircuitPolygon C) (agreementCircuitPolygon_isSimple C)
  have hqvalue := hvalue (Pick.toReal q) hqoff
  have hwvalue := hvalue (Pick.toReal w) hwoff
  by_cases hqzero : (agreementCircuitPolygon C).winding (Pick.toReal q) = 0
  · right
    have hwzero : (agreementCircuitPolygon C).winding (Pick.toReal w) ≠ 0 := by
      intro hwzero
      exact hne (hqzero.trans hwzero.symm)
    have hwInt : Pick.toReal w ∈ boundedComplementInterior (agreementCircuitPolygon C) :=
      (mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
        (agreementCircuitPolygon_isSimple C) _).mpr ⟨hwoff, hwzero⟩
    have hqNot : Pick.toReal q ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
      intro hqInt
      exact ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
        (agreementCircuitPolygon_isSimple C) _).mp hqInt).2 hqzero
    exact ⟨hwInt, hqNot⟩
  · left
    have hqInt : Pick.toReal q ∈ boundedComplementInterior (agreementCircuitPolygon C) :=
      (mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
        (agreementCircuitPolygon_isSimple C) _).mpr ⟨hqoff, hqzero⟩
    have hwzero : (agreementCircuitPolygon C).winding (Pick.toReal w) = 0 := by
      rcases hqvalue with hq0 | hqs
      · exact (hqzero hq0).elim
      · rcases hwvalue with hw0 | hws
        · exact hw0
        · exact (hne (hqs.trans hws.symm)).elim
    have hwNot : Pick.toReal w ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
      intro hwInt
      exact ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
        (agreementCircuitPolygon_isSimple C) _).mp hwInt).2 hwzero
    exact ⟨hqInt, hwNot⟩

/-- A surrounding agreement circuit traps the full native dual fill in the
same centred face box.  The proof passes through the continuum component only
to bound the *odd component*; it does not identify the native dual fill with
the continuum filled region. -/
theorem dualFill_subset_centeredFaceBox_of_enclosing_circuit_native
    {ω : Environment} {seed : Lattice} {κ : ℤ} {γ : List Lattice}
    {r R : ℕ} (C : SignedAgreementCircuit (normalizedHeight ω) κ γ)
    (hann : CircuitInAnnulus seed r R γ)
    (i : OddFaceIndex) (hi : Pick.toReal i.1 ∈
      boundedComplementInterior (agreementCircuitPolygon C))
    (hfinite : FiniteComponentAt i.1 ω) :
    dualFill (normalizedHeight ω) i.1 hfinite ⊆ centeredFaceBox seed R := by
  have hvertex (z : Lattice) (hz : z ∈ γ) :
      Pick.toReal z ∈ Metric.closedBall (Pick.toReal seed) (R : ℝ) := by
    have hbox := (List.forall_iff_forall_mem.mp hann z hz).1
    rw [mem_centeredFaceBox] at hbox
    have hx : |z.1 - seed.1| ≤ (R : ℤ) := abs_le.mpr hbox.1
    have hy : |z.2 - seed.2| ≤ (R : ℤ) := abs_le.mpr hbox.2
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff]
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
  have hboundary : (agreementCircuitPolygon C).boundary ⊆
      Metric.closedBall (Pick.toReal seed) (R : ℝ) := by
    intro p hp
    obtain ⟨k, hk, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hp
    exact (convex_closedBall _ _).segment_subset
      (hvertex _ (List.getElem_mem _)) (hvertex _ (List.getElem_mem hk)) hseg
  have hfill : filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
        (Pick.toReal i.1)) ⊆ Metric.closedBall (Pick.toReal seed) (R : ℝ) := by
    apply filledPlanarRegion_subset_closedBall
    exact (planarComponent_subset_of_surroundingAgreementCircuit C).trans
      (connectedComponentIn_subset_closedBall_of_isBounded hboundary hi.2)
  have hcomp : complementComponent (normalizedHeight ω) i.1 ⊆ centeredFaceBox seed R := by
    intro z hz
    have hzPlanar : Pick.toReal z ∈ connectedComponentIn
        (embeddedAgreementEdges (normalizedHeight ω))ᶜ (Pick.toReal i.1) :=
      toReal_mem_planarComponent_of_mem_complementComponent i.2 hz
    have hzFill : Pick.toReal z ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal i.1)) := subset_filledPlanarRegion _ hzPlanar
    have hzball := hfill hzFill
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hzball
    simp only [Pick.toReal, max_le_iff] at hzball
    change z ∈ centeredFaceBox seed R
    rw [mem_centeredFaceBox]
    have hx : |z.1 - seed.1| ≤ (R : ℤ) := by exact_mod_cast hzball.1
    have hy : |z.2 - seed.2| ≤ (R : ℤ) := by exact_mod_cast hzball.2
    exact ⟨abs_le.mp hx, abs_le.mp hy⟩
  let G : ExteriorGeometry (componentForm 1 (evenSpin (normalizedHeight ω))
      (complementComponent (normalizedHeight ω) i.1)) :=
    centeredExteriorGeometry (seed := seed) (R := R)
      (centeredContained_of_subset_centeredFaceBox hcomp)
  exact dualFill_subset_exteriorGeometry hfinite G

/-- Containment of the native dual fill in a centred radius-`R` box bounds
its manuscript radius by `1 + 2R`. -/
theorem dualRadius_le_one_add_two_mul_of_dualFill_subset_centeredFaceBox
    {ω : Environment} {seed : Lattice} {R : ℕ} (i : OddFaceIndex)
    (hfinite : FiniteComponentAt i.1 ω)
    (hfill : dualFill (normalizedHeight ω) i.1 hfinite ⊆ centeredFaceBox seed R) :
    dualRadius (normalizedHeight ω) i.1 hfinite ≤ 1 + 2 * (R : ℝ) := by
  have hplane : planeFill (normalizedHeight ω) i.1 hfinite ⊆
      Metric.closedBall (Pick.toReal seed) (R : ℝ) := by
    rintro p ⟨z, hz, rfl⟩
    have hzbox := hfill hz
    change z ∈ centeredFaceBox seed R at hzbox
    rw [mem_centeredFaceBox] at hzbox
    have hx : |z.1 - seed.1| ≤ (R : ℤ) := abs_le.mpr hzbox.1
    have hy : |z.2 - seed.2| ≤ (R : ℤ) := abs_le.mpr hzbox.2
    change Pick.toReal z ∈ Metric.closedBall (Pick.toReal seed) (R : ℝ)
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff]
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
  have hdiam := Metric.diam_le_of_subset_closedBall (Nat.cast_nonneg R) hplane
  unfold dualRadius
  linarith

/-- In the literal outer box `Q_{32A}`, the manuscript radius is at most
`128A` for every positive `A`. -/
theorem dualRadius_le_128_mul_of_mem_outerBox
    {ω : Environment} {seed : Lattice} {A : ℕ} (i : OddFaceIndex)
    (hfinite : FiniteComponentAt i.1 ω)
    (hfill : dualFill (normalizedHeight ω) i.1 hfinite ⊆ centeredFaceBox seed (32 * A))
    (hA : 1 ≤ A) :
    dualRadius (normalizedHeight ω) i.1 hfinite ≤ 128 * (A : ℝ) := by
  have hr := dualRadius_le_one_add_two_mul_of_dualFill_subset_centeredFaceBox i hfinite hfill
  have hAreal : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  push_cast at hr
  linarith

/-- An exhaustive planar external cycle, with its exact dual-edge and signed
circuit certificates retained as data. -/
structure NativeExteriorEnclosure {h : Lattice → ℤ} (C : BoundedOddComponent h) where
  root : Lattice
  walk : (dualBoundaryGraph C.1).Walk root root
  isCycle : walk.IsCycle
  externalEdges : ∀ {u z : Lattice}, s(u, z) ∈ walk.edges ↔
    (u, z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))
  signedCircuit : SignedAgreementCircuit h (C.potential C.representative) walk.support

/-- Every bounded actual component has the exhaustive exterior enclosure used
by the native Jordan-interior theorems. -/
theorem nonempty_nativeExteriorEnclosure {h : Lattice → ℤ}
    (C : BoundedOddComponent h) : Nonempty (NativeExteriorEnclosure C) := by
  obtain ⟨S, _hw, he⟩ := exists_planarExternalInterfaceSeed_boundedOddComponent C
  obtain ⟨p, hp, hexternal, cc⟩ :=
    PlanarExternalNoncrossing.exists_ordered_planarExternalBoundary C S he
  exact ⟨NativeExteriorEnclosure.mk S.u p hp hexternal cc⟩

/-- Component vertices lie on the bounded Jordan side of every retained
exhaustive exterior enclosure. -/
theorem NativeExteriorEnclosure.mem_interior_of_mem_component {h : Lattice → ℤ}
    {C : BoundedOddComponent h} (E : NativeExteriorEnclosure C)
    {v : Lattice} (hv : v ∈ C.1) :
    Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon E.signedCircuit) :=
  PlanarExternalEnclosure.mem_interior_of_mem_component C E.isCycle E.externalEdges E.signedCircuit hv

/-- Every nonzero native potential is on the bounded Jordan side of the
retained exhaustive exterior enclosure. -/
theorem NativeExteriorEnclosure.mem_interior_of_potential_ne_zero {h : Lattice → ℤ}
    {C : BoundedOddComponent h} (E : NativeExteriorEnclosure C)
    {v : Lattice} (hv : C.potential v ≠ 0) :
    Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon E.signedCircuit) :=
  PlanarExternalEnclosure.mem_interior_of_componentPotential_ne_zero
    C E.isCycle E.externalEdges E.signedCircuit hv

/-- The native potential vanishes on the retained exterior circuit itself. -/
theorem NativeExteriorEnclosure.potential_eq_zero_of_mem_walk_support {h : Lattice → ℤ}
    {C : BoundedOddComponent h} (E : NativeExteriorEnclosure C)
    {v : Lattice} (hv : v ∈ E.walk.support) : C.potential v = 0 :=
  PlanarExternalEnclosure.componentPotential_eq_zero_of_mem_support
    C E.isCycle E.signedCircuit hv

end

end SquareIce.Analysis.O2NativeCelwideTwoCircuit
