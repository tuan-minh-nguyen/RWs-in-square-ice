import SquareIce.TorusLimit.PlanarComponentRadius
import SquareIce.TorusLimit.PlanarExternalBoundary
import SquareIce.Components.FiniteParentExternalBoundary

/-! # Finite-record determination of a certified planar external boundary

A surrounding signed agreement circuit supplies a finite enclosing ball. If two
heights agree on the next centered face box, their embedded agreement graphs
agree on that ball and hence their actual planar components and literal
external edge sets agree. This yields arrow-cylinder measurability of the exact
external-boundary certificate without a selected-field, probability-law, or
independence assumption.

The certificate does not claim that every dual-interface cycle is external;
its exact external edge set remains explicit. -/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Metric
namespace SquareIce.TorusLimit
open InfiniteVolume Components

/-- A diagonal segment meeting the radius-`R` sup-norm ball has both endpoints
in the radius-`R + 1` centered face box. -/
lemma mem_centeredFaceBox_add_one_of_mem_segment_closedBall
    {seed u z : Lattice} {R : ℕ} (hd : DiagonalAdjacent u z) {p : ℝ × ℝ}
    (hseg : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z))
    (hp : p ∈ closedBall (Pick.toReal seed) (R : ℝ)) :
    u ∈ centeredFaceBox seed (R + 1) ∧ z ∈ centeredFaceBox seed (R + 1) := by
  rw [segment_eq_image] at hseg
  obtain ⟨t, ht, heq⟩ := hseg
  have heqx := congrArg Prod.fst heq
  have heqy := congrArg Prod.snd heq
  simp only [Pick.toReal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at heqx heqy
  have hp' : |p.1 - (seed.1 : ℝ)| ≤ (R : ℝ) ∧
      |p.2 - (seed.2 : ℝ)| ≤ (R : ℝ) := by
    simpa only [mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal,
      max_le_iff] using hp
  have hpx := abs_le.mp hp'.1
  have hpy := abs_le.mp hp'.2
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have bound (a s : ℤ) (ha : |(a : ℝ) - (s : ℝ)| ≤ (R : ℝ) + 1) :
      -((R + 1 : ℕ) : ℤ) ≤ a - s ∧ a - s ≤ ((R + 1 : ℕ) : ℤ) := by
    have ha' : |a - s| ≤ ((R + 1 : ℕ) : ℤ) := by
      exact_mod_cast ha
    exact abs_le.mp ha'
  rw [diagonalAdjacent_iff_coords] at hd
  rcases hd with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  all_goals
    have hxR := congrArg (fun n : ℤ => (n : ℝ)) hx
    have hyR := congrArg (fun n : ℤ => (n : ℝ)) hy
    norm_num only [Int.cast_add, Int.cast_sub, Int.cast_one] at hxR hyR
    have hux : |(u.1 : ℝ) - (seed.1 : ℝ)| ≤ (R : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hzx : |(z.1 : ℝ) - (seed.1 : ℝ)| ≤ (R : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have huy : |(u.2 : ℝ) - (seed.2 : ℝ)| ≤ (R : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hzy : |(z.2 : ℝ) - (seed.2 : ℝ)| ≤ (R : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    exact ⟨mem_centeredFaceBox.mpr ⟨bound _ _ hux, bound _ _ huy⟩,
      mem_centeredFaceBox.mpr ⟨bound _ _ hzx, bound _ _ hzy⟩⟩

/-- Agreement of two heights on the radius-`R + 1` face box determines the
embedded agreement graph on the radius-`R` continuum ball. -/
lemma embeddedAgreementEdges_iff_of_agree_on_centeredFaceBox
    {h g : Lattice → ℤ} {seed : Lattice} {R : ℕ}
    (hfg : ∀ z ∈ centeredFaceBox seed (R + 1), h z = g z)
    {p : ℝ × ℝ} (hp : p ∈ closedBall (Pick.toReal seed) (R : ℝ)) :
    p ∈ embeddedAgreementEdges h ↔ p ∈ embeddedAgreementEdges g := by
  have hagree {u z : Lattice} (hu : u ∈ centeredFaceBox seed (R + 1))
      (hz : z ∈ centeredFaceBox seed (R + 1)) :
      AgreementDiagonal h u z ↔ AgreementDiagonal g u z := by
    simp only [AgreementDiagonal, evenSpin, hfg u hu, hfg z hz]
  constructor
  · rintro ⟨u, z, ha, hseg⟩
    have hb := mem_centeredFaceBox_add_one_of_mem_segment_closedBall ha.1 hseg hp
    exact ⟨u, z, (hagree hb.1 hb.2).mp ha, hseg⟩
  · rintro ⟨u, z, ha, hseg⟩
    have hb := mem_centeredFaceBox_add_one_of_mem_segment_closedBall ha.1 hseg hp
    exact ⟨u, z, (hagree hb.1 hb.2).mpr ha, hseg⟩

/-- A fixed surrounding circuit and one finite box of height values determine
the exact planar component, not merely a radius bound. -/
lemma planarComponent_eq_of_signedCircuit_of_agree_on_centeredFaceBox
    {h g : Lattice → ℤ} {seed : Lattice} (hs : OddFace seed) {κ : ℤ}
    {γ : List Lattice} {r R : ℕ}
    (Ch : SignedAgreementCircuit h κ γ) (Cg : SignedAgreementCircuit g κ γ)
    (hann : CircuitInAnnulus seed r R γ)
    (hin : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon Ch))
    (hfg : ∀ z ∈ centeredFaceBox seed (R + 1), h z = g z) :
    connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) =
      connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal seed) := by
  have hing : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon Cg) := hin
  have hfillh := filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit
    Ch hann hin
  have hfillg := filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit
    Cg hann hing
  have hsubh : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ⊆
      closedBall (Pick.toReal seed) (R : ℝ) :=
    (subset_filledPlanarRegion _).trans hfillh
  have hsubg : connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal seed) ⊆
      closedBall (Pick.toReal seed) (R : ℝ) :=
    (subset_filledPlanarRegion _).trans hfillg
  have hph : Pick.toReal seed ∈
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) :=
    toReal_mem_planarComponent_of_mem_complementComponent hs
      (seed_mem_complementComponent h seed)
  have hpg : Pick.toReal seed ∈
      connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal seed) :=
    toReal_mem_planarComponent_of_mem_complementComponent hs
      (seed_mem_complementComponent g seed)
  apply le_antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn hph
    intro z hz
    have hn := connectedComponentIn_subset _ _ hz
    exact fun he => hn ((embeddedAgreementEdges_iff_of_agree_on_centeredFaceBox
      hfg (hsubh hz)).mpr he)
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn hpg
    intro z hz
    have hn := connectedComponentIn_subset _ _ hz
    exact fun he => hn ((embeddedAgreementEdges_iff_of_agree_on_centeredFaceBox
      hfg (hsubg hz)).mp he)


/-- The same finite record determines the literal external agreement-edge set.
Both orientations are retained, exactly as in the original definition. -/
lemma planarExternalBoundaryEdges_eq_of_signedCircuit_of_agree_on_centeredFaceBox
    {h g : Lattice → ℤ} {seed : Lattice} (hs : OddFace seed) {κ : ℤ}
    {γ : List Lattice} {r R : ℕ}
    (Ch : SignedAgreementCircuit h κ γ) (Cg : SignedAgreementCircuit g κ γ)
    (hann : CircuitInAnnulus seed r R γ)
    (hin : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon Ch))
    (hfg : ∀ z ∈ centeredFaceBox seed (R + 1), h z = g z) :
    planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) =
      planarExternalBoundaryEdges g
        (connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal seed)) := by
  have hcomp := planarComponent_eq_of_signedCircuit_of_agree_on_centeredFaceBox
    hs Ch Cg hann hin hfg
  have hing : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon Cg) := hin
  have hfillh := filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit
    Ch hann hin
  have hfillg := filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit
    Cg hann hing
  have hclosedh : closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal seed)) ⊆ closedBall (Pick.toReal seed) (R : ℝ) :=
    closure_minimal ((subset_filledPlanarRegion _).trans hfillh) isClosed_closedBall
  have hclosedg : closure (connectedComponentIn (embeddedAgreementEdges g)ᶜ
      (Pick.toReal seed)) ⊆ closedBall (Pick.toReal seed) (R : ℝ) :=
    closure_minimal ((subset_filledPlanarRegion _).trans hfillg) isClosed_closedBall
  have hagree {u z : Lattice} (hu : u ∈ centeredFaceBox seed (R + 1))
      (hz : z ∈ centeredFaceBox seed (R + 1)) :
      AgreementDiagonal h u z ↔ AgreementDiagonal g u z := by
    simp only [AgreementDiagonal, evenSpin, hfg u hu, hfg z hz]
  ext e
  constructor
  · intro he
    have huBall : Pick.toReal e.1 ∈ closedBall (Pick.toReal seed) (R : ℝ) :=
      hclosedh (he.2 (left_mem_segment ℝ _ _)).1
    have hb := mem_centeredFaceBox_add_one_of_mem_segment_closedBall he.1.1
      (left_mem_segment ℝ (Pick.toReal e.1) (Pick.toReal e.2)) huBall
    refine ⟨(hagree hb.1 hb.2).mp he.1, ?_⟩
    rw [← hcomp]
    exact he.2
  · intro he
    have huBall : Pick.toReal e.1 ∈ closedBall (Pick.toReal seed) (R : ℝ) :=
      hclosedg (he.2 (left_mem_segment ℝ _ _)).1
    have hb := mem_centeredFaceBox_add_one_of_mem_segment_closedBall he.1.1
      (left_mem_segment ℝ (Pick.toReal e.1) (Pick.toReal e.2)) huBall
    refine ⟨(hagree hb.1 hb.2).mpr he.1, ?_⟩
    rw [hcomp]
    exact he.2

/-- A surrounding signed circuit together with the exact external edge set.
This is the event whose finite-cylinder measurability is proved below. -/
def CertifiedPlanarExternalBoundary (h : Lattice → ℤ) (seed : Lattice)
    (κ : ℤ) (γ : List Lattice) (r R : ℕ) (E : Set (Lattice × Lattice)) : Prop :=
  ∃ C : SignedAgreementCircuit h κ γ,
    CircuitInAnnulus seed r R γ ∧
    Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C) ∧
    planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) = E

open ComponentBandBridge

/-- A certified exact external edge set persists on one finite normalized-height
cylinder. The record contains both the circuit-persistence vertices and the
larger box needed to exclude every additional external edge. -/
theorem heightLocallyPersistent_certifiedPlanarExternalBoundary
    (seed : Lattice) (hs : OddFace seed) (κ : ℤ) (γ : List Lattice)
    (r R : ℕ) (E : Set (Lattice × Lattice)) :
    HeightLocallyPersistent (fun ω => CertifiedPlanarExternalBoundary
      (normalizedHeight ω) seed κ γ r R E) := by
  intro ω ⟨C, hann, hin, hext⟩
  obtain ⟨s, hsC⟩ := FiniteParentExternalBoundary.heightLocallyPersistent_fixedAgreementCircuit
    κ γ ω C
  refine ⟨s ∪ centeredFaceBox seed (R + 1), fun η hη => ?_⟩
  have Cη : SignedAgreementCircuit (normalizedHeight η) κ γ :=
    hsC η (fun z hz => hη z (Finset.mem_union_left _ hz))
  have hfg : ∀ z ∈ centeredFaceBox seed (R + 1),
      normalizedHeight ω z = normalizedHeight η z :=
    fun z hz => (hη z (Finset.mem_union_right _ hz)).symm
  refine ⟨Cη, hann, hin, ?_⟩
  exact (planarExternalBoundaryEdges_eq_of_signedCircuit_of_agree_on_centeredFaceBox
    hs C Cη hann hin hfg).symm.trans hext

/-- The exact certified planar external-boundary event is arrow-cylinder
measurable, with no selected-field or probability-law hypothesis. -/
theorem measurableSet_certifiedPlanarExternalBoundary
    (seed : Lattice) (hs : OddFace seed) (κ : ℤ) (γ : List Lattice)
    (r R : ℕ) (E : Set (Lattice × Lattice)) :
    MeasurableSet {ω : Environment | CertifiedPlanarExternalBoundary
      (normalizedHeight ω) seed κ γ r R E} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_certifiedPlanarExternalBoundary seed hs κ γ r R E)

end SquareIce.TorusLimit
