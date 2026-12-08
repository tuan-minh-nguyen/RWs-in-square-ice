import SquareIce.TorusLimit.PlanarLocality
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
  exact planarComponent_eq_of_agree_on_closedBall hs hsubh hsubg hfg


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
