import SquareIce.TorusLimit.AgreementPlanarGeometry
import SquareIce.Components.Bands.AlmostEverywhereActualBand

/-! # Almost-sure finiteness of the odd components on the arrow marginal -/

open Set MeasureTheory

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

/-- A prescribed finite component is an exact measurable event. Agreement of
the heights on one box fixes the entire component at its seed. -/
theorem measurableSet_complementComponent_eq_finite
    (seed : Lattice) {C : Set Lattice} (hC : C.Finite) :
    MeasurableSet {ω : Environment | complementComponent (normalizedHeight ω) seed = C} := by
  apply measurableSet_of_heightLocallyPersistent
  intro ω heq
  have hfin : (complementComponent (normalizedHeight ω) seed).Finite := by rwa [heq]
  let R := finiteCoordinateBound hfin
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hcomp := complementComponent_eq_of_agree_on_box hfin
    (fun z hz => (hη z hz).symm) (containedInBox_finiteCoordinateBound hfin)
  exact hcomp.trans heq

/-- Apply the boundedness theorem for the unpinned height on the exact arrow
marginal. The hypotheses include the height representation and arrow marginal
as in DKKLM Lemma 18.7(iii), and the bounded planar components as in
Theorem 17.1(i) at square ice. -/
theorem ae_finiteComponentAt_of_unpinned_agreementComponents
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (hb : ∀ᵐ s ∂μ, ∀ seed, OddFace seed →
      Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (height s))ᶜ (Pick.toReal seed)))
    (seed : Lattice) (hseed : OddFace seed) :
    ∀ᵐ ω ∂π, FiniteComponentAt seed ω := by
  rw [← hπ, ae_map_iff harrows (measurableSet_finiteComponentAt seed)]
  filter_upwards [hheight, hb] with s hs hbs
  unfold FiniteComponentAt
  rw [complementComponent_normalizedHeight_eq_of_heightRep hs.1 hs.2]
  exact finite_complementComponent_of_isBounded_planar hseed (hbs seed hseed)

/-- The finiteness statement holds for all odd faces on a single event of
probability one. -/
theorem ae_allOddFacesFinite_of_unpinned_agreementComponents
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (hb : ∀ᵐ s ∂μ, ∀ seed, OddFace seed →
      Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (height s))ᶜ (Pick.toReal seed))) :
    ∀ᵐ ω ∂π, ∀ seed : {x : Lattice // OddFace x}, FiniteComponentAt seed.1 ω :=
  ae_all_iff.mpr (fun seed =>
    ae_finiteComponentAt_of_unpinned_agreementComponents harrows hπ height hheight hb
      seed.1 seed.2)

end SquareIce.TorusLimit
