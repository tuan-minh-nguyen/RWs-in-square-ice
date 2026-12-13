import SquareIce.DKKLM.Plane.OddBranches
import SquareIce.TorusLimit.RectangularLimitColoringParityInvariant
import SquareIce.TorusLimit.PlanarExteriorSeedIdentification
import SquareIce.TorusLimit.OddFaceInPlanarComponent
import SquareIce.Components.Geometry.BoxedComponentFlip
import SquareIce.Components.Signs.FullPlaneCoherentSignLaw
import SquareIce.Components.Signs.NativeJointComponentDLR

set_option autoImplicit false

/-!
# Almost-sure boundedness of the square-ice agreement complement

We use the finite-energy estimate for the DKKLM even spins at weight one
(arXiv:2603.06268) and the uniqueness of the stationary
maximal-entropy proper three-colouring cited by Ray and Spinka
(arXiv:2004.00028). A finite checkerboard change and the stationary
separator count bound the number of infinite odd components by two.
The colour-rotation argument rules out one and two infinite components.
-/

open scoped ProbabilityTheory
open Filter MeasureTheory Set Topology Classical
open SquareIce InfiniteVolume ComponentBandBridge

namespace SquareIce.TorusLimit

open M7 Entropy DKKLMAuxiliary.PlaneExterior.Client

/-- Every odd-face component of the square-ice arrow limit is finite almost
surely, on a single event for all odd faces. -/
theorem ae_allOddComponentsFinite_of_rectangularTorusLimit
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∀ᵐ ω ∂(H.law : Measure Environment), ∀ v : {z : Lattice // OddFace z},
      FiniteComponentAt v.1 ω := by
  apply ae_allOddComponents_finite_of_atMostTwo_of_colorRotation H.law
    (ae_atMostTwoInfiniteOddComponents H U)
  intro t
  have he := ae_mem_iff_colorTranslation_one_of_rectangularLimit H U
    (measurableSet_infiniteOddColorEvent t)
    (fun _ hz => nativeColorTranslate_preimage_infiniteOddColorEvent hz t)
  filter_upwards [he] with c hc
  have hc' : c ∈ infiniteOddColorEvent t ↔
      c ∈ colorTranslation 1 ⁻¹' infiniteOddColorEvent t := hc
  rw [colorTranslation_preimage_infiniteOddColorEvent] at hc'
  exact hc'.symm

/-- Boundedness of every planar component in Proposition 3.1 at the
unrestricted square-ice rectangular limit. -/
theorem ae_allPlanarComponents_bounded_of_rectangularTorusLimit
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∀ᵐ ω ∂(H.law : Measure Environment),
      ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
        Bornology.IsBounded (connectedComponentIn
          (embeddedAgreementEdges (normalizedHeight ω))ᶜ p) := by
  filter_upwards [ae_allOddComponentsFinite_of_rectangularTorusLimit H U] with ω hω p hp
  exact isBounded_planarComponent_of_allOddFaces
    (fun v hv => isBounded_planarComponent_of_finite_complementComponent
      (normalizedHeight ω) hv (hω ⟨v, hv⟩)) hp

open Components CompatibleO1 CompatibleO1.NativeBoundedComponentDLR
open CompatibleO1.NativeJointComponentDLR CompatibleO1.FullPlaneSignLaw
open ComponentConditionalOrthogonality

/-- Proposition 3.1. Every planar complementary component is bounded almost
surely. Conditional on the even spins, the signs of distinct components
have the joint fair law, tested against every even-spin event. -/
theorem paperComponentSigns
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    (∀ᵐ ω ∂(H.law : Measure Environment),
      (∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
        Bornology.IsBounded (connectedComponentIn
          (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) ∧
      ∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
    (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
      MeasurableSet[selectedGeometrySigma] B →
      (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂(H.law : Measure Environment)) =
        ∫ ω in B, markSignFairAverage σ ω ∂(H.law : Measure Environment)) := by
  constructor
  · filter_upwards [ae_allPlanarComponents_bounded_of_rectangularTorusLimit H U,
      ae_allOddComponentsFinite_of_rectangularTorusLimit H U] with ω hb hf
    exact ⟨hb, fun _ i _ => hf i⟩
  · intro s σ B hB
    let D := stationaryModelOfCluster H.law id
      (by simpa only [Function.comp_id] using H.torus_tendsto)
    have hflip (i : OddFaceIndex) :
        MeasurePreserving (boundedComponentFlip i.1 i.2) D.π D.π := by
      exact measurePreserving_componentFlip_of_evenTorusLimit H.evenTorus_tendsto i.1 i.2
    exact integral_markedSignEvent_eq_fair (coherentE3Input_of_all_native_flips D hflip) σ B hB

end SquareIce.TorusLimit
