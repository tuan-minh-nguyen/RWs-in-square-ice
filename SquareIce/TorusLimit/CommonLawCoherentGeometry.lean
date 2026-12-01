import SquareIce.Components.BoxedComponentFlip
import SquareIce.Components.NativeJointComponentDLR
import SquareIce.Components.FullPlaneCoherentSignLaw
import SquareIce.Components.CompatibleSquareIceUnsignedCovariance
import SquareIce.TorusLimit.PlanarComponentRadius

/-!
# Coherent native geometry and signs on the common full-plane limit

The raw even-torus limit supplies every native bounded-component flip.  A
single alternating-circuit tail on the same arrow marginal supplies bounded
planar components and the finiteness field used by every saturated dyadic
band below.  The resulting common AE event also carries the exact one-copy
height reconstruction and masked band-gradient identities.  Native flip
invariance then gives the coherent physical-component sign law and the
complete unsigned dyadic covariance formula on this same model.

The raw rectangular limit and the circuit tail remain explicit hypotheses.
No conditional independence of geometries, positive conditioning mass, or
full E4/E5 nesting interface is asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open UnsignedCovariance
open SquareIce.TorusLimit SquareIce.EnvironmentCompact

noncomputable section

private lemma allOddFinite_of_planarBounded {ω : Environment}
    (hω : ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
      Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) :
    ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω := by
  intro i
  apply finite_complementComponent_of_isBounded_planar i.2
  apply hω
  exact connectedComponentIn_subset _ _
    (toReal_mem_planarComponent_of_mem_complementComponent i.2
      (seed_mem_complementComponent _ _))

private lemma finiteField_of_planarBounded {π : Measure Environment}
    (h : ∀ᵐ ω ∂π, ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
      Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) :
    ∀ i : OddFaceIndex, ∀ᵐ ω ∂π, FiniteComponentAt i.1 ω := by
  intro i
  filter_upwards [h] with ω hω
  exact allOddFinite_of_planarBounded hω i

/-- One intended arrow law simultaneously carries native DLR flips, coherent
physical-component signs, bounded planar components, saturated one-copy band
geometry, and exact unsigned dyadic covariances.  The finiteness field in the
existential is a proof field, not an additional measure or geometric choice;
every band-dependent clause uses that same field. -/
theorem commonLimit_nativeDLR_coherentE3_planar_oneCopy_unsignedCovariance
    (E : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E.law))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = E.model.π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ v : Lattice, OddFace v → ∀ R : ℕ, 8 ≤ R →
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) v 4 R)} ≤
        ENNReal.ofReal ((4 / (R : ℝ)) ^ β)) :
    (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
    CoherentE3Input E.model ∧
    ∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      (∀ᵐ ω ∂E.model.π,
        (∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
          Bornology.IsBounded
            (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p)) ∧
        (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
        (∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
        (∀ {u v : Lattice} (p : ComponentFacePath u v),
          ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
            globalNormalizedPathSum ω p) ∧
        (∀ (n : ℕ) {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u),
          globalNormalizedBandGradient (AEActualBandData.dyadicBand E.model hfinite n)
              u v ω =
            if (AEActualBandData.dyadicBand E.model hfinite n).IsActiveAt
              ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
              ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0)) ∧
      (∀ (m n : ℕ) (x y : Lattice),
        (∫ ω, AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite m) x ω *
          AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite n) y ω ∂E.model.π) =
        ∫ ω, originalUnsignedCrossKernel E.model hfinite m n x y ω ∂E.model.π) ∧
      (∀ {m n : ℕ}, m ≠ n → ∀ x y : Lattice,
        (∫ ω, AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite m) x ω *
          AEActualBandData.normalizedValue
            (AEActualBandData.dyadicBand E.model hfinite n) y ω ∂E.model.π) = 0) ∧
      (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
        MeasurableSet[selectedGeometrySigma] B →
        (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
          ∫ ω in B, markSignFairAverage σ ω ∂E.model.π) := by
  have hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π := by
    intro i
    unfold boundedComponentFlip FiniteComponentAt
    simpa only [E1.BalancedPlaneLimit.model_pi] using
      (SquareIce.Components.measurePreserving_componentFlip_of_evenTorusLimit
        hraw i.1 i.2)
  have hE3 : CoherentE3Input E.model :=
    coherentE3Input_of_all_native_flips E.model hflip
  have hplanar : ∀ᵐ ω ∂E.model.π,
      ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
        Bornology.IsBounded
          (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p) :=
    ae_allPlanarComponents_bounded_of_circuit_tail
      harrows hπ height hheight hβ htail
  let hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω :=
    finiteField_of_planarBounded hplanar
  refine ⟨hflip, hE3, hfinite, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hplanar] with ω hω
    have hall : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
      allOddFinite_of_planarBounded hω
    refine ⟨hω, hall, fun _s i _hi => hall i, ?_, ?_⟩
    · intro u v p
      exact height_sub_eq_globalNormalizedPathSum hall p
    · intro n u v huv hu
      exact globalNormalizedBandGradient_eq_masked_height
        (AEActualBandData.dyadicBand E.model hfinite n)
        (AEActualBandData.saturated_isSeedSaturated E.model (dyadicScale n) hfinite)
        huv hu (hall ⟨v, oddFace_of_even_adjacent huv hu⟩)
  · intro m n x y
    exact integral_originalCrossMoment_eq_unsignedCrossKernel hE3 hfinite m n x y
  · intro m n hmn x y
    exact integral_originalCrossMoment_of_ne_of_unsignedKernel hE3 hfinite hmn x y
  · intro s σ B hB
    exact integral_markedSignEvent_eq_fair hE3 σ B hB

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry

#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry.commonLimit_nativeDLR_coherentE3_planar_oneCopy_unsignedCovariance

#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry.commonLimit_nativeDLR_coherentE3_planar_oneCopy_unsignedCovariance
