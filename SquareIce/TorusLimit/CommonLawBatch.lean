import SquareIce.Components.BoxedComponentFlip
import SquareIce.Components.NativeJointComponentDLR
import SquareIce.Components.FullPlaneCoherentSignLaw
import SquareIce.TorusLimit.BalancedPlaneE1
import SquareIce.TorusLimit.CommonLimitConstruction
import SquareIce.TorusLimit.UnpinnedComponentFiniteness
import SquareIce.TorusLimit.PlanarComponentRadius
import SquareIce.TorusLimit.PlanarExternalBoundary

/-! O1 common-law batch, promoted after independent source and axiom checks.

The common-law sign theorem uses native flip invariance, rather than assuming
CoherentE3Input. Finiteness uses the cited unpinned boundedness theorem on the
same arrow marginal. Local planar reconstruction retains the exact equality
of the agreement graph on an enclosing region as a premise.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open SquareIce.TorusLimit SquareIce.EnvironmentCompact

noncomputable section

/-- The bounded flip used by the joint sign theorem is the actual limit flip. -/
theorem measurePreserving_nativeFlip_of_commonLimit
    (E : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E.law))
    (i : OddFaceIndex) :
    MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π := by
  unfold boundedComponentFlip FiniteComponentAt
  simpa only [E1.BalancedPlaneLimit.model_pi] using
    (SquareIce.Components.measurePreserving_componentFlip_of_evenTorusLimit
      hraw i.1 i.2)

/-- The repaired conditional sign law on the common limiting model. -/
theorem coherentE3_of_commonLimit
    (E : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E.law)) :
    CoherentE3Input E.model :=
  coherentE3Input_of_all_native_flips E.model
    (measurePreserving_nativeFlip_of_commonLimit E hraw)

/-- The exact marked sign probability tested on every selected-field event. -/
theorem integral_markedSignEvent_of_commonLimit
    (E : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E.law))
    {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment)
    (hB : MeasurableSet[selectedGeometrySigma] B) :
    (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
      ∫ ω in B, markSignFairAverage σ ω ∂E.model.π :=
  integral_markedSignEvent_eq_fair (coherentE3_of_commonLimit E hraw) σ B hB

/-- No separate crossing-count interface is needed for the joint sign law and
simultaneous finiteness. The unpinned boundedness and exact marginal remain
the cited hypotheses of DKKLM Theorem 17.1(i) and Lemma 18.7(iii). -/
theorem simultaneous_markedSignLaw_of_commonLimit
    (E : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E.law))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = E.model.π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (hb : ∀ᵐ s ∂μ, ∀ seed, OddFace seed →
      Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (height s))ᶜ (Pick.toReal seed))) :
    (∀ᵐ ω ∂E.model.π, (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
      ∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
    (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
      MeasurableSet[selectedGeometrySigma] B →
      (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
        ∫ ω in B, markSignFairAverage σ ω ∂E.model.π) := by
  constructor
  · filter_upwards [ae_allOddFacesFinite_of_unpinned_agreementComponents
        harrows hπ height hheight hb] with ω hω
    exact ⟨hω, fun _s i _hi => hω i⟩
  · intro s σ B hB
    exact integral_markedSignEvent_of_commonLimit E hraw σ B hB

/-- One E1 model simultaneously carries every native bounded-component DLR
flip, the repaired coherent E3 interface, the common countable intersection of
finite-component events, and every finite marked sign-vector law. The native
flip is the identity on an infinite component, so no finite-component
substitute is used on that branch. -/
theorem simultaneous_nativeE1_DLR_coherentE3_of_commonLimit
    (E : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E.law))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = E.model.π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (hb : ∀ᵐ s ∂μ, ∀ seed, OddFace seed →
      Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (height s))ᶜ (Pick.toReal seed))) :
    (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
      CoherentE3Input E.model ∧
      (∀ᵐ ω ∂E.model.π, (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
        ∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
      (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
        MeasurableSet[selectedGeometrySigma] B →
        (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
          ∫ ω in B, markSignFairAverage σ ω ∂E.model.π) := by
  have hflip := measurePreserving_nativeFlip_of_commonLimit E hraw
  have hE3 := coherentE3Input_of_all_native_flips E.model hflip
  obtain ⟨hfinite, hsign⟩ := simultaneous_markedSignLaw_of_commonLimit
    E hraw harrows hπ height hheight hb
  exact ⟨hflip, hE3, hfinite, hsign⟩

/-- Exact probability on any selected event on which the compatible partition
has a fixed number of components. This does not assert positivity of B. -/
theorem integral_markedSignEvent_fixedStratum
    (E : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E.law))
    {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment)
    (hB : MeasurableSet[selectedGeometrySigma] B) (n : ℕ)
    (hstratum : ∀ᵐ ω ∂E.model.π.restrict B, FairStratum σ n ω) :
    (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
      ∫ _ω in B, (2 ^ n : ℝ)⁻¹ ∂E.model.π := by
  rw [integral_markedSignEvent_of_commonLimit E hraw σ B hB]
  apply integral_congr_ae
  filter_upwards [hstratum] with ω hω
  obtain ⟨hg, hc, hn⟩ := hω
  simp only [markSignFairAverage, dif_pos hg, if_pos hc, hn]

/-- The geometry is unchanged by any change of the opposite spins with
the selected field fixed. -/
theorem agreementDiagonal_iff_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (u v : Lattice) :
    AgreementDiagonal (normalizedHeight ω) u v ↔
      AgreementDiagonal (normalizedHeight η) u v := by
  constructor
  · rintro ⟨hd, hu, he⟩
    refine ⟨hd, hu, ?_⟩
    rw [← evenSpin_eq_of_selectedField_eq hgeom hu,
      ← evenSpin_eq_of_selectedField_eq hgeom (evenFace_of_diagonal hd hu)]
    exact he
  · rintro ⟨hd, hu, he⟩
    refine ⟨hd, hu, ?_⟩
    rw [evenSpin_eq_of_selectedField_eq hgeom hu,
      evenSpin_eq_of_selectedField_eq hgeom (evenFace_of_diagonal hd hu)]
    exact he

/-- Equality of the selected field determines the whole embedded agreement graph. -/
theorem embeddedAgreementEdges_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) :
    embeddedAgreementEdges (normalizedHeight ω) =
      embeddedAgreementEdges (normalizedHeight η) := by
  ext p
  constructor
  · rintro ⟨u, v, he, hp⟩
    exact ⟨u, v, (agreementDiagonal_iff_of_selectedField_eq hgeom u v).mp he, hp⟩
  · rintro ⟨u, v, he, hp⟩
    exact ⟨u, v, (agreementDiagonal_iff_of_selectedField_eq hgeom u v).mpr he, hp⟩

/-- The actual planar radius event is invariant under all native sign choices
on a fixed selected field. This is a pointwise statement, not a
measurability assertion. -/
theorem planarRadiusGt_iff_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (v : Lattice) (L : ℝ) :
    PlanarComponentRadiusGt (normalizedHeight ω) v L ↔
      PlanarComponentRadiusGt (normalizedHeight η) v L := by
  unfold PlanarComponentRadiusGt
  rw [embeddedAgreementEdges_eq_of_selectedField_eq hgeom]

/-- The exact external edge set is fixed on each selected-field fibre. -/
theorem planarExternalBoundaryEdges_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (p : ℝ × ℝ) :
    planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p) =
      planarExternalBoundaryEdges (normalizedHeight η)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight η))ᶜ p) := by
  rw [embeddedAgreementEdges_eq_of_selectedField_eq hgeom]
  ext e
  simp only [planarExternalBoundaryEdges, Set.mem_ofPred_eq]
  rw [agreementDiagonal_iff_of_selectedField_eq hgeom]

end
end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch

namespace SquareIce.TorusLimit.O1PlanarBatch

open InfiniteVolume

/-- The fill contains the closure, not only the open component. -/
theorem closure_subset_fill (C : Set (ℝ × ℝ)) :
    closure C ⊆ filledPlanarRegion C := by
  intro p hp
  change Bornology.IsBounded (connectedComponentIn (closure C)ᶜ p)
  rw [connectedComponentIn_eq_empty (by
    simpa only [mem_compl_iff, not_not] using hp)]
  exact Bornology.isBounded_empty

/-- Every actual external agreement segment lies in the filled region. -/
theorem externalEdge_subset_fill {h : Lattice → ℤ} {C : Set (ℝ × ℝ)}
    {e : Lattice × Lattice} (he : e ∈ planarExternalBoundaryEdges h C) :
    segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) ⊆ filledPlanarRegion C :=
  fun _ hp => closure_subset_fill C (he.2 hp).1

/-- A connected component enclosed in a common observation region is
independent of the agreement edges outside that region. -/
theorem planarComponent_eq_of_local_agreement
    {h g : Lattice → ℤ} {p : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hh : p ∈ (embeddedAgreementEdges h)ᶜ)
    (hg : p ∈ (embeddedAgreementEdges g)ᶜ)
    (hsub : connectedComponentIn (embeddedAgreementEdges h)ᶜ p ⊆ S)
    (gsub : connectedComponentIn (embeddedAgreementEdges g)ᶜ p ⊆ S)
    (hlocal : ∀ z ∈ S, z ∈ embeddedAgreementEdges h ↔ z ∈ embeddedAgreementEdges g) :
    connectedComponentIn (embeddedAgreementEdges h)ᶜ p =
      connectedComponentIn (embeddedAgreementEdges g)ᶜ p := by
  apply le_antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hh)
    intro z hz
    have hn := connectedComponentIn_subset _ _ hz
    exact fun he => hn ((hlocal z (hsub hz)).mpr he)
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hg)
    intro z hz
    have hn := connectedComponentIn_subset _ _ hz
    exact fun he => hn ((hlocal z (gsub hz)).mp he)

/-- Equality of the enclosed planar components determines the exact filled
radius, including its unbounded branch. -/
theorem planarRadiusGt_iff_of_component_eq
    {h g : Lattice → ℤ} {v : Lattice} {L : ℝ}
    (hc : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal v) =
      connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal v)) :
    PlanarComponentRadiusGt h v L ↔ PlanarComponentRadiusGt g v L := by
  unfold PlanarComponentRadiusGt
  rw [hc]

/-- Transfer of the planar radius bound after restricting the common law
to a measurable event. No conditional independence is assumed. -/
theorem measure_inter_radius_gt_le_source_defect
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : Measurable arrows)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (B : Set Environment) (hB : MeasurableSet B)
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    π ({ω | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ∩ B) ≤
      μ ({s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 ⌊L / 8⌋₊)} ∩
        (arrows ⁻¹' B)) := by
  have hpre : MeasurableSet (arrows ⁻¹' B) := harrows hB
  have hm : Measure.map arrows (μ.restrict (arrows ⁻¹' B)) = π.restrict B := by
    ext T hT
    rw [Measure.map_apply harrows hT, Measure.restrict_apply' hpre,
      Measure.restrict_apply' hB, ← hπ,
      Measure.map_apply harrows (hT.inter hB), Set.preimage_inter]
  have h := measure_filledPlanarComponent_radius_gt_le_circuit_defect
    (μ := μ.restrict (arrows ⁻¹' B)) (π := π.restrict B)
    harrows.aemeasurable hm height (ae_restrict_of_ae hheight) seed hL
  simpa only [Measure.restrict_apply' hB, Measure.restrict_apply' hpre] using h

/-- Transfer of a multiplicative source estimate on an eligible conditioning
event. The source estimate must be established separately for that event. -/
theorem measure_inter_radius_gt_le_of_source_conditional
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : Measurable arrows)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (B : Set Environment) (hB : MeasurableSet B)
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) (q : ℝ≥0∞)
    (hsource :
      μ ({s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 ⌊L / 8⌋₊)} ∩
        (arrows ⁻¹' B)) ≤ q * μ (arrows ⁻¹' B)) :
    π ({ω | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ∩ B) ≤ q * π B := by
  have hm : μ (arrows ⁻¹' B) = π B := by
    rw [← hπ, Measure.map_apply harrows hB]
  exact (measure_inter_radius_gt_le_source_defect harrows hπ height hheight B hB seed hL).trans
    (by simpa only [hm] using hsource)

end SquareIce.TorusLimit.O1PlanarBatch

namespace SquareIce.TorusLimit.CommonLimitConstruction

open InfiniteVolume EnvironmentCompact
open SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.TorusLimit.ConditionalFiber
open SquareIce.TorusLimit.ConditionedEquivariance
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR

private theorem of_balancedLimitAndTranspose_law
    (π : ProbabilityMeasure Environment)
    (hbal : Tendsto balancedProbability atTop (𝓝 π))
    (ht : MeasurePreserving transposeEnvironment (π : Measure Environment) π) :
    (E1.BalancedPlaneLimit.of_balancedLimit_and_transpose π hbal ht).law = π := rfl

/-- The cited maximal-entropy uniqueness input realizes one intended E1 law as
the common unrestricted, balanced and both-zero-winding limit. On that same
law, the boxed-flip limit argument proves every native bounded-component DLR
invariance and hence the repaired coherent E3 interface. -/
theorem exists_commonLimit_nativeDLR_coherentE3
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∃ E : E1.BalancedPlaneLimit,
      Tendsto evenTorusProbability atTop (𝓝 E.law) ∧
      Tendsto balancedProbability atTop (𝓝 E.law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 E.law) ∧
      (∀ i : OddFaceIndex,
        MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
      CoherentE3Input E.model := by
  obtain ⟨π, hraw, hbal, hzero⟩ := exists_commonEvenSquareLimit U
  have ht := measurePreserving_transpose_of_torus_cluster
    (φ := fun k : ℕ => 2 * k + 1) (π := π)
    (hraw.congr evenTorusProbability_eq_torusProbability)
  let E : E1.BalancedPlaneLimit :=
    E1.BalancedPlaneLimit.of_balancedLimit_and_transpose π hbal ht
  have hrawE : Tendsto evenTorusProbability atTop (𝓝 E.law) := by
    simpa only [E, of_balancedLimitAndTranspose_law] using hraw
  have hbalE : Tendsto balancedProbability atTop (𝓝 E.law) := by
    simpa only [E, of_balancedLimitAndTranspose_law] using hbal
  have hzeroE : Tendsto zeroWindingProbability atTop (𝓝 E.law) := by
    simpa only [E, of_balancedLimitAndTranspose_law] using hzero
  have hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π :=
    measurePreserving_nativeFlip_of_commonLimit E hrawE
  exact ⟨E, hrawE, hbalE, hzeroE, hflip,
    coherentE3Input_of_all_native_flips E.model hflip⟩

/-- A single E1 model carries both the logarithmic height estimate and the
native coherent E3 law, with the original cited inputs retained. -/
theorem exists_commonLimit_heightVariance_coherentE3
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (H : PositiveLogTorusDCHLRRInput) :
    ∃ E : E1.BalancedPlaneLimit,
      Tendsto evenTorusProbability atTop (𝓝 E.law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 E.law) ∧
      CoherentE3Input E.model ∧
      ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
        K⁻¹ * logL1Distance x y ≤ heightSecondMoment E.model.π x y ∧
        heightSecondMoment E.model.π x y ≤ K * logL1Distance x y := by
  obtain ⟨E, hraw, hzero, hvar⟩ :=
    exists_balancedPlaneLimit_log_heightVariance U H
  exact ⟨E, hraw, hzero, coherentE3_of_commonLimit E hraw, hvar⟩

end SquareIce.TorusLimit.CommonLimitConstruction

#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.measurePreserving_nativeFlip_of_commonLimit
#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.coherentE3_of_commonLimit
#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.integral_markedSignEvent_of_commonLimit
#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.simultaneous_markedSignLaw_of_commonLimit
#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.integral_markedSignEvent_fixedStratum
#check @SquareIce.TorusLimit.O1PlanarBatch.closure_subset_fill
#check @SquareIce.TorusLimit.O1PlanarBatch.externalEdge_subset_fill
#check @SquareIce.TorusLimit.O1PlanarBatch.planarComponent_eq_of_local_agreement
#check @SquareIce.TorusLimit.O1PlanarBatch.planarRadiusGt_iff_of_component_eq

#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.measurePreserving_nativeFlip_of_commonLimit
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.coherentE3_of_commonLimit
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.integral_markedSignEvent_of_commonLimit
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.simultaneous_markedSignLaw_of_commonLimit
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.integral_markedSignEvent_fixedStratum
#print axioms SquareIce.TorusLimit.O1PlanarBatch.closure_subset_fill
#print axioms SquareIce.TorusLimit.O1PlanarBatch.externalEdge_subset_fill
#print axioms SquareIce.TorusLimit.O1PlanarBatch.planarComponent_eq_of_local_agreement
#print axioms SquareIce.TorusLimit.O1PlanarBatch.planarRadiusGt_iff_of_component_eq

#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.agreementDiagonal_iff_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.agreementDiagonal_iff_of_selectedField_eq
#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.embeddedAgreementEdges_eq_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.embeddedAgreementEdges_eq_of_selectedField_eq
#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.planarRadiusGt_iff_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.planarRadiusGt_iff_of_selectedField_eq
#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.planarExternalBoundaryEdges_eq_of_selectedField_eq
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.planarExternalBoundaryEdges_eq_of_selectedField_eq
#check @SquareIce.TorusLimit.CommonLimitConstruction.exists_commonLimit_heightVariance_coherentE3
#print axioms SquareIce.TorusLimit.CommonLimitConstruction.exists_commonLimit_heightVariance_coherentE3

#check @SquareIce.TorusLimit.O1PlanarBatch.measure_inter_radius_gt_le_source_defect
#print axioms SquareIce.TorusLimit.O1PlanarBatch.measure_inter_radius_gt_le_source_defect
#check @SquareIce.TorusLimit.O1PlanarBatch.measure_inter_radius_gt_le_of_source_conditional
#print axioms SquareIce.TorusLimit.O1PlanarBatch.measure_inter_radius_gt_le_of_source_conditional

#check @SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.simultaneous_nativeE1_DLR_coherentE3_of_commonLimit
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.CommonLawBatch.simultaneous_nativeE1_DLR_coherentE3_of_commonLimit
#check @SquareIce.TorusLimit.CommonLimitConstruction.exists_commonLimit_nativeDLR_coherentE3
#print axioms SquareIce.TorusLimit.CommonLimitConstruction.exists_commonLimit_nativeDLR_coherentE3
