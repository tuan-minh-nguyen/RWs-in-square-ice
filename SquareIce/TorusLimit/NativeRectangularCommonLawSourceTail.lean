import SquareIce.TorusLimit.NativeRectangularCommonLaw
import SquareIce.TorusLimit.M2PlanarRadiusPaperClient
import SquareIce.Components.ActualJordanCutArmBridge

set_option autoImplicit false

/-!
# Source-prefactor circuit tails for the native rectangular common law

The manuscript's quadratic arm estimate has prefactor `2`. The native
rectangular common-law realization is assembled here with exactly that
prefactor on the existing positive-outer/negative-inner Jordan-circuit event.
The exponent, annulus and coherent-plane law are unchanged.

A second consumer takes a `CrossingArmTails` record on that same law and the
literal identification of its counter with `actualJordanCutArmK`. The current
fixed-angle arm convention remains an explicit input: this module does not
claim its identification with the paper's unrestricted cyclic-order arms.
The rectangular limit, size-uniform balanced slice floor, horizontal-period
mixing, DCHLRR estimate and probabilistic tail record remain open inputs.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeRectangularCommonLawSourceTail

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open OrderedBalancedSliceEstimate
open SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open UnsignedCovariance
open NativeRectangularCoherentRealization
open CommonLawCoherentGeometry
open CommonLimitInvariantAEPackage

noncomputable section

private lemma allOddFinite_of_planarBounded_sourceTail {ω : Environment}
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

/-- Native rectangular common-law realization with the manuscript's factor
`two` on the same positive-outer/negative-inner Jordan-circuit tail. This is
the exact source-prefactor variant of `coherentPlane_nativeCommonLaw`; no unit
prefactor or smaller statistical defect is imposed. -/
theorem coherentPlane_nativeCommonLaw_of_two_mul_circuit_tail
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j))
    {p : ℝ}
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (hinput : PositiveLogTorusDCHLRRInput)
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ v : Lattice, OddFace v → ∀ R : ℕ, 8 ≤ R →
      (coherentPlane H S hε0 hε1 hsub hcond).model.π
        {ω | ¬ Nonempty (JordanNestedAlternatingCircuits
          (normalizedHeight ω) v 4 R)} ≤
        ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ β)) :
    let E := coherentPlane H S hε0 hε1 hsub hcond
    (Tendsto evenTorusProbability atTop (𝓝 E.law)) ∧
    (Tendsto balancedProbability atTop (𝓝 E.law)) ∧
    (Tendsto zeroWindingProbability atTop (𝓝 E.law)) ∧
    (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
    CoherentE3Input E.model ∧
    (∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      K⁻¹ * logL1Distance x y ≤ centeredHeightSecondMoment E.model.π x y ∧
        centeredHeightSecondMoment E.model.π x y ≤ K * logL1Distance x y) ∧
    ∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      (∀ᵐ ω ∂E.model.π,
        NativeFiniteGeometryEvent E hfinite ω ∧
        ∀ (z : Lattice) (w : List E1.BalancedPlaneLimit.IsometryGenerator),
          NativeFiniteGeometryEvent E hfinite
            (E1.BalancedPlaneLimit.generatedIsometry w (translate z ω))) ∧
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
  dsimp only
  let E := coherentPlane H S hε0 hε1 hsub hcond
  have hraw : Tendsto evenTorusProbability atTop (𝓝 E.law) := H.evenTorus_tendsto
  have hzero : Tendsto zeroWindingProbability atTop (𝓝 E.law) :=
    coherentPlane_zeroWinding_tendsto H S hε0 hε1 hsub hcond hp hp0 hmix
  have hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π := by
    intro i
    unfold boundedComponentFlip FiniteComponentAt
    simpa only [E1.BalancedPlaneLimit.model_pi] using
      (SquareIce.Components.measurePreserving_componentFlip_of_evenTorusLimit
        hraw i.1 i.2)
  have hE3 : CoherentE3Input E.model :=
    coherentE3Input_of_all_native_flips E.model hflip
  have hheight : ∀ᵐ ω ∂E.model.π,
      HeightRep ω (normalizedHeight ω) ∧ Even (normalizedHeight ω 0) :=
    ae_of_all _ (fun ω => ⟨normalizedHeight_rep ω, by simp⟩)
  have hplanar : ∀ᵐ ω ∂E.model.π,
      ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
        Bornology.IsBounded
          (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p) :=
    ae_allPlanarComponents_bounded_of_two_mul_circuit_tail
      (μ := E.model.π) (π := E.model.π)
      (arrows := fun ω : Environment => ω) (height := normalizedHeight)
      measurable_id.aemeasurable (by simp) hheight hβ htail
  let hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω :=
    fun i => hplanar.mono fun ω hω => allOddFinite_of_planarBounded_sourceTail hω i
  obtain ⟨K, hK, hvar⟩ := coherentPlane_log_centeredHeightVariance
    H S hε0 hε1 hsub hcond hp hp0 hmix hinput
  refine ⟨hraw, E.limit, hzero, hflip, hE3, ⟨K, hK, hvar⟩,
    hfinite, ?_, ?_, ?_, ?_⟩
  · have hAE : ∀ᵐ ω ∂E.model.π, NativeFiniteGeometryEvent E hfinite ω := by
      filter_upwards [hplanar] with ω hω
      have hall : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω :=
        allOddFinite_of_planarBounded_sourceTail hω
      refine ⟨hω, hall, fun _s i _hi => hall i, ?_, ?_⟩
      · intro u v p
        exact height_sub_eq_globalNormalizedPathSum hall p
      · intro n u v huv hu
        exact globalNormalizedBandGradient_eq_masked_height
          (AEActualBandData.dyadicBand E.model hfinite n)
          (AEActualBandData.saturated_isSeedSaturated E.model (dyadicScale n) hfinite)
          huv hu (hall ⟨v, oddFace_of_even_adjacent huv hu⟩)
    filter_upwards [hAE, ae_all_translate_generatedIsometry E hAE] with ω hω horbit
    exact ⟨hω, horbit⟩
  · intro m n x y
    exact integral_originalCrossMoment_eq_unsignedCrossKernel hE3 hfinite m n x y
  · intro m n hmn x y
    exact integral_originalCrossMoment_of_ne_of_unsignedKernel hE3 hfinite hmn x y
  · intro s σ B hB
    exact integral_markedSignEvent_eq_fair hE3 σ B hB

/-- Consume the native source-strength `CrossingArmTails` record directly on
the coherent rectangular law. The first defect of the literal
`actualJordanCutArmK` supplies precisely the factor-two Jordan-circuit tail
used above; all other statistical hypotheses remain unchanged. -/
theorem coherentPlane_nativeCommonLaw_of_actualJordanCutArmTails
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j))
    {p : ℝ}
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (hinput : PositiveLogTorusDCHLRRInput)
    (A : CrossingArmTails Environment Lattice Lattice
      (coherentPlane H S hε0 hε1 hsub hcond).model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := coherentPlane H S hε0 hε1 hsub hcond
    (Tendsto evenTorusProbability atTop (𝓝 E.law)) ∧
    (Tendsto balancedProbability atTop (𝓝 E.law)) ∧
    (Tendsto zeroWindingProbability atTop (𝓝 E.law)) ∧
    (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
    CoherentE3Input E.model ∧
    (∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      K⁻¹ * logL1Distance x y ≤ centeredHeightSecondMoment E.model.π x y ∧
        centeredHeightSecondMoment E.model.π x y ≤ K * logL1Distance x y) ∧
    ∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      (∀ᵐ ω ∂E.model.π,
        NativeFiniteGeometryEvent E hfinite ω ∧
        ∀ (z : Lattice) (w : List E1.BalancedPlaneLimit.IsometryGenerator),
          NativeFiniteGeometryEvent E hfinite
            (E1.BalancedPlaneLimit.generatedIsometry w (translate z ω))) ∧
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
  let E := coherentPlane H S hε0 hε1 hsub hcond
  have htail : ∀ v : Lattice, OddFace v → ∀ R : ℕ, 8 ≤ R →
      E.model.π {ω | ¬ Nonempty (JordanNestedAlternatingCircuits
        (normalizedHeight ω) v 4 R)} ≤
        ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ A.beta) := by
    intro v _hv R hR
    have hRreal : (8 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hrR : (4 : ℝ) ≤ (R : ℝ) / 2 := by linarith
    calc
      E.model.π {ω | ¬ Nonempty (JordanNestedAlternatingCircuits
          (normalizedHeight ω) v 4 R)} ≤
          E.model.π {ω | 1 ≤ A.K ω v (R : ℝ) 4} := by
        apply measure_mono
        intro ω hω
        change ¬ Nonempty (JordanNestedAlternatingCircuits
          (normalizedHeight ω) v 4 R) at hω
        change 1 ≤ A.K ω v (R : ℝ) 4
        rw [hK]
        simp [actualJordanCutArmK, hω]
      _ ≤ ENNReal.ofReal
          (2 * (4 / (R : ℝ)) ^ (A.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
        A.quadratic_arm_tail v (R : ℝ) 4 1 (by norm_num) hrR
      _ = ENNReal.ofReal (2 * (4 / (R : ℝ)) ^ A.beta) := by norm_num
  exact coherentPlane_nativeCommonLaw_of_two_mul_circuit_tail
    H S hε0 hε1 hsub hcond hp hp0 hmix hinput A.beta_pos htail

end

end SquareIce.TorusLimit.NativeRectangularCommonLawSourceTail
