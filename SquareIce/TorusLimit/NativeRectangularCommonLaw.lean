import SquareIce.TorusLimit.NativeRectangularCoherentRealization
import SquareIce.TorusLimit.CommonLawCoherentGeometry
import SquareIce.TorusLimit.CommonLimitInvariantAEPackage

set_option autoImplicit false

/-!
# Native rectangular common-law realization

The raw rectangular limit used by `coherentPlane` also supplies the native
boxed-component flips. Consequently the common coherent-geometry theorem can
be instantiated on that *same* E1 model, rather than on the separately
constructed maximal-entropy model. A same-law alternating-circuit tail gives
one finiteness proof shared by every dyadic band, and the complete
both-zero-winding limit supplies the centred DCHLRR estimate.

No raw rectangular convergence, slice floor, winding mixing, DCHLRR estimate,
or circuit tail is proved here. No `DKKLMFullPlaneInterface`, auxiliary
selection model, parent nesting, protective probability, or changing-cell
contraction is assumed or concluded.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeRectangularCommonLaw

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

/-- Raw-moment form of the DCHLRR estimate on the native rectangular model.
Reversal is a theorem of that model, so no additional symmetry is assumed. -/
theorem coherentPlane_log_heightVariance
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
    (hinput : PositiveLogTorusDCHLRRInput) :
    let E := coherentPlane H S hε0 hε1 hsub hcond
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      K⁻¹ * logL1Distance x y ≤ heightSecondMoment E.model.π x y ∧
        heightSecondMoment E.model.π x y ≤ K * logL1Distance x y := by
  let E := coherentPlane H S hε0 hε1 hsub hcond
  obtain ⟨K, hK, hvar⟩ := coherentPlane_log_centeredHeightVariance
    H S hε0 hε1 hsub hcond hp hp0 hmix hinput
  dsimp only
  refine ⟨K, hK, fun x y => ?_⟩
  change K⁻¹ * logL1Distance x y ≤ heightSecondMoment E.model.π x y ∧
    heightSecondMoment E.model.π x y ≤ K * logL1Distance x y
  rw [← centeredHeightSecondMoment_eq_raw E.measurePreserving_reverse]
  exact hvar x y

/-- **Native rectangular common full-plane realization.** The only geometric
input is an alternating-circuit tail on the law of `coherentPlane` itself.
The returned finiteness field is common to the path, band, covariance and
changing-source clients. The AE geometry holds after every translation and
every generated reflection/transposition on that same law. -/
theorem coherentPlane_nativeCommonLaw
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
        ENNReal.ofReal ((4 / (R : ℝ)) ^ β)) :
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
  have hheight : ∀ᵐ ω ∂E.model.π,
      HeightRep ω (normalizedHeight ω) ∧ Even (normalizedHeight ω 0) :=
    ae_of_all _ (fun ω => ⟨normalizedHeight_rep ω, by simp⟩)
  obtain ⟨hflip, hE3, hfinite, hAE, hcov, hcross, hsign⟩ :=
    commonLimit_nativeDLR_coherentE3_planar_oneCopy_unsignedCovariance
      E hraw (μ := E.model.π) (arrows := fun ω : Environment => ω)
      measurable_id.aemeasurable (by simp) normalizedHeight hheight hβ htail
  obtain ⟨K, hK, hvar⟩ := coherentPlane_log_centeredHeightVariance
    H S hε0 hε1 hsub hcond hp hp0 hmix hinput
  refine ⟨hraw, E.limit, hzero, hflip, hE3, ⟨K, hK, hvar⟩,
    hfinite, ?_, hcov, hcross, hsign⟩
  filter_upwards [hAE, ae_all_translate_generatedIsometry E hAE] with ω hω horbit
  exact ⟨hω, horbit⟩

end

end SquareIce.TorusLimit.NativeRectangularCommonLaw
