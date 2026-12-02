import SquareIce.TorusLimit.NativeRectangularCommonLaw

set_option autoImplicit false

/-!
# Client of the native rectangular common-law realization

This client evaluates the raw height-variance estimate at the nonzero
antipodal displacement and consumes one common finiteness field in the
finite-geometry event, the level-zero unsigned covariance, and the distinct
level zero/one cancellation. It introduces no model or statistical input.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeRectangularCommonLaw.Client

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
open CommonLimitInvariantAEPackage
open SquareIce.TorusLimit.NativeRectangularCommonLaw

noncomputable section

/-- Nonzero raw-height, common-geometry and common-band client. -/
theorem coherentPlane_nativeCommonLaw_antipodal_client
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
    CoherentE3Input E.model ∧
    ∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      (∃ K : ℝ, 0 < K ∧
        K⁻¹ * Real.log 3 ≤ heightSecondMoment E.model.π (1, 1) 0 ∧
        heightSecondMoment E.model.π (1, 1) 0 ≤ K * Real.log 3) ∧
      (∀ᵐ ω ∂E.model.π, NativeFiniteGeometryEvent E hfinite ω) ∧
      ((∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand E.model hfinite 0) 0 ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand E.model hfinite 0) 0 ω ∂E.model.π) =
        ∫ ω, originalUnsignedCrossKernel E.model hfinite 0 0 0 0 ω ∂E.model.π) ∧
      ((∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand E.model hfinite 0) 0 ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand E.model hfinite 1) 0 ω ∂E.model.π) = 0) := by
  dsimp only
  let E := coherentPlane H S hε0 hε1 hsub hcond
  obtain ⟨_hraw, _hbal, _hzero, _hflip, hE3, ⟨K, hK, hvar⟩,
    hfinite, hAE, hcov, hcross, _hsign⟩ :=
    coherentPlane_nativeCommonLaw H S hε0 hε1 hsub hcond hp hp0 hmix hinput hβ htail
  have hdist : logL1Distance (1, 1) 0 = Real.log 3 := by
    norm_num [logL1Distance, l1Distance]
  have hvarRaw : K⁻¹ * Real.log 3 ≤ heightSecondMoment E.model.π (1, 1) 0 ∧
      heightSecondMoment E.model.π (1, 1) 0 ≤ K * Real.log 3 := by
    rw [← hdist, ← centeredHeightSecondMoment_eq_raw E.measurePreserving_reverse]
    exact hvar (1, 1) 0
  refine ⟨hE3, hfinite, ⟨K, hK, hvarRaw⟩, ?_, hcov 0 0 0 0,
    hcross (by norm_num : (0 : ℕ) ≠ 1) 0 0⟩
  filter_upwards [hAE] with ω hω
  exact hω.1

end

end SquareIce.TorusLimit.NativeRectangularCommonLaw.Client
