import SquareIce.Probability.RaySpinkaFiniteInteriorArrowDLR
import SquareIce.Probability.RaySpinkaTranslationErgodicity
import SquareIce.Probability.RaySpinkaAlternatingColorEntropy
import SquareIce.TorusLimit.MaxEntropyExtremality

set_option warningAsError true
set_option autoImplicit false

/-!
# What the finite-interior DLR theorem does, and does not, identify

The actual large-diamond proper limit already has a uniform finite-interior
posterior, a native-arrow finite-interior DLR formula, stationarity, full
colour-permutation invariance and simultaneous translation ergodicity.  This
module packages those facts for an arbitrary supplied padded raw limit.

It also proves a delimitation needed when using DLR as an identification
criterion: both DLR interfaces are affine under probability mixtures.  Thus,
whenever two distinct stationary DLR candidates exist, every interior mixture
is again a stationary DLR candidate and is not extremal among stationary laws.
No second candidate is manufactured here, and no maximal-entropy or balanced-
law equality is asserted.  The remaining input for target identification is a
Gibbs/zero-slope uniqueness theorem (or, on the separate existing route, the
maximal-entropy premise), not another finite-interior DLR identity.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction unitInterval
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.FiniteEntropy
open unitInterval

namespace SquareIce.RaySpinka.DLRGate

open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.FiniteInteriorConditional
open SquareIce.RaySpinka.FiniteInteriorArrowDLR
open SquareIce.RaySpinka.AlternatingColorEntropy
open SquareIce.RaySpinka.TranslationErgodicity

noncomputable section

/-- The probability-measure mixture evaluates real events by convexity. -/
lemma measureReal_probabilityMix {α : Type*} [MeasurableSpace α]
    (p : I) (μ ν : ProbabilityMeasure α) (E : Set α) :
    (probabilityMix p μ ν : Measure α).real E =
      (p : ℝ) * (μ : Measure α).real E +
        (1 - (p : ℝ)) * (ν : Measure α).real E := by
  change ((toNNReal p • (μ : Measure α) +
    toNNReal (σ p) • (ν : Measure α)).real E) = _
  rw [measureReal_add_apply (by finiteness) (by finiteness)]
  rw [measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- The full uniform finite-interior posterior is affine in the law. -/
theorem hasUniformFiniteInteriorPosterior_probabilityMix
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : HasUniformFiniteInteriorPosterior μ)
    (hν : HasUniformFiniteInteriorPosterior ν) (p : I) :
    HasUniformFiniteInteriorPosterior (probabilityMix p μ ν) := by
  intro K J ξ hKJ hboundary α
  rw [measureReal_probabilityMix, measureReal_probabilityMix,
    hμ K J ξ hKJ hboundary α, hν K J ξ hKJ hboundary α]
  ring

/-- The native-arrow finite-interior DLR equation is affine in the law. -/
theorem hasNativeArrowFiniteInteriorDLR_probabilityMix
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : HasNativeArrowFiniteInteriorDLR μ)
    (hν : HasNativeArrowFiniteInteriorDLR ν) (p : I) :
    HasNativeArrowFiniteInteriorDLR (probabilityMix p μ ν) := by
  intro K J ξ hKJ hboundary S a hsupport
  rw [measureReal_probabilityMix, measureReal_probabilityMix,
    hμ K J ξ hKJ hboundary S a hsupport,
    hν K J ξ hKJ hboundary S a hsupport]
  ring

/-- **Extremality is not a formal consequence of the DLR interfaces.**  Two
stationary DLR candidates yield a one-parameter family of stationary DLR
candidates.  If the endpoints are distinct, the interior mixtures are exactly
non-extremal in the sense already formalized in `MaxEntropyExtremality`. -/
theorem stationary_finiteInteriorDLR_probabilityMix
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμstat : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (hνstat : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring))
    (hμcolour : HasUniformFiniteInteriorPosterior μ)
    (hνcolour : HasUniformFiniteInteriorPosterior ν)
    (hμarrow : HasNativeArrowFiniteInteriorDLR μ)
    (hνarrow : HasNativeArrowFiniteInteriorDLR ν)
    (hne : μ ≠ ν) (p : I) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    (∀ z, MeasurePreserving (nativeColorTranslate z)
      (probabilityMix p μ ν : Measure ProperColoring)
      (probabilityMix p μ ν : Measure ProperColoring)) ∧
      HasUniformFiniteInteriorPosterior (probabilityMix p μ ν) ∧
      HasNativeArrowFiniteInteriorDLR (probabilityMix p μ ν) ∧
      ¬ IsExtremalStationaryColoringLaw (probabilityMix p μ ν) := by
  refine ⟨measurePreserving_nativeColorTranslate_probabilityMix hμstat hνstat p,
    hasUniformFiniteInteriorPosterior_probabilityMix hμcolour hνcolour p,
    hasNativeArrowFiniteInteriorDLR_probabilityMix hμarrow hνarrow p, ?_⟩
  exact not_isExtremalStationaryColoringLaw_probabilityMix_of_ne
    hμstat hνstat hne p hp₀ hp₁

/-- **DLR evidence for the actual padded large-diamond limit.**  The raw limit
is the exact subtype pushforward of a proper limit of the actual finite laws.
That proper law has both finite-interior DLR interfaces, stationarity, every
colour-permutation symmetry and the simultaneous translation zero-one law.

This theorem deliberately stops before an infinite-exterior disintegration,
zero-slope/Gibbs uniqueness, maximal entropy or a balanced-law identity. -/
theorem exists_proper_dlr_package_of_largeDiamondPaddedLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      HasUniformFiniteInteriorPosterior μ ∧
      HasNativeArrowFiniteInteriorDLR μ ∧
      (∀ z, MeasurePreserving (nativeColorTranslate z)
        (μ : Measure ProperColoring) (μ : Measure ProperColoring)) ∧
      (∀ e : ZMod 3 ≃ ZMod 3, coloringPermutationLaw μ e = μ) ∧
      ∀ T : Set ProperColoring, MeasurableSet T →
        (∀ z : Lattice, nativeColorTranslate z ⁻¹' T = T) →
        (μ : Measure ProperColoring).real T = 0 ∨
          (μ : Measure ProperColoring).real T = 1 := by
  have hraw := rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ
  obtain ⟨μ, hμ, hμπ⟩ := exists_properColoringLimit_of_tendsto_map_val
    (fun n => extendedColoringProbability (sourceLargeDiamond 0 n).enclosed) hraw
  refine ⟨μ, hμ, hμπ, largeDiamond_hasUniformFiniteInteriorPosterior hμ,
    largeDiamond_hasNativeArrowFiniteInteriorDLR hμ, ?_, ?_, ?_⟩
  · intro z
    exact measurePreserving_nativeColorTranslate_of_largeDiamondLimit S z a₀ hμ
  · intro e
    exact coloringPermutationLaw_eq_of_largeDiamondLimit S e hμ
  · intro T hT hTinv
    exact largeDiamond_measureReal_eq_zero_or_one_translationInvariant
      S a₀ hμ T hT hTinv

end

end SquareIce.RaySpinka.DLRGate
