import SquareIce.Probability.RaySpinkaFiniteInteriorArrowDLR
import SquareIce.Probability.RaySpinkaAlternatingColorEntropy
import SquareIce.Probability.RaySpinkaTranslationErgodicity

set_option warningAsError true
set_option autoImplicit false

/-!
# Provenance checks for the large-diamond law-identification gate

This module proves the deterministic colour-negation/global-arrow-reversal
bridge and its consequence for every actual large-diamond proper-colouring
limit.  It does not assert maximal entropy, Gibbs uniqueness, or equality with
the balanced torus law.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume

namespace SquareIce.RaySpinka.GateProvenance

open SquareIce.RaySpinka SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.AlternatingColorEntropy
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

noncomputable section

/-- Negation modulo three, regarded as a permutation of the colours. -/
def colorNegation : ZMod 3 ≃ ZMod 3 := Equiv.neg _

/-- Negating all colours reverses every native arrow of the reconstructed
anchored square-ice environment. -/
theorem environmentOfColoring_colorNegation (c : ProperColoring) :
    environmentOfColoring (coloringPermutation colorNegation c) =
      SquareIce.reverse (environmentOfColoring c) := by
  apply Environment.ext
  · funext x
    change arrow 0 (environmentOfColoring (coloringPermutation colorNegation c)) x =
      arrow 0 (SquareIce.reverse (environmentOfColoring c)) x
    rw [arrow_zero_environmentOfColoring, InfiniteVolume.arrow_reverse,
      arrow_zero_environmentOfColoring]
    have hne : c.1 (x - (0, 1)) ≠ c.1 x := by
      have h := (c.2 (x - (0, 1))).2
      have hn : north (x - (0, 1)) = x := by
        apply Prod.ext <;> simp [north]
      rw [hn] at h
      exact h.symm
    exact colorIncrement_neg_of_ne hne
  · funext x
    change arrow 1 (environmentOfColoring (coloringPermutation colorNegation c)) x =
      arrow 1 (SquareIce.reverse (environmentOfColoring c)) x
    rw [arrow_one_environmentOfColoring, InfiniteVolume.arrow_reverse,
      arrow_one_environmentOfColoring]
    have hne : c.1 x ≠ c.1 (x - (1, 0)) := by
      have h := (c.2 (x - (1, 0))).1
      have he : east (x - (1, 0)) = x := by
        apply Prod.ext <;> simp [east]
      rw [he] at h
      exact h
    exact colorIncrement_neg_of_ne hne

/-- Pushforward form of the colour-negation/arrow-reversal dictionary. -/
theorem anchoredEnvironmentLaw_colorNegation (μ : ProbabilityMeasure ProperColoring) :
    (anchoredEnvironmentLaw μ).map InfiniteVolume.measurable_reverse.aemeasurable =
      anchoredEnvironmentLaw (coloringPermutationLaw μ colorNegation) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map SquareIce.reverse
    (Measure.map environmentOfColoring (μ : Measure ProperColoring)) =
    Measure.map environmentOfColoring
      (Measure.map (coloringPermutation colorNegation) (μ : Measure ProperColoring))
  rw [Measure.map_map InfiniteVolume.measurable_reverse measurable_environmentOfColoring,
    Measure.map_map measurable_environmentOfColoring
      (measurable_coloringPermutation colorNegation)]
  congr 1
  funext c
  exact (environmentOfColoring_colorNegation c).symm

/-- The anchored arrow law of every actual large-diamond limit is invariant
under global arrow reversal.  The input is only the large-diamond convergence;
no maximal-entropy or balanced-law hypothesis occurs. -/
theorem measurePreserving_reverse_anchoredEnvironmentLaw_largeDiamond
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    MeasurePreserving SquareIce.reverse
      (anchoredEnvironmentLaw μ : Measure Environment)
      (anchoredEnvironmentLaw μ : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_reverse, ?_⟩
  have hperm : coloringPermutationLaw μ colorNegation = μ :=
    coloringPermutationLaw_eq_of_largeDiamondLimit S colorNegation hμ
  have hmap : (anchoredEnvironmentLaw μ).map
      InfiniteVolume.measurable_reverse.aemeasurable = anchoredEnvironmentLaw μ := by
    rw [anchoredEnvironmentLaw_colorNegation, hperm]
  exact congrArg ProbabilityMeasure.toMeasure hmap


/-- Reconstructing arrows intertwines raw lattice translation of colourings
with translation of the anchored environment. -/
theorem environmentOfColoring_nativeColorTranslate (z : Lattice) (c : ProperColoring) :
    environmentOfColoring (nativeColorTranslate z c) =
      SquareIce.translate z (environmentOfColoring c) := by
  apply Environment.ext
  · funext x
    change arrow 0 (environmentOfColoring (nativeColorTranslate z c)) x =
      arrow 0 (SquareIce.translate z (environmentOfColoring c)) x
    rw [arrow_zero_environmentOfColoring, InfiniteVolume.arrow_translate,
      arrow_zero_environmentOfColoring]
    change colorIncrement (c.1 (x - (0, 1) + z)) (c.1 (x + z)) =
      colorIncrement (c.1 (x + z - (0, 1))) (c.1 (x + z))
    rw [show x - (0, 1) + z = x + z - (0, 1) by abel]
  · funext x
    change arrow 1 (environmentOfColoring (nativeColorTranslate z c)) x =
      arrow 1 (SquareIce.translate z (environmentOfColoring c)) x
    rw [arrow_one_environmentOfColoring, InfiniteVolume.arrow_translate,
      arrow_one_environmentOfColoring]
    change colorIncrement (c.1 (x + z)) (c.1 (x - (1, 0) + z)) =
      colorIncrement (c.1 (x + z)) (c.1 (x + z - (1, 0)))
    rw [show x - (1, 0) + z = x + z - (1, 0) by abel]

/-- The anchored arrow law of an actual large-diamond limit is stationary. -/
theorem measurePreserving_translate_anchoredEnvironmentLaw_largeDiamond
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (z : Lattice) (a₀ : ZMod 3)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    MeasurePreserving (SquareIce.translate z)
      (anchoredEnvironmentLaw μ : Measure Environment)
      (anchoredEnvironmentLaw μ : Measure Environment) := by
  have hstat := measurePreserving_nativeColorTranslate_of_largeDiamondLimit S z a₀ hμ
  refine ⟨InfiniteVolume.measurable_translate z, ?_⟩
  change Measure.map (SquareIce.translate z)
    (Measure.map environmentOfColoring (μ : Measure ProperColoring)) =
    Measure.map environmentOfColoring μ
  rw [Measure.map_map (InfiniteVolume.measurable_translate z)
    measurable_environmentOfColoring]
  have hcomm : SquareIce.translate z ∘ environmentOfColoring =
      environmentOfColoring ∘ nativeColorTranslate z := by
    funext c
    exact (environmentOfColoring_nativeColorTranslate z c).symm
  rw [hcomm, ← Measure.map_map measurable_environmentOfColoring
    (measurable_nativeColorTranslate z), hstat.map_eq]

/-- Simultaneous translation-invariant measurable events under the anchored
arrow law have probability zero or one.  This is group-action ergodicity, not
an assertion that each individual translation is ergodic. -/
theorem anchoredEnvironmentLaw_measureReal_eq_zero_or_one_translationInvariant
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (T : Set Environment) (hT : MeasurableSet T)
    (hTinv : ∀ z : Lattice, SquareIce.translate z ⁻¹' T = T) :
    (anchoredEnvironmentLaw μ : Measure Environment).real T = 0 ∨
      (anchoredEnvironmentLaw μ : Measure Environment).real T = 1 := by
  let U : Set ProperColoring := environmentOfColoring ⁻¹' T
  have hU : MeasurableSet U := hT.preimage measurable_environmentOfColoring
  have hUinv : ∀ z : Lattice, nativeColorTranslate z ⁻¹' U = U := by
    intro z
    ext c
    change environmentOfColoring (nativeColorTranslate z c) ∈ T ↔
      environmentOfColoring c ∈ T
    rw [environmentOfColoring_nativeColorTranslate]
    exact Set.ext_iff.mp (hTinv z) (environmentOfColoring c)
  have hz := TranslationErgodicity.largeDiamond_measureReal_eq_zero_or_one_translationInvariant
    S a₀ hμ U hU hUinv
  change (Measure.map environmentOfColoring (μ : Measure ProperColoring)).real T = 0 ∨
    (Measure.map environmentOfColoring (μ : Measure ProperColoring)).real T = 1
  rw [map_measureReal_apply measurable_environmentOfColoring hT]
  exact hz

/-- The probability-measure inputs already established for the manuscript's
alternative Gibbs/uniqueness route.  The conjuncts are the native
finite-interior DLR interface, stationarity, global reversal, and simultaneous
translation ergodicity.  No Gibbs uniqueness or law identity is
included. -/
theorem largeDiamond_anchoredArrow_provenance
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    FiniteInteriorArrowDLR.HasNativeArrowFiniteInteriorDLR μ ∧
      (∀ z : Lattice, MeasurePreserving (SquareIce.translate z)
        (anchoredEnvironmentLaw μ : Measure Environment)
        (anchoredEnvironmentLaw μ : Measure Environment)) ∧
      MeasurePreserving SquareIce.reverse
        (anchoredEnvironmentLaw μ : Measure Environment)
        (anchoredEnvironmentLaw μ : Measure Environment) ∧
      ∀ (T : Set Environment), MeasurableSet T →
        (∀ z : Lattice, SquareIce.translate z ⁻¹' T = T) →
        (anchoredEnvironmentLaw μ : Measure Environment).real T = 0 ∨
          (anchoredEnvironmentLaw μ : Measure Environment).real T = 1 := by
  exact ⟨FiniteInteriorArrowDLR.largeDiamond_hasNativeArrowFiniteInteriorDLR hμ,
    fun z => measurePreserving_translate_anchoredEnvironmentLaw_largeDiamond S z a₀ hμ,
    measurePreserving_reverse_anchoredEnvironmentLaw_largeDiamond S hμ,
    anchoredEnvironmentLaw_measureReal_eq_zero_or_one_translationInvariant S a₀ hμ⟩


/-- Start with the exact padded limit consumed by the full-cell phase-mixture
estimate.  The returned proper predecessor is not chosen arbitrarily: its raw
image is the supplied `π`, and it carries every proved local symmetry and
finite-interior DLR ingredient above. -/
theorem exists_largeDiamond_anchoredArrow_provenance_of_paddedLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      FiniteInteriorArrowDLR.HasNativeArrowFiniteInteriorDLR μ ∧
      (∀ z : Lattice, MeasurePreserving (SquareIce.translate z)
        (anchoredEnvironmentLaw μ : Measure Environment)
        (anchoredEnvironmentLaw μ : Measure Environment)) ∧
      MeasurePreserving SquareIce.reverse
        (anchoredEnvironmentLaw μ : Measure Environment)
        (anchoredEnvironmentLaw μ : Measure Environment) ∧
      ∀ (T : Set Environment), MeasurableSet T →
        (∀ z : Lattice, SquareIce.translate z ⁻¹' T = T) →
        (anchoredEnvironmentLaw μ : Measure Environment).real T = 0 ∨
          (anchoredEnvironmentLaw μ : Measure Environment).real T = 1 := by
  obtain ⟨μ, hμ, hμπ⟩ :=
    ProperLimitIdentification.exists_properColoringLimit_of_tendsto_map_val
      (fun n => extendedColoringProbability (sourceLargeDiamond 0 n).enclosed)
      (rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ)
  obtain ⟨hDLR, hstat, hrev, herg⟩ := largeDiamond_anchoredArrow_provenance S a₀ hμ
  exact ⟨μ, hμ, hμπ, hDLR, hstat, hrev, herg⟩

end

end SquareIce.RaySpinka.GateProvenance
