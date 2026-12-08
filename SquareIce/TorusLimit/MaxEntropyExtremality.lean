import SquareIce.TorusLimit.MaxEntropyMixtureRigidity
import SquareIce.TorusLimit.Entropy.PositiveBoxEntropy

set_option autoImplicit false
set_option warningAsError true

/-!
# Extremality is the missing maximal-entropy uniqueness dependency

This module works on the actual stationary proper-colouring carrier. It
proves the convexity/extremality step which is not supplied by finite-box
strict concavity: two distinct maximal laws have an interior mixture which is
again maximal but is not extremal among stationary laws. Consequently, if
all maximal laws are extremal, the existing literal uniqueness input follows.

The universal extremality hypothesis remains a mathematical premise. No
ergodic decomposition, entropy-rate affinity, Gibbs variational principle or
Sheffield--CPST uniqueness theorem is asserted here.
-/

open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment
open unitInterval

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Extremality in the convex set of stationary proper-colouring laws.

The first conjunct is genuine native stationarity. The second says that an
interior convex decomposition into stationary laws is necessarily trivial;
it is not an alias for entropy maximality or uniqueness. -/
def IsExtremalStationaryColoringLaw (μ : ProbabilityMeasure ProperColoring) : Prop :=
  (∀ z, MeasurePreserving (nativeColorTranslate z)
    (μ : Measure ProperColoring) (μ : Measure ProperColoring)) ∧
  ∀ {ν ρ : ProbabilityMeasure ProperColoring},
    (∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring)) →
    (∀ z, MeasurePreserving (nativeColorTranslate z)
      (ρ : Measure ProperColoring) (ρ : Measure ProperColoring)) →
    ∀ (p : I), 0 < (p : ℝ) → (p : ℝ) < 1 →
    probabilityMix p ν ρ = μ → ν = μ ∧ ρ = μ

/-- Degenerate mixtures collapse. This is the failure check for the
non-extremality argument: without distinctness, the constructed mixture is
just the original law. -/
lemma probabilityMix_self {α : Type*} [MeasurableSpace α]
    (p : I) (μ : ProbabilityMeasure α) : probabilityMix p μ μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change toNNReal p • (μ : Measure α) + toNNReal (σ p) • (μ : Measure α) =
    (μ : Measure α)
  rw [← add_smul]
  have hp : toNNReal p + toNNReal (σ p) = 1 := by
    apply NNReal.coe_injective
    simp
  rw [hp, one_smul]

/-- An interior mixture of distinct stationary laws is not extremal. -/
theorem not_isExtremalStationaryColoringLaw_probabilityMix_of_ne
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (hν : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring))
    (hne : μ ≠ ν) (p : I) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ¬ IsExtremalStationaryColoringLaw (probabilityMix p μ ν) := by
  intro hextremal
  obtain ⟨hμmix, hνmix⟩ := hextremal.2 hμ hν p hp₀ hp₁ rfl
  exact hne (hμmix.trans hνmix.symm)

/-- **The exact non-uniqueness obstruction.** Distinct maximal laws produce
one maximal stationary law which is not extremal. -/
theorem exists_nonextremal_isMaxEntropyColoringLaw_of_ne {htop : ℝ}
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw htop μ) (hν : IsMaxEntropyColoringLaw htop ν)
    (hne : μ ≠ ν) (p : I) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    IsMaxEntropyColoringLaw htop (probabilityMix p μ ν) ∧
      ¬ IsExtremalStationaryColoringLaw (probabilityMix p μ ν) := by
  refine ⟨isMaxEntropyColoringLaw_probabilityMix hμ hν p, ?_⟩
  exact not_isExtremalStationaryColoringLaw_probabilityMix_of_ne
    hμ.1 hν.1 hne p hp₀ hp₁

/-- The same obstruction retains the strict finite-box entropy gain already
proved for distinct maximal laws. This packages the precise reason that
strict concavity alone is not the extremality argument. -/
theorem exists_nonextremal_max_with_strict_boxEntropy_gain {htop : ℝ}
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw htop μ) (hν : IsMaxEntropyColoringLaw htop ν)
    (hne : μ ≠ ν) (p : I) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    IsMaxEntropyColoringLaw htop (probabilityMix p μ ν) ∧
      ¬ IsExtremalStationaryColoringLaw (probabilityMix p μ ν) ∧
      ∃ m, (p : ℝ) * probabilityEntropy (boxLaw μ m) +
        (1 - (p : ℝ)) * probabilityEntropy (boxLaw ν m) <
          probabilityEntropy (boxLaw (probabilityMix p μ ν) m) := by
  obtain ⟨hmax, hnonextremal⟩ :=
    exists_nonextremal_isMaxEntropyColoringLaw_of_ne hμ hν hne p hp₀ hp₁
  exact ⟨hmax, hnonextremal,
    exists_weighted_boxEntropy_lt_of_ne hμ hν hne p hp₀ hp₁⟩

/-- Component maximality is the separate convexity input which entropy-rate
affinity would supply. It quantifies only over interior mixtures of genuinely
stationary laws; no such affinity is proved in this module. -/
def MaximalStationaryMixtureComponents (htop : ℝ) : Prop :=
  ∀ {μ ν : ProbabilityMeasure ProperColoring},
    (∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)) →
    (∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring)) →
    ∀ (p : I), 0 < (p : ℝ) → (p : ℝ) < 1 →
    IsMaxEntropyColoringLaw htop (probabilityMix p μ ν) →
      IsMaxEntropyColoringLaw htop μ ∧ IsMaxEntropyColoringLaw htop ν

/-- Under component maximality, uniqueness conversely forces every maximal
law to be extremal. Thus extremality is not merely a cosmetic restatement of
the forward uniqueness criterion. -/
theorem isExtremalStationaryColoringLaw_of_uniqueness_of_components {htop : ℝ}
    (U : MaxEntropyColoringUniquenessInput htop)
    (hcomponents : MaximalStationaryMixtureComponents htop)
    {ρ : ProbabilityMeasure ProperColoring} (hρ : IsMaxEntropyColoringLaw htop ρ) :
    IsExtremalStationaryColoringLaw ρ := by
  refine ⟨hρ.1, ?_⟩
  intro μ ν hμ hν p hp₀ hp₁ hmix
  subst ρ
  have hmax := hcomponents hμ hν p hp₀ hp₁ hρ
  exact ⟨U.eq_of_isMaxEntropyColoringLaw hmax.1 hρ,
    U.eq_of_isMaxEntropyColoringLaw hmax.2 hρ⟩

/-- **Positive uniqueness criterion.** If every maximal finite-box-entropy
law is extremal among stationary proper-colouring laws, any two such laws are
equal. -/
theorem eq_of_isMaxEntropyColoringLaw_of_extremal {htop : ℝ}
    (hextremal : ∀ ρ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw htop ρ → IsExtremalStationaryColoringLaw ρ)
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw htop μ) (hν : IsMaxEntropyColoringLaw htop ν) :
    μ = ν := by
  by_contra hne
  let p : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨-, hnonextremal⟩ :=
    exists_nonextremal_isMaxEntropyColoringLaw_of_ne hμ hν hne p
      (by norm_num [p]) (by norm_num [p])
  exact hnonextremal (hextremal _ (isMaxEntropyColoringLaw_probabilityMix hμ hν p))

/-- The criterion constructs the literal pre-existing uniqueness input; it is
not a new uniqueness record or a repackaging of its conclusion. -/
def maxEntropyColoringUniquenessInput_of_extremal (htop : ℝ)
    (hextremal : ∀ ρ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw htop ρ → IsExtremalStationaryColoringLaw ρ) :
    MaxEntropyColoringUniquenessInput htop where
  eq_of_isMaxEntropyColoringLaw hμ hν :=
    eq_of_isMaxEntropyColoringLaw_of_extremal hextremal hμ hν

/-- With component maximality, maximal-law extremality and the literal
uniqueness input are equivalent. The forward implication needs no component
premise; the reverse uses precisely that additional mathematical input. -/
theorem maximal_extremality_iff_nonempty_uniquenessInput_of_components (htop : ℝ)
    (hcomponents : MaximalStationaryMixtureComponents htop) :
    (∀ ρ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw htop ρ → IsExtremalStationaryColoringLaw ρ) ↔
    Nonempty (MaxEntropyColoringUniquenessInput htop) := by
  constructor
  · intro hextremal
    exact ⟨maxEntropyColoringUniquenessInput_of_extremal htop hextremal⟩
  · rintro ⟨U⟩
    exact fun _ hρ => isExtremalStationaryColoringLaw_of_uniqueness_of_components
      U hcomponents hρ

/-- Intended-topological-entropy specialization of the uniqueness criterion. -/
def maxEntropyColoringUniquenessInput_boxTopologicalEntropy_of_extremal
    (hextremal : ∀ ρ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw SquareIce.TorusLimit.Entropy.boxTopologicalEntropy ρ →
        IsExtremalStationaryColoringLaw ρ) :
    MaxEntropyColoringUniquenessInput SquareIce.TorusLimit.Entropy.boxTopologicalEntropy :=
  maxEntropyColoringUniquenessInput_of_extremal
    SquareIce.TorusLimit.Entropy.boxTopologicalEntropy hextremal

/-- A finite-box assertion transported through the actual intended-law
uniqueness criterion. -/
theorem boxLaw_eq_of_isMaxEntropyColoringLaw_boxTopologicalEntropy_of_extremal
    (hextremal : ∀ ρ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw SquareIce.TorusLimit.Entropy.boxTopologicalEntropy ρ →
        IsExtremalStationaryColoringLaw ρ)
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw SquareIce.TorusLimit.Entropy.boxTopologicalEntropy μ)
    (hν : IsMaxEntropyColoringLaw SquareIce.TorusLimit.Entropy.boxTopologicalEntropy ν) (m : ℕ) :
    boxLaw μ m = boxLaw ν m := by
  rw [eq_of_isMaxEntropyColoringLaw_of_extremal hextremal hμ hν]

end

end SquareIce.TorusLimit.M7
