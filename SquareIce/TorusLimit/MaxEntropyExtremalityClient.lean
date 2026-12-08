import SquareIce.TorusLimit.MaxEntropyExtremality
import SquareIce.TorusLimit.ConditionedEquivariance

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite-torus and finite-box clients of maximal-law extremality

The actual finite torus colouring laws are stationary. Their interior mixture
is genuinely non-extremal whenever the two laws are distinct; if they are the
same law, the mixture collapses. Neither client asserts that these periodic
finite-volume laws are maximal entropy or that they are distinct at particular
indices.
-/

open scoped BigOperators ENNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus
open unitInterval

namespace SquareIce.TorusLimit.M7.ExtremalityClient

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.ConditionedEquivariance

noncomputable section

/-- The equal-weight interior coefficient used in the finite-model tests. -/
def half : I := ⟨1 / 2, by norm_num⟩

lemma half_pos : 0 < (half : ℝ) := by norm_num [half]
lemma half_lt_one : (half : ℝ) < 1 := by norm_num [half]

/-- Distinct actual finite torus colouring laws give a non-extremal stationary
mixture. The distinctness premise is kept explicit. -/
theorem torus_mixture_not_extremal_of_ne (n m : ℕ)
    (hne : shiftedColoringLaw (torusProbability n) ≠
      shiftedColoringLaw (torusProbability m)) :
    ¬ IsExtremalStationaryColoringLaw
      (probabilityMix half (shiftedColoringLaw (torusProbability n))
        (shiftedColoringLaw (torusProbability m))) := by
  apply not_isExtremalStationaryColoringLaw_probabilityMix_of_ne
    (torusProbability_measurePreserving_nativeColorTranslate n)
    (torusProbability_measurePreserving_nativeColorTranslate m)
    hne half half_pos half_lt_one

/-- Failure/non-vacuity check: at equal indices the proposed non-extremal
witness is just the original finite torus law. -/
theorem torus_mixture_self (n : ℕ) :
    probabilityMix half (shiftedColoringLaw (torusProbability n))
      (shiftedColoringLaw (torusProbability n)) =
        shiftedColoringLaw (torusProbability n) :=
  probabilityMix_self half _

/-- A half-weight non-uniqueness witness on the intended topological-entropy
interface, retaining its strict finite-box entropy gain. -/
theorem nonunique_intended_half_witness
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (hν : IsMaxEntropyColoringLaw boxTopologicalEntropy ν) (hne : μ ≠ ν) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy (probabilityMix half μ ν) ∧
      ¬ IsExtremalStationaryColoringLaw (probabilityMix half μ ν) ∧
      ∃ m, ((1 : ℝ) / 2) * probabilityEntropy (boxLaw μ m) +
        (1 - (1 : ℝ) / 2) * probabilityEntropy (boxLaw ν m) <
          probabilityEntropy (boxLaw (probabilityMix half μ ν) m) := by
  have h := exists_nonextremal_max_with_strict_boxEntropy_gain
    hμ hν hne half half_pos half_lt_one
  simpa only [half] using h

/-- The intended extremality premise identifies every finite-box law, its
finite Shannon entropy and its volume-normalized entropy. -/
theorem intended_finite_box_client
    (hextremal : ∀ ρ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw boxTopologicalEntropy ρ →
        IsExtremalStationaryColoringLaw ρ)
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (hν : IsMaxEntropyColoringLaw boxTopologicalEntropy ν) (m : ℕ) :
    boxLaw μ m = boxLaw ν m ∧
      probabilityEntropy (boxLaw μ m) = probabilityEntropy (boxLaw ν m) ∧
      probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2 =
        probabilityEntropy (boxLaw ν m) / (((m + 1 : ℕ) : ℝ)) ^ 2 := by
  have hbox := boxLaw_eq_of_isMaxEntropyColoringLaw_boxTopologicalEntropy_of_extremal
    hextremal hμ hν m
  rw [hbox]
  exact ⟨rfl, rfl, rfl⟩

end

end SquareIce.TorusLimit.M7.ExtremalityClient
