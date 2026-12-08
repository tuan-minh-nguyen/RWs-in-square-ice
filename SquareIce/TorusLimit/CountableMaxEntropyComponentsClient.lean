import SquareIce.TorusLimit.CountableMaxEntropyComponents
import SquareIce.TorusLimit.MaxEntropyComponentAffinityClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Nonempty clients for countable component maximality

The first client applies to every countable stationary decomposition of an
actual unrestricted even-square raw cluster. The second supplies an explicit
infinite normalized geometric weight family, with every weight positive, and
checks exact reconstruction for a constant countable mixture.
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus
open unitInterval

namespace SquareIce.TorusLimit.M7.CountableComponentClient

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.RawConvergence

noncomputable section

/-- There is an actual raw even-square cluster whose every normalized
countable stationary decomposition has maximal components with the intended
box-entropy density. This does not claim raw convergence or uniqueness. -/
theorem exists_evenTorus_cluster_with_maximal_countable_components :
    ∃ (ρ : ProbabilityMeasure Environment) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ) ∧
      ∀ {ι : Type*} {c : ι → ℝ≥0} (μ : ι → ProbabilityMeasure ProperColoring)
        (hc : HasSum c 1),
        (∀ i z, MeasurePreserving (nativeColorTranslate z)
          (μ i : Measure ProperColoring) (μ i : Measure ProperColoring)) →
        probabilityTsumMix c μ hc = shiftedColoringLaw ρ →
        ∀ i, 0 < c i →
          IsMaxEntropyColoringLaw boxTopologicalEntropy (μ i) ∧
            Tendsto (fun m => probabilityEntropy (boxLaw (μ i) m) /
              (((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy) := by
  obtain ⟨ρ, φ, hφ, hρ⟩ := SeqCompactSpace.tendsto_subseq evenTorusProbability
  refine ⟨ρ, φ, hφ, hρ, ?_⟩
  have hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy
      (shiftedColoringLaw ρ) := isMaxEntropyColoringLaw_shifted_evenTorus_cluster hφ hρ
  intro ι c μ hc hstat hdecomp i hci
  have hmix : IsMaxEntropyColoringLaw boxTopologicalEntropy
      (probabilityTsumMix c μ hc) := by
    rw [hdecomp]
    exact hmax
  have hcomponent := isMaxEntropyColoringLaw_component_of_probabilityTsumMix
    μ hc hstat hmix hci
  exact ⟨hcomponent, tendsto_boxEntropyDensity_of_isMaxEntropyColoringLaw hcomponent⟩

/-- The honest infinite weights `2^{-(n+1)}` on `ℕ`. -/
def geometricWeight (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ (n + 1)

lemma hasSum_geometricWeight : HasSum geometricWeight 1 := by
  have hr : (2⁻¹ : ℝ≥0) < 1 := by norm_num
  have h := (NNReal.hasSum_geometric hr).mul_left (2⁻¹ : ℝ≥0)
  have hsum : (2⁻¹ : ℝ≥0) * (1 - 2⁻¹)⁻¹ = 1 := by
    rw [show (1 : ℝ≥0) - 2⁻¹ = 2⁻¹ by
      apply NNReal.eq
      rw [NNReal.coe_sub (by norm_num : (2⁻¹ : ℝ≥0) ≤ 1)]
      norm_num]
    exact mul_inv_cancel₀ (by norm_num)
  rw [hsum] at h
  apply h.congr_fun
  intro n
  simp [geometricWeight, pow_succ, mul_comm]

lemma geometricWeight_pos (n : ℕ) : 0 < geometricWeight n := by
  exact pow_pos (by norm_num) _

/-- Exact reconstruction for a constant infinite geometric mixture. -/
theorem probabilityTsumMix_geometric_const
    {α : Type*} [MeasurableSpace α] (μ : ProbabilityMeasure α) :
    probabilityTsumMix geometricWeight (fun _ => μ) hasSum_geometricWeight = μ :=
  probabilityTsumMix_const μ hasSum_geometricWeight

/-- The geometric client also passes the positive-weight antecedent of the
component theorem at every index. -/
lemma geometricWeight_index_zero_pos : 0 < geometricWeight 0 := geometricWeight_pos 0

end
end SquareIce.TorusLimit.M7.CountableComponentClient
