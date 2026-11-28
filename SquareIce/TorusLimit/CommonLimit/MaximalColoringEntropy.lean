import SquareIce.TorusLimit.CommonLimit.ColoringCompact

/-!
# Maximal finite-box entropy and uniqueness of colouring weak limits

`IsMaxEntropyColoringLaw` records genuine native stationarity and the fixed-box
entropy lower bound proved by the grid argument.  The external uniqueness
input compares two such laws; it does not compare preselected arrow limits.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Fixed-box maximal-entropy interface for a proper-colouring law. -/
def IsMaxEntropyColoringLaw (htop : ℝ) (μ : ProbabilityMeasure ProperColoring) : Prop :=
  (∀ z, MeasurePreserving (nativeColorTranslate z)
    (μ : Measure ProperColoring) (μ : Measure ProperColoring)) ∧
  ∀ m, htop ≤ probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2

/-- Sourced external input from Ray--Spinka, page 2: uniqueness of the
maximal-entropy proper three-colouring law, following their references to
Sheffield, *Random Surfaces* (2005), and Chandgotia--Peled--Sheffield--Tassy,
arXiv:1810.10124, with the minor additional arguments noted there. -/
structure MaxEntropyColoringUniquenessInput (htop : ℝ) : Type where
  eq_of_isMaxEntropyColoringLaw {μ ν : ProbabilityMeasure ProperColoring} :
    IsMaxEntropyColoringLaw htop μ → IsMaxEntropyColoringLaw htop ν → μ = ν

/-- Every weak cluster satisfying the actual finite lower package has the
maximal-entropy interface, including genuine stationarity of the limit. -/
theorem isMaxEntropyColoringLaw_of_cluster
    {ν : ℕ → ProbabilityMeasure ProperColoring} {μ : ProbabilityMeasure ProperColoring}
    {φ : ℕ → ℕ} {n : ℕ → ℕ} {L : ℕ → ℝ} {htop : ℝ}
    (hφ : StrictMono φ) (hlim : Tendsto (ν ∘ φ) atTop (𝓝 μ))
    (hn : Tendsto n atTop atTop)
    (hstat : ∀ k z, MeasurePreserving (nativeColorTranslate z)
      (ν k : Measure ProperColoring) (ν k : Measure ProperColoring))
    (hL : ∀ k, L k ≤ probabilityEntropy (boxLaw (ν k) (n k)))
    (hLlim : Tendsto (fun k => L k / (((n k + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 htop)) :
    IsMaxEntropyColoringLaw htop μ := by
  constructor
  · intro z
    exact measurePreserving_nativeColorTranslate_of_cluster hlim z hstat
  · intro m
    apply entropyTop_le_probabilityEntropy_boxLaw_div_of_cluster (μ)
      (ν := ν ∘ φ)
      (n := n ∘ φ)
      (q := fun k => (n (φ k) + 1) / (m + 1))
      (r := fun k => (n (φ k) + 1) % (m + 1))
      (L := L ∘ φ)
    · exact hn.comp hφ.tendsto_atTop
    · intro k
      simpa only [Nat.mul_comm, Function.comp_def] using
        Nat.div_add_mod (n (φ k) + 1) (m + 1)
    · intro k
      exact Nat.mod_lt _ (Nat.succ_pos m)
    · intro k z
      exact hstat (φ k) z
    · exact hlim
    · intro k
      exact hL (φ k)
    · simpa only [Function.comp_def] using hLlim.comp hφ.tendsto_atTop

/-- A full weak limit is a cluster with identity subsequence. -/
theorem isMaxEntropyColoringLaw_of_tendsto
    {ν : ℕ → ProbabilityMeasure ProperColoring} {μ : ProbabilityMeasure ProperColoring}
    {n : ℕ → ℕ} {L : ℕ → ℝ} {htop : ℝ}
    (hlim : Tendsto ν atTop (𝓝 μ)) (hn : Tendsto n atTop atTop)
    (hstat : ∀ k z, MeasurePreserving (nativeColorTranslate z)
      (ν k : Measure ProperColoring) (ν k : Measure ProperColoring))
    (hL : ∀ k, L k ≤ probabilityEntropy (boxLaw (ν k) (n k)))
    (hLlim : Tendsto (fun k => L k / (((n k + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 htop)) :
    IsMaxEntropyColoringLaw htop μ := by
  apply isMaxEntropyColoringLaw_of_cluster (φ := id) strictMono_id
  · simpa only [Function.comp_id] using hlim
  · exact hn
  · exact hstat
  · exact hL
  · exact hLlim

/-- Compactness plus maximal-entropy uniqueness gives a maximal full limit;
there is no assumption that the original sequence was complete in advance. -/
theorem exists_isMaxEntropyColoringLaw_and_tendsto
    {ν : ℕ → ProbabilityMeasure ProperColoring} {n : ℕ → ℕ}
    {L : ℕ → ℝ} {htop : ℝ} (U : MaxEntropyColoringUniquenessInput htop)
    (hn : Tendsto n atTop atTop)
    (hstat : ∀ k z, MeasurePreserving (nativeColorTranslate z)
      (ν k : Measure ProperColoring) (ν k : Measure ProperColoring))
    (hL : ∀ k, L k ≤ probabilityEntropy (boxLaw (ν k) (n k)))
    (hLlim : Tendsto (fun k => L k / (((n k + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 htop)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw htop μ ∧ Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨μ, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq ν
  have hmax := isMaxEntropyColoringLaw_of_cluster hφ hlim hn hstat hL hLlim
  refine ⟨μ, hmax, ?_⟩
  apply tendsto_of_cluster_eq ν μ
  intro ρ ψ hψ hρlim
  have hmaxρ := isMaxEntropyColoringLaw_of_cluster hψ hρlim hn hstat hL hLlim
  exact U.eq_of_isMaxEntropyColoringLaw hmaxρ hmax


end
end SquareIce.TorusLimit.M7
