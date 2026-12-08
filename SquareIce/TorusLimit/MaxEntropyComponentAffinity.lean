import SquareIce.TorusLimit.MaxEntropyExtremality
import SquareIce.TorusLimit.CommonLimitConstruction
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

set_option autoImplicit false
set_option warningAsError true

/-!
# Component maximality from bounded mixture-label entropy

A finite mixture loses at most the entropy of its binary label when its two
component entropies are known. At the intended topological entropy scale this
upgrades the existing grid argument to component maximality: an interior
mixture is maximal only when both stationary components are maximal.
-/

open scoped BigOperators ENNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment
open unitInterval

namespace SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- The joint law of a binary mixture label and its sampled atom. -/
def mixtureLabelMass {α : Type*} [Fintype α] (p : ℝ) (u v : α → ℝ) :
    Bool × α → ℝ
  | (false, a) => p * u a
  | (true, a) => (1 - p) * v a

lemma mixtureLabelMass_nonneg {α : Type*} [Fintype α] {p : ℝ}
    {u v : α → ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (b : Bool × α) :
    0 ≤ mixtureLabelMass p u v b := by
  rcases b with ⟨(_ | _), a⟩
  · exact mul_nonneg hp₀ (hu a)
  · exact mul_nonneg (sub_nonneg.mpr hp₁) (hv a)

lemma marginalMass_mixtureLabelMass_snd {α : Type*} [Fintype α] (p : ℝ)
    (u v : α → ℝ) (a : α) :
    marginalMass (mixtureLabelMass p u v) Prod.snd a = p * u a + (1 - p) * v a := by
  classical
  unfold marginalMass
  rw [show (Finset.univ.filter fun b : Bool × α => b.2 = a) =
      {(false, a), (true, a)} by
    ext b
    rcases b with ⟨(_ | _), b⟩ <;> simp]
  simp [mixtureLabelMass]

/-- The exact chain-rule entropy of the labelled mixture. -/
lemma entropy_mixtureLabelMass {α : Type*} [Fintype α] (p : ℝ)
    {u v : α → ℝ} (hu : ∑ a, u a = 1) (hv : ∑ a, v a = 1) :
    entropy (mixtureLabelMass p u v) =
      p * entropy u + (1 - p) * entropy v + Real.binEntropy p := by
  unfold entropy
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [mixtureLabelMass, Real.negMulLog_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, hu, hv]
  simp only [one_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

end
end SquareIce.TorusLimit.FiniteEntropy

namespace SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Forgetting a binary mixture label costs exactly its conditional entropy;
in particular, mixture entropy is bounded by component entropy plus the binary
label entropy.  Endpoint weights are included. -/
theorem probabilityEntropy_probabilityMix_le_add_binEntropy
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : I) (μ ν : ProbabilityMeasure α) :
    probabilityEntropy (probabilityMix p μ ν) ≤
      (p : ℝ) * probabilityEntropy μ + (1 - (p : ℝ)) * probabilityEntropy ν +
        Real.binEntropy (p : ℝ) := by
  have hnonneg : ∀ b, 0 ≤ mixtureLabelMass (p : ℝ)
      (measureMass μ) (measureMass ν) b :=
    mixtureLabelMass_nonneg p.2.1 p.2.2 (measureMass_nonneg μ) (measureMass_nonneg ν)
  have h := entropy_marginalMass_le hnonneg Prod.snd
  rw [entropy_mixtureLabelMass (p : ℝ) (sum_measureMass μ) (sum_measureMass ν)] at h
  have hm : marginalMass (mixtureLabelMass (p : ℝ) (measureMass μ) (measureMass ν))
      Prod.snd = measureMass (probabilityMix p μ ν) := by
    funext a
    rw [marginalMass_mixtureLabelMass_snd, measureMass_probabilityMix]
  rw [hm] at h
  exact h

/-- The binary label contributes at most `log 2`, uniformly in the finite
state space and in both mixture laws. -/
theorem probabilityEntropy_probabilityMix_le_add_log_two
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : I) (μ ν : ProbabilityMeasure α) :
    probabilityEntropy (probabilityMix p μ ν) ≤
      (p : ℝ) * probabilityEntropy μ + (1 - (p : ℝ)) * probabilityEntropy ν +
        Real.log 2 := by
  have h := probabilityEntropy_probabilityMix_le_add_binEntropy p μ ν
  have hb : Real.binEntropy (p : ℝ) ≤ Real.log 2 := Real.binEntropy_le_log_two
  linarith

end
end SquareIce.TorusLimit.FiniteEntropy

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

lemma tendsto_of_weighted_entropy_comparison
    {a b r e : ℕ → ℝ} {p h : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hmix : ∀ m, h ≤ p * a m + (1 - p) * b m + e m)
    (ha : ∀ m, a m ≤ r m) (hb : ∀ m, b m ≤ r m)
    (hr : Tendsto r atTop (𝓝 h)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 h) := by
  let l : ℕ → ℝ := fun m => (h - (1 - p) * r m - e m) / p
  have hla : Tendsto l atTop (𝓝 ((h - (1 - p) * h - 0) / p)) :=
    ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul hr))).sub he).div_const p
  have hl : Tendsto l atTop (𝓝 h) := by
    have heq : (h - (1 - p) * h - 0) / p = h := by
      field_simp [hp.ne']
      ring
    rw [heq] at hla
    exact hla
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr
  · intro m
    dsimp only [l]
    apply (div_le_iff₀ hp).2
    have hmixm := hmix m
    have hbm := mul_le_mul_of_nonneg_left (hb m) (sub_nonneg.mpr hp₁)
    nlinarith
  · exact ha

lemma boxEntropy_div_le_boxEntropyRatio (μ : ProbabilityMeasure ProperColoring)
    (m : ℕ) :
    probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ boxEntropyRatio m := by
  have h := div_le_div_of_nonneg_right (probabilityEntropy_boxLaw_le_log_card μ m)
    (sq_nonneg (((m + 1 : ℕ) : ℝ)))
  simpa only [boxEntropyRatio, boxLogCount, Nat.cast_add, Nat.cast_one] using h

lemma tendsto_log_two_div_volume :
    Tendsto (fun m : ℕ => Real.log 2 / (((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
  have hn : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) hn)
  have hV : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hN
  exact hV.const_div_atTop (Real.log 2)

end
end SquareIce.TorusLimit.M7

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- A stationary law whose finite-box entropy densities converge to the actual
box-count topological entropy has every fixed-box lower bound in the existing
maximal-colouring interface.  The proof is the stationary Euclidean-grid
comparison, with the law used as a constant weakly convergent sequence. -/
theorem isMaxEntropyColoringLaw_of_boxEntropyDensity
    {μ : ProbabilityMeasure ProperColoring}
    (hstat : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (hdensity : Tendsto
      (fun m => probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2)
      atTop (𝓝 boxTopologicalEntropy)) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy μ := by
  refine ⟨hstat, fun m => ?_⟩
  apply entropyTop_le_probabilityEntropy_boxLaw_div_of_cluster
    (ν := fun _ : ℕ => μ) (νlim := μ) (n := fun k => k)
    (q := fun k => (k + 1) / (m + 1)) (r := fun k => (k + 1) % (m + 1))
    (L := fun k => probabilityEntropy (boxLaw μ k))
  · exact tendsto_id
  · intro k
    simpa only [Nat.mul_comm] using Nat.div_add_mod (k + 1) (m + 1)
  · intro k
    exact Nat.mod_lt _ (Nat.succ_pos m)
  · intro k z
    exact hstat z
  · exact tendsto_const_nhds
  · intro k
    exact le_rfl
  · exact hdensity

/-- Both components of a maximal interior binary mixture have the intended
entropy density.  Only the maximal mixture is assumed; neither component
maximality, uniqueness nor extremality is assumed. -/
theorem tendsto_boxEntropyDensity_of_isMaxEntropyColoringLaw_probabilityMix
    {μ ν : ProbabilityMeasure ProperColoring} (p : I)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hmix : IsMaxEntropyColoringLaw boxTopologicalEntropy (probabilityMix p μ ν)) :
    Tendsto (fun m => probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2)
        atTop (𝓝 boxTopologicalEntropy) ∧
      Tendsto (fun m => probabilityEntropy (boxLaw ν m) / (((m + 1 : ℕ) : ℝ)) ^ 2)
        atTop (𝓝 boxTopologicalEntropy) := by
  have hcomparison (m : ℕ) : boxTopologicalEntropy ≤
      (p : ℝ) * (probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2) +
        (1 - (p : ℝ)) *
          (probabilityEntropy (boxLaw ν m) / (((m + 1 : ℕ) : ℝ)) ^ 2) +
        Real.log 2 / (((m + 1 : ℕ) : ℝ)) ^ 2 := by
    have hup := probabilityEntropy_probabilityMix_le_add_log_two p (boxLaw μ m) (boxLaw ν m)
    rw [← boxLaw_probabilityMix] at hup
    calc
      boxTopologicalEntropy ≤
          probabilityEntropy (boxLaw (probabilityMix p μ ν) m) /
            (((m + 1 : ℕ) : ℝ)) ^ 2 := hmix.2 m
      _ ≤ ((p : ℝ) * probabilityEntropy (boxLaw μ m) +
          (1 - (p : ℝ)) * probabilityEntropy (boxLaw ν m) + Real.log 2) /
            (((m + 1 : ℕ) : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hup (sq_nonneg _)
      _ = _ := by ring
  have hleft := tendsto_of_weighted_entropy_comparison
    (a := fun m => probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2)
    (b := fun m => probabilityEntropy (boxLaw ν m) / (((m + 1 : ℕ) : ℝ)) ^ 2)
    (r := boxEntropyRatio)
    (e := fun m => Real.log 2 / (((m + 1 : ℕ) : ℝ)) ^ 2)
    (p := (p : ℝ)) (h := boxTopologicalEntropy) hp₀ hp₁.le hcomparison
    (boxEntropy_div_le_boxEntropyRatio μ) (boxEntropy_div_le_boxEntropyRatio ν)
    tendsto_boxEntropyRatio tendsto_log_two_div_volume
  have hright := tendsto_of_weighted_entropy_comparison
    (a := fun m => probabilityEntropy (boxLaw ν m) / (((m + 1 : ℕ) : ℝ)) ^ 2)
    (b := fun m => probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2)
    (r := boxEntropyRatio)
    (e := fun m => Real.log 2 / (((m + 1 : ℕ) : ℝ)) ^ 2)
    (p := 1 - (p : ℝ)) (h := boxTopologicalEntropy) (by linarith) (by linarith)
    (fun m => by
      have h := hcomparison m
      nlinarith)
    (boxEntropy_div_le_boxEntropyRatio ν) (boxEntropy_div_le_boxEntropyRatio μ)
    tendsto_boxEntropyRatio tendsto_log_two_div_volume
  exact ⟨hleft, hright⟩

/-- **Component maximality at the intended entropy.**  This discharges the
previously abstract binary-component input for `boxTopologicalEntropy`.  Its
proof uses finite label entropy and the actual stationary proper-colouring
box-count/grid bounds, not an assumption that maxima are extremal. -/
theorem maximalStationaryMixtureComponents_boxTopologicalEntropy :
    MaximalStationaryMixtureComponents boxTopologicalEntropy := by
  intro μ ν hμ hν p hp₀ hp₁ hmix
  obtain ⟨hμdensity, hνdensity⟩ :=
    tendsto_boxEntropyDensity_of_isMaxEntropyColoringLaw_probabilityMix
      p hp₀ hp₁ hmix
  exact ⟨isMaxEntropyColoringLaw_of_boxEntropyDensity hμ hμdensity,
    isMaxEntropyColoringLaw_of_boxEntropyDensity hν hνdensity⟩

/-- At the intended entropy, maximal-law extremality and the literal
uniqueness input are now equivalent without a separate component-maximality
premise.  Neither side is asserted. -/
theorem maximal_extremality_iff_nonempty_uniquenessInput_boxTopologicalEntropy :
    (∀ ρ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw boxTopologicalEntropy ρ →
        IsExtremalStationaryColoringLaw ρ) ↔
      Nonempty (MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :=
  maximal_extremality_iff_nonempty_uniquenessInput_of_components
    boxTopologicalEntropy maximalStationaryMixtureComponents_boxTopologicalEntropy

/-- The reverse implication in the intended equivalence, exposed separately
for clients which already have the sourced uniqueness input. -/
theorem isExtremalStationaryColoringLaw_of_uniqueness_boxTopologicalEntropy
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {ρ : ProbabilityMeasure ProperColoring}
    (hρ : IsMaxEntropyColoringLaw boxTopologicalEntropy ρ) :
    IsExtremalStationaryColoringLaw ρ :=
  isExtremalStationaryColoringLaw_of_uniqueness_of_components U
    maximalStationaryMixtureComponents_boxTopologicalEntropy hρ

end
end SquareIce.TorusLimit.M7
