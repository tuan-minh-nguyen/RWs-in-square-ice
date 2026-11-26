/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.NativeNormalizedOmittedL2Tail
import SquareIce.Components.ComponentNormalizedProtectiveTailClient

/-!
# Nonzero square-ice client of the native normalized `L²` increment

The sixteen-environment four-torus translation orbit has twelve samples where
the marked component is a singleton. In the other four its radius is too large
for the strict `1/2,1]` band. Hence the normalized increment at the marked seed
has second moment `3/4`, exactly, and the corresponding Hilbert-space element
is nonzero. This is a fixed-model non-vacuity check, not a tail or QIP claim.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client

open SquareIce Components InfiniteVolume ComponentBandBridge ComponentNormalized
open SquareIce.FiniteOrbitExample
open SquareIce.Environment.Torus
open ProtectiveTail
open NativeOmittedL2

noncomputable section

/-- On an exceptional non-singleton sample the marked component is too large
for the strict band at either endpoint, so the normalized value vanishes. -/
theorem normalizedValue_sample_zero_of_nonSingleton {z : Vertex 4}
    (hz : nonSingleton z) (x : Lattice) :
    AEActualBandData.normalizedValue actualBand x (sampleEnv z) = 0 := by
  obtain ⟨w, hw, hne⟩ := exists_ne_mem_of_nonSingleton hz
  let hC := component_finite_sampleEnv z
  have hr : 1 < dualRadius (normalizedHeight (sampleEnv z)) seed hC := by
    apply SingletonComponent.one_lt_dualRadius_of_mem_ne odd_seed hC
    · rwa [normalizedHeight_sampleEnv]
    · exact hne
  have hnot : ¬ actualBand.IsActiveAt () x (sampleEnv z) := by
    rintro ⟨hC', hp, hlow, hupp⟩
    change dualRadius (normalizedHeight (sampleEnv z)) seed hC' ≤
      2 * (1 / 2 : ℝ) at hupp
    have hr' : 1 < dualRadius (normalizedHeight (sampleEnv z)) seed hC' := by
      apply SingletonComponent.one_lt_dualRadius_of_mem_ne odd_seed hC'
      · rwa [normalizedHeight_sampleEnv]
      · exact hne
    norm_num at hupp
    linarith
  have hempty : actualBand.components x (sampleEnv z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi0 : i = () := Subsingleton.elim i ()
    subst i
    exact hnot (actualBand.mem_components.mp hi)
  rw [AEActualBandData.normalizedValue, hempty]
  simp

/-- Pointwise normalized increment squares on all sixteen orbit samples. -/
theorem normalizedIncrement_sample_sq_all (z : Vertex 4) :
    normalizedIncrement actualBand seed (sampleEnv z) ^ 2 =
      if nonSingleton z then 0 else 1 := by
  by_cases hz : nonSingleton z
  · rw [if_pos hz]
    unfold normalizedIncrement
    rw [normalizedValue_sample_zero_of_nonSingleton hz,
      normalizedValue_sample_zero_of_nonSingleton hz]
    norm_num
  · rw [if_neg hz]
    exact ProtectiveTailClient.normalizedIncrement_sample_sq hz

/-- The exact physical second moment on the actual square-ice orbit. -/
theorem integral_normalizedIncrement_actualBand_sq :
    (∫ ω, normalizedIncrement actualBand seed ω ^ 2 ∂model.π) = 3 / 4 := by
  change (∫ ω, normalizedIncrement actualBand seed ω ^ 2 ∂orbitMeasure) = 3 / 4
  have hm : AEStronglyMeasurable (fun ω : Environment =>
      normalizedIncrement actualBand seed ω ^ 2) orbitMeasure :=
    ((measurable_normalizedIncrement actualBand seed).pow_const 2).aestronglyMeasurable
  rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable hm]
  unfold orbitUniform
  rw [TorusLimit.integral_uniformPmfMeasure]
  simp_rw [normalizedIncrement_sample_sq_all]
  have hcount : (∑ z : Vertex 4, if nonSingleton z then 0 else 1) = (12 : ℕ) := by
    decide +kernel
  norm_cast at hcount ⊢
  rw [hcount]
  norm_num

/-- The native Hilbert-space increment has exact nonzero squared norm. -/
theorem norm_normalizedIncrementLp_actualBand_sq :
    ‖normalizedIncrementLp actualBand seed‖ ^ 2 = 3 / 4 := by
  rw [norm_normalizedIncrementLp_sq, integral_normalizedIncrement_actualBand_sq]

/-- The actual normalized increment is a nonzero element of the native real
`L²` space. -/
theorem normalizedIncrementLp_actualBand_ne_zero :
    normalizedIncrementLp actualBand seed ≠ 0 := by
  intro hzero
  have hs := norm_normalizedIncrementLp_actualBand_sq
  rw [hzero] at hs
  norm_num at hs

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client

#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.normalizedValue_sample_zero_of_nonSingleton
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.normalizedIncrement_sample_sq_all
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.integral_normalizedIncrement_actualBand_sq
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.norm_normalizedIncrementLp_actualBand_sq
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.normalizedIncrementLp_actualBand_ne_zero

#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.normalizedValue_sample_zero_of_nonSingleton
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.normalizedIncrement_sample_sq_all
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.integral_normalizedIncrement_actualBand_sq
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.norm_normalizedIncrementLp_actualBand_sq
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2.Client.normalizedIncrementLp_actualBand_ne_zero
