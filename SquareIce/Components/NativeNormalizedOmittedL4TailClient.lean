/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.NativeNormalizedOmittedL4Tail
import SquareIce.Components.NativeNormalizedOmittedL2TailClient
import SquareIce.Components.ActualCrossingArmIncrementTailClient

/-!
# Nonzero and common-model clients of the native `L⁴` omitted tail

The exact sixteen-environment square-ice orbit has a nonzero native `L⁴`
increment, of fourth power `3/4`.  Independently, on any E1-compatible model
with the retained crossing-arm and radius interfaces, exponent nineteen gives
the common geometric reconstruction event and an absolutely summable actual
`L⁴` dyadic family.  Neither client inhabits an arm law or a radius interface,
and neither asserts the finite-range `celmass2N4` dictionary.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client

open Components InfiniteVolume ComponentBandBridge ComponentNormalized
open SquareIce.FiniteOrbitExample
open SquareIce.Environment.Torus
open ProtectiveTail
open NativeOmittedL2.Client
open NativeOmittedL4

noncomputable section

local instance nativeOmittedClientFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- Pointwise fourth powers on all sixteen square-ice orbit samples. -/
theorem normalizedIncrement_sample_four_all (z : Vertex 4) :
    normalizedIncrement actualBand seed (sampleEnv z) ^ 4 =
      if nonSingleton z then 0 else 1 := by
  calc
    normalizedIncrement actualBand seed (sampleEnv z) ^ 4 =
        (normalizedIncrement actualBand seed (sampleEnv z) ^ 2) ^ 2 := by ring
    _ = (if nonSingleton z then 0 else 1) ^ 2 := by
      rw [normalizedIncrement_sample_sq_all]
    _ = if nonSingleton z then 0 else 1 := by
      by_cases hz : nonSingleton z <;> simp [hz]

/-- The exact physical fourth moment on the actual square-ice orbit. -/
theorem integral_normalizedIncrement_actualBand_four :
    (∫ ω, normalizedIncrement actualBand seed ω ^ 4 ∂model.π) = 3 / 4 := by
  change (∫ ω, normalizedIncrement actualBand seed ω ^ 4 ∂orbitMeasure) = 3 / 4
  have hm : AEStronglyMeasurable (fun ω : Environment =>
      normalizedIncrement actualBand seed ω ^ 4) orbitMeasure :=
    ((measurable_normalizedIncrement actualBand seed).pow_const 4).aestronglyMeasurable
  rw [orbitMeasure, integral_map measurable_sampleEnv.aemeasurable hm]
  unfold orbitUniform
  rw [TorusLimit.integral_uniformPmfMeasure]
  simp_rw [normalizedIncrement_sample_four_all]
  have hcount : (∑ z : Vertex 4, if nonSingleton z then 0 else 1) = (12 : ℕ) := by
    decide +kernel
  norm_cast at hcount ⊢
  rw [hcount]
  norm_num

/-- The native `L⁴` increment has exact nonzero fourth power. -/
theorem norm_normalizedIncrementLp4_actualBand_pow_four :
    ‖normalizedIncrementLp4 actualBand seed‖ ^ 4 = 3 / 4 := by
  rw [norm_normalizedIncrementLp4_pow_four, integral_normalizedIncrement_actualBand_four]

/-- Non-vacuity of the new native real `L⁴` construction. -/
theorem normalizedIncrementLp4_actualBand_ne_zero :
    normalizedIncrementLp4 actualBand seed ≠ 0 := by
  intro hzero
  have hs := norm_normalizedIncrementLp4_actualBand_pow_four
  rw [hzero] at hs
  norm_num at hs

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client

namespace SquareIce.ComponentBandBridge.CompatibleO1.ActualOmittedL4Client

open Components InfiniteVolume ComponentBandBridge ComponentNormalized
open SquareIce.TorusLimit E1
open ProtectiveTail ProtectiveTail.ActualCrossingArm
open ProtectiveTail.NativeOmittedL4

noncomputable section

local instance nativeOmittedCompatibleFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- A common-model explicit-exponent client: the original AE finite-component
and exact height reconstruction event, the native pointwise `L⁴` majorant,
and absolute summability in the genuine real `L⁴` Banach space. -/
theorem balancedPlane_nineteen_commonGeometry_and_summable_L4
    (P : BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A) (hβ : A.beta = 19)
    (x : Lattice) :
    (∀ᵐ ω ∂P.model.π,
      (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
      (∀ {u v : Lattice} (p : ComponentFacePath u v),
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
          globalNormalizedPathSum ω p)) ∧
    (∀ j : ℕ,
      ‖dyadicIncrementLp4 P.model (actualOddFiniteField P.model A hradius) j x‖ ≤
        dyadicIncrementFourthFactor A.beta * (dyadicIncrementFourthRate A.beta) ^ j) ∧
    Summable (fun j => dyadicIncrementLp4 P.model
      (actualOddFiniteField P.model A hradius) j x) := by
  have hβ18 : 18 < A.beta := by rw [hβ]; norm_num
  have hβ8 : 8 < A.beta := by linarith
  refine ⟨?_, ?_, summable_dyadicIncrementLp4_of_crossingArmTails
    P.model A hradius hβ18 x⟩
  · filter_upwards [ae_allOddFacesFinite_of_crossingArmTails P.model A hradius] with ω hω
    refine ⟨hω, ?_⟩
    intro u v p
    exact height_sub_eq_globalNormalizedPathSum hω p
  · intro j
    exact norm_dyadicIncrementLp4_le_of_crossingArmTails P.model A hradius hβ8 x j

end
end SquareIce.ComponentBandBridge.CompatibleO1.ActualOmittedL4Client

#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client.normalizedIncrement_sample_four_all
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client.integral_normalizedIncrement_actualBand_four
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client.norm_normalizedIncrementLp4_actualBand_pow_four
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client.normalizedIncrementLp4_actualBand_ne_zero
#check @SquareIce.ComponentBandBridge.CompatibleO1.ActualOmittedL4Client.balancedPlane_nineteen_commonGeometry_and_summable_L4

#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client.normalizedIncrement_sample_four_all
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client.integral_normalizedIncrement_actualBand_four
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client.norm_normalizedIncrementLp4_actualBand_pow_four
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4.Client.normalizedIncrementLp4_actualBand_ne_zero
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.ActualOmittedL4Client.balancedPlane_nineteen_commonGeometry_and_summable_L4
