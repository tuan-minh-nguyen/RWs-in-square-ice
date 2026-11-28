/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeTiledTrialU4
import SquareIce.InfiniteVolume.NativeN4DyadicBudget
import SquareIce.InfiniteVolume.NativeAugmentedBoundedDirectPrimal

/-!
# Common-scale native omitted tails at the actual dyadic cutoff

The native second- and fourth-moment estimates use different geometric rates.
At arm exponent at least twenty-six, however, the fourth-moment rate is at
most one half.  Consequently the single scale condition `r*s^2 ≤ 2^N`
discharges both native omitted-stream budgets at the *same supplied* cutoff
`N` and cumulative-cutoff dictionary.

The response theorem then supplies square-cell `hU4` by the existing native
Poincare/moment argument.  Its only remaining cell-statistical premise is the
literal `celiso` identity; the actual radius/crossing interface and the
finite-range cumulative-cutoff dictionary are unchanged.  This is a reduced
common-scale `celmass2` fragment, not a proof of `celall`, of changing-field
`celiso`, or of the physical small-mass logarithm.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2Response.DyadicCutoff

open SquareIce SquareIce.Environment CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid
open FiniteCell.Response FiniteCell.Response.Grid
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.Analysis
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4

noncomputable section

local instance m7OffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance m7NativeJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Both literal native omitted-stream budgets at one supplied dyadic cutoff.
The scale hypothesis is the actual second-moment condition.  In the source
regime `26 ≤ beta` it also implies the fourth-moment inverse-rate condition,
so no change of cutoff or of finite-range dictionary is made. -/
theorem celmass2_hN2_hN4_of_dyadic_scale_of_twentySix_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 26 ≤ E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {ν r s d : ℝ} (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (htailScale : r * s ^ 2 ≤ (2 : ℝ) ^ N) :
    (4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      (40 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      nativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := by
  have hβ18 : 18 < E.beta := by linarith
  have hβ14 : 14 ≤ E.beta := by linarith
  have hweight := datumWeight_sq_le_ten hp
  have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
    dyadicIncrementSecondFactor_nonneg E.beta
  have hC2 : 4 * datumWeight p ^ 2 * dyadicIncrementSecondFactor E.beta ≤
      40 * dyadicIncrementSecondFactor E.beta := by
    calc
      _ ≤ 4 * 10 * dyadicIncrementSecondFactor E.beta := by
        nlinarith [mul_le_mul_of_nonneg_right hweight hF]
      _ = _ := by ring
  have hN2 : 4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      (40 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) :=
    celmass2_hN2_of_dyadic_scale D E hradius hβ14 N G C p hr hs hd
      htailScale hC2
  let q := dyadicIncrementFourthRate E.beta
  have hq : 0 < q := dyadicIncrementFourthRate_pos E.beta
  have hqhalf : q ≤ (1 / 2 : ℝ) := by
    rw [show q = (2 : ℝ) ^ ((18 - E.beta) / 8) from
      dyadicIncrementFourthRate_eq_two_rpow E.beta]
    calc
      (2 : ℝ) ^ ((18 - E.beta) / 8) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hqinv : (2 : ℝ) ≤ q⁻¹ := by
    have h := (inv_le_inv₀ (show 0 < (1 / 2 : ℝ) by norm_num) hq).2 hqhalf
    norm_num at h
    exact h
  have hqpow : (2 : ℝ) ^ N ≤ (q⁻¹) ^ N :=
    pow_le_pow_left₀ (by norm_num) hqinv N
  have hfourthScale : r * s ^ 2 ≤ (q⁻¹) ^ N := htailScale.trans hqpow
  have hN4 : (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      nativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹) :=
    celmass2_hN4_of_rate_scale D E hradius hβ18 N G C hν hr hs hd
      hfourthScale le_rfl
  exact ⟨hN2, hN4⟩

/-- Both omitted-stream budgets on the canonical native checkerboard-phase
field.  There is no finite-range field or separately supplied path dictionary:
the field and all three path identities are the actual finite dyadic ones
constructed from `hfinite`.  The fair-phase/product carrier, all component
finiteness quantifiers and radius law are retained. -/
theorem nativePhase_celmass2_hN2_hN4_of_dyadic_scale_of_twentySix_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 26 ≤ E.beta)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {ν r s d : ℝ} (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (htailScale : r * s ^ 2 ≤ (2 : ℝ) ^ N) :
    (4 * (r * s * augmentedCelmass2N2xi D E hradius (by linarith : 10 < E.beta)
      N (cumulativeAugmentedFaceField D hfinite N)
      (nativeAugmentedCumulativeCutoffDictionary D hfinite N)
      (FiniteCell.pair p (s • p))) ^ 2 ≤
        (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * phaseCelmass2N4 D E hradius (by linarith : 18 < E.beta)
      N (cumulativeNormalizedPhaseField D hfinite N)
      (nativePhaseCumulativeCutoffDictionary D hfinite N)) ^ 2 ≤
        phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := by
  have hβ18 : 18 < E.beta := by linarith
  have hβ14 : 14 ≤ E.beta := by linarith
  have hweight := datumWeight_sq_le_ten hp
  have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
    dyadicIncrementSecondFactor_nonneg E.beta
  have hC2 : 16 * datumWeight p ^ 2 * dyadicIncrementSecondFactor E.beta ≤
      160 * dyadicIncrementSecondFactor E.beta := by
    calc
      _ ≤ 16 * 10 * dyadicIncrementSecondFactor E.beta := by
        nlinarith [mul_le_mul_of_nonneg_right hweight hF]
      _ = _ := by ring
  have hN2raw := augmentedCelmass2_hN2_of_dyadic_scale D E hradius hβ14 N
    (cumulativeNormalizedPhaseField D hfinite N)
    (nativePhaseCumulativeCutoffDictionary D hfinite N)
    (FiniteCell.pair p (s • p)) hr hs hd htailScale hC2
  have hN2 : 4 * (r * s * augmentedCelmass2N2xi D E hradius
      (by linarith : 10 < E.beta) N (cumulativeAugmentedFaceField D hfinite N)
      (nativeAugmentedCumulativeCutoffDictionary D hfinite N)
      (FiniteCell.pair p (s • p))) ^ 2 ≤
        (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by
    simpa only [cumulativeAugmentedFaceField,
      nativeAugmentedCumulativeCutoffDictionary] using hN2raw
  let q := dyadicIncrementFourthRate E.beta
  have hq : 0 < q := dyadicIncrementFourthRate_pos E.beta
  have hqhalf : q ≤ (1 / 2 : ℝ) := by
    rw [show q = (2 : ℝ) ^ ((18 - E.beta) / 8) from
      dyadicIncrementFourthRate_eq_two_rpow E.beta]
    calc
      (2 : ℝ) ^ ((18 - E.beta) / 8) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hqinv : (2 : ℝ) ≤ q⁻¹ := by
    have h := (inv_le_inv₀ (show 0 < (1 / 2 : ℝ) by norm_num) hq).2 hqhalf
    norm_num at h
    exact h
  have hqpow : (2 : ℝ) ^ N ≤ (q⁻¹) ^ N :=
    pow_le_pow_left₀ (by norm_num) hqinv N
  have hfourthScale : r * s ^ 2 ≤ (q⁻¹) ^ N := htailScale.trans hqpow
  have hN4 : (256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ18 N
      (cumulativeNormalizedPhaseField D hfinite N)
      (nativePhaseCumulativeCutoffDictionary D hfinite N)) ^ 2 ≤
        phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹) :=
    phaseCelmass2_hN4_of_rate_scale D E hradius hβ18 N
      (cumulativeNormalizedPhaseField D hfinite N)
      (nativePhaseCumulativeCutoffDictionary D hfinite N)
      hν hr hs hd hfourthScale le_rfl
  exact ⟨hN2, hN4⟩

/-- Reduced common-scale `celmass2` comparison at an actual native dyadic
cutoff.  Unlike the earlier native response assembly, the nonlocal `hU4`,
`hN2`, and `hN4` estimates are not premises: the first is proved for square
cells and the latter two follow from `htailScale` on the same dictionary. -/
theorem abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_of_dyadic_native_cutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 26 ≤ E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (hνs : ν ≤ s) (hs : 1 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda r : ℝ} (hlambda : 0 < lambda) (hr : 0 < r)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (htailScale : r * s ^ 2 ≤ (2 : ℝ) ^ N)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |D.scaledMassiveResponse hν.le hlambda
        (D.driftXi (fun i => (WithLp.fst (FiniteCell.pair p (s • p))).ofLp i)) -
      (s - ν)| ≤
      (1 + 2 * (2 * ν⁻¹) +
        (4 * (2 * ν⁻¹) + 8 +
          (4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G)) *
            nativeFourthBudgetConstant ν E.beta +
            40 * dyadicIncrementSecondFactor E.beta) +
        2 * Real.sqrt (((2 + ν) * (2 * ν⁻¹)) *
          (4 * (2 * ν⁻¹) + 8 +
            (4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G)) *
              nativeFourthBudgetConstant ν E.beta +
              40 * dyadicIncrementSecondFactor E.beta))) *
        (s * Real.sqrt d + 1) := by
  have hβ18 : 18 < E.beta := by linarith
  obtain ⟨hN2, hN4⟩ := celmass2_hN2_hN4_of_dyadic_scale_of_twentySix_le
    D E hradius hβ N G C p hp hν hr hs hd htailScale
  exact abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_nativeU4
    D G U ν hν hνs hs hd hd1 p hp hlambda hr hscale hmr hsquare
    (nativeFourthBudgetConstant_nonneg hν hβ18)
    (mul_nonneg (by norm_num) (dyadicIncrementSecondFactor_nonneg E.beta))
    hN4 hN2 hceliso

/-- Direct mass and full omitted-stream budget on the canonical native
phase/AE cumulative field.  The `N2` and `N4` amplitudes are evaluated on
that field rather than introduced as free real hypotheses.  The remaining
`hG` premise is exactly the direct cell-gradient statistic needed by the
Poincare step.  This is a residual-channel estimate, not a physical response
or changing-cell contraction theorem. -/
theorem nativeAugmentedDirect_mass_add_dualStream_le_commonScale_of_dyadic_cutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 26 ≤ E.beta)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    {s d lambda r CG : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (hCG : 0 ≤ CG)
    (hG : (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
        (FiniteCell.pair p (s • p)))‖ ^ 2
        ∂(law D).prod (offsetLaw U)) ≤ CG * s)
    (htailScale : r * s ^ 2 ≤ (2 : ℝ) ^ N) :
    4 * lambda * (∫ a, augmentedTiledPotentialValue
        (cumulativeAugmentedFaceField D hfinite N) U ν hν
        (FiniteCell.pair p (s • p)) a 0 ^ 2 ∂(law D).prod (offsetLaw U)) +
      (8 * (((4 * Real.sqrt 2 * phaseCelmass2N4 D E hradius
          (by linarith : 18 < E.beta) N (cumulativeNormalizedPhaseField D hfinite N)
          (nativePhaseCumulativeCutoffDictionary D hfinite N) *
        ‖augmentedTiledPotentialL4 (cumulativeAugmentedFaceField D hfinite N)
          U ν hν (FiniteCell.pair p (s • p)) 0
          (μ := (law D).prod (offsetLaw U))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * (augmentedCelmass2N2xi D E hradius
          (by linarith : 10 < E.beta) N (cumulativeAugmentedFaceField D hfinite N)
          (nativeAugmentedCumulativeCutoffDictionary D hfinite N)
          (FiniteCell.pair p (s • p))) ^ 2)) ≤
    (4 * CG +
      (4 * correctorGradientConstant ν (cumulativeAugmentedFaceField D hfinite N).bound) *
        phaseNativeFourthBudgetConstant ν E.beta +
      160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by
  obtain ⟨hN2, hN4⟩ := nativePhase_celmass2_hN2_hN4_of_dyadic_scale_of_twentySix_le
    D E hradius hβ hfinite N p hp hν hr hs hd htailScale
  exact augmentedDirect_mass_add_dualStream_le_commonScale_of_cellGradient
    D (cumulativeAugmentedFaceField D hfinite N) U ν hν hlambda hr hs hd
    hscale hmr hsquare p hp hCG hG hN4 hN2

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2Response.DyadicCutoff
