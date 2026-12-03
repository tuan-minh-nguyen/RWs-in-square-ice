import SquareIce.Analysis.O2NativeCelwideRegularizationBudgetClient

/-!
# A genuinely wide fixed-ratio native transverse client

This module removes the final large-window implication from the explicit
regularization-budget client.  A natural number of binary levels is selected
by a ceiling from the *computed* combined regularization/Dirichlet constant.
The conclusion remains at dyadic endpoints, with their exact logarithmic
length; no real-endpoint extension is asserted.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioLinearClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2NativeCelwideVariance
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.O2NativeCelwideLogAssemblyClient
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A natural number of binary levels wide enough to absorb the combined
regularization and Dirichlet error.  The ceiling is used literally; no
large-window hypothesis occurs in the statement. -/
theorem exists_fixedRatioWindowLevels {c C : ℝ} (hc : 0 < c) :
    ∃ d : ℕ, 2 * (c + C) ≤
      (c / Real.log 128) * ((d : ℝ) * Real.log 2) := by
  let x := 2 * (c + C) * Real.log 128 / (c * Real.log 2)
  let d := ⌈x⌉₊
  refine ⟨d, ?_⟩
  have hx : x ≤ (d : ℝ) := Nat.le_ceil x
  have hlog128 : 0 < Real.log 128 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfactor : 0 ≤ c * Real.log 2 / Real.log 128 := by positivity
  calc
    2 * (c + C) = x * (c * Real.log 2 / Real.log 128) := by
      dsimp only [x]
      field_simp [hc.ne', hlog2.ne', hlog128.ne']
    _ ≤ (d : ℝ) * (c * Real.log 2 / Real.log 128) :=
      mul_le_mul_of_nonneg_right hx hfactor
    _ = (c / Real.log 128) * ((d : ℝ) * Real.log 2) := by ring

/-- The no-large-window-premise native client.  Its only statistical input is
m1's uniform unaveraged ratio-128 shell lower bound.  The explicit averaging
radius is normalized from `N₀` onwards.  After fixing the actual native band
moment `K₀`, the proof chooses a dyadic terminal index whose logarithmic
window absorbs `combinedErrorConstant E.beta K₀ a`. -/
theorem exists_native_fixedRatio_transverse_linear_wide_client
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (a N₀ n : ℕ)
    (hN₀ : ∀ k ≥ N₀, 1 ≤ averagingRadius a k)
    (hn₀ : N₀ ≤ n) (hβ : 10 < E.beta)
    (c : ℝ) (hc : 0 < c)
    (hshell : ∀ m ≥ n, ∀ j < (m - n) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock n j,
        dyadicObservable D (actualOddFiniteField D E hradius) k‖ ^ 2) :
    ∃ m : ℕ, n ≤ m ∧
      let hfinite := actualOddFiniteField D E hradius
      let V := regularizedCutoff D hfinite (Finset.Ico n m)
        (explicitSupport a) (explicitWeights a)
      let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentOne D V)‖ ^ 2 +
        ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentTwo D V)‖ ^ 2
      let L := Real.log (dyadicScale m / dyadicScale n)
      ∃ K : ℝ, 0 < K ∧
        (c / (2 * Real.log 128)) * L ≤ P / 2 ∧
        P / 2 ≤ (2 * K / Real.log 2) * L := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨K₀, _hK₀, hmoment⟩ := exists_native_dyadic_secondMoment_bound
    D E hradius hcross S
  obtain ⟨d, hd⟩ := exists_fixedRatioWindowLevels
    (C := combinedErrorConstant E.beta K₀ a) hc
  let m := n + d
  have hnm : n ≤ m := by
    dsimp only [m]
    omega
  have hr : ∀ k ∈ Finset.Ico n m, 1 ≤ averagingRadius a k := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    exact hN₀ k (hn₀.trans hk.1)
  have hshell' : ∀ j < (m - n) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock n j, dyadicObservable D hfinite k‖ ^ 2 := by
    intro j hj
    exact hshell m hnm j hj
  let A := (Finset.Ico n m).sup (fun k => ⌊averagingRadius a k⌋₊)
  have hI : ∀ k ∈ Finset.Ico n m, k ≤ m := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  have hs : ∀ k ∈ Finset.Ico n m, ∀ z ∈ explicitSupport a k,
      lInfinityDist z 0 ≤ A := by
    intro k hk z hz
    apply (lInfinityDist_mem_explicitSupport_le a k z hz).trans
    exact_mod_cast (Finset.le_sup (f := fun k => ⌊averagingRadius a k⌋₊) hk)
  have hη : ∀ k ∈ Finset.Ico n m, ∀ z ∈ explicitSupport a k,
      0 ≤ explicitWeights a k z := by
    intro k hk
    exact explicitWeights_nonneg_of_radius a k (hr k hk)
  have hsum : ∀ k ∈ Finset.Ico n m,
      ∑ z ∈ explicitSupport a k, explicitWeights a k z = 1 := by
    intro k hk
    exact sum_explicitWeights_of_radius a k (hr k hk)
  let U := ∑ k ∈ Finset.Ico n m, dyadicObservable D hfinite k
  let V := regularizedCutoff D hfinite (Finset.Ico n m)
    (explicitSupport a) (explicitWeights a)
  let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D V)‖ ^ 2 +
    ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentTwo D V)‖ ^ 2
  let L := Real.log (dyadicScale m / dyadicScale n)
  let δ := regularizationDefectConstant E.beta
  have hclose : ‖U - V‖ ^ 2 ≤ δ := by
    exact unaveraged_regularized_sq_defect_le D E hradius hβ
      (Finset.Ico n m) (explicitSupport a) (explicitWeights a) hη hsum
  obtain ⟨K, hK, ν, hνfin, hchar, _hlow, _hloglower, hlogupper, habsorb⟩ :=
    exists_native_fixedRatio_transverse_linear_client D E hradius hcross S
      n m m A hnm (explicitSupport a) (explicitWeights a)
      hI hs hη hsum c δ hc hshell' hclose
  let _ : IsFiniteMeasure ν := hνfin
  have hdir : (∫ x, lambda x ∂ν) ≤ dirichletBoundConstant K₀ a := by
    exact integral_lambda_regularizedCutoff_le D hfinite a (Finset.Ico n m)
      hr (fun k _hk => hmoment k) ν hchar
  have hbudget : 2 * δ + (∫ x, lambda x ∂ν) / 4 ≤
      combinedErrorConstant E.beta K₀ a := by
    unfold combinedErrorConstant
    linarith
  have hL : L = (d : ℝ) * Real.log 2 := by
    dsimp only [L, m]
    exact log_dyadicScale_ratio_add n d
  have hlarge : 2 * (c + combinedErrorConstant E.beta K₀ a) ≤
      (c / Real.log 128) * L := by
    rw [hL]
    exact hd
  have hlinear : (c / (2 * Real.log 128)) * L ≤ P / 2 := habsorb hbudget hlarge
  refine ⟨m, hnm, ?_⟩
  dsimp only
  exact ⟨K, hK, hlinear, hlogupper⟩

/-- The radius-normalization threshold is constructed from the prescribed
explicit averaging radii, not retained as a model-smallness assumption. -/
theorem exists_native_fixedRatio_transverse_linear_wide_eventual_client
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (a : ℕ) (hβ : 10 < E.beta) (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (∀ m ≥ n, ∀ j < (m - n) / 7, c ≤
        ‖∑ k ∈ fixedRatioBlock n j,
          dyadicObservable D (actualOddFiniteField D E hradius) k‖ ^ 2) →
      ∃ m : ℕ, n ≤ m ∧
        let hfinite := actualOddFiniteField D E hradius
        let V := regularizedCutoff D hfinite (Finset.Ico n m)
          (explicitSupport a) (explicitWeights a)
        let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2
        let L := Real.log (dyadicScale m / dyadicScale n)
        ∃ K : ℝ, 0 < K ∧
          (c / (2 * Real.log 128)) * L ≤ P / 2 ∧
          P / 2 ≤ (2 * K / Real.log 2) * L := by
  obtain ⟨N₀, hN₀⟩ := eventually_averagingRadius_ge_one a
  refine ⟨N₀, fun n hn₀ hshell => ?_⟩
  exact exists_native_fixedRatio_transverse_linear_wide_client
    D E hradius hcross S a N₀ n hN₀ hn₀ hβ c hc hshell

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioLinearClient
