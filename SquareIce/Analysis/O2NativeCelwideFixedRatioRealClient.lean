import SquareIce.Analysis.O2NativeCelwideFixedRatioLinearCircuitClient
import SquareIce.Analysis.O2NativeCelwideFixedRatioReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Literal real-endpoint client of the native fixed-ratio estimate

There are no `hshell` or `hlarge` premises.  The actual represented circuit
certificate supplies the shells, the established regularization and Dirichlet
estimates supply their budgets, and the constructed `M₀` supplies both the
exterior/core conversion and the absorption width.  The constants `K` and `M₀`
are fixed before all dyadic and real endpoints.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioRealClient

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
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
open SquareIce.Analysis.O2NativeCelwideFixedRatioReal

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Actual native fixed-ratio client with real outer endpoint.  Write
`R = dyadicScale n`, `ρ = dyadicScale m`, `q` for the symmetric coefficient,
and `h = log (R'/R)`.  The four ratio hypotheses are literally
`q^s ≤ R'/L < 2q^s` and `L q^(-d)/2 ≤ ρ ≤ L q^(-d)`.

The conclusion is the manuscript-shaped two-sided estimate with the original
core field `V` and scalar transverse energy `T/2`:
`c₀ h ≤ T/2 ≤ C₀ h`, where `c₀ = (4 P.mass.toReal²)/(4 log 128)` and
`C₀ = 2K/log 2`.  Neither constant is chosen again at an endpoint. -/
theorem actual_fixedRatio_transverse_real_wide_client
    {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D)
    (a s d : ℕ) (hβ : 10 < E.beta) :
    ∃ K : ℝ, 0 < K ∧ 0 < 2 * K / Real.log 2 ∧
      0 < (4 * P.mass.toReal ^ 2) / (4 * Real.log 128) ∧
      ∃ N₀ : ℕ, ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ n ≥ N₀, ∀ m ≥ n, ∀ q R' ℓ : ℝ,
        2 ≤ q → 0 < R' → 0 < ℓ →
        q ^ s ≤ R' / ℓ → R' / ℓ < 2 * q ^ s →
        ℓ / (2 * q ^ d) ≤ dyadicScale m → dyadicScale m ≤ ℓ / q ^ d →
        M₀ * Real.log q ≤ Real.log (R' / dyadicScale n) →
        let hfinite := actualOddFiniteField D E hradius
        let V := regularizedCutoff D hfinite (Finset.Ico n m)
          (explicitSupport a) (explicitWeights a)
        let T := ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2
        ((4 * P.mass.toReal ^ 2) / (4 * Real.log 128)) *
            Real.log (R' / dyadicScale n) ≤ T / 2 ∧
          T / 2 ≤ (2 * K / Real.log 2) * Real.log (R' / dyadicScale n) := by
  obtain ⟨K, hK, hmoment⟩ := exists_native_dyadic_secondMoment_bound
    D E hradius hcross S
  obtain ⟨Nrad, hNrad⟩ := eventually_averagingRadius_ge_one a
  let c := 4 * P.mass.toReal ^ 2
  let Cerr := combinedErrorConstant E.beta K a
  let B := 2 * (c + Cerr) * Real.log 128 / c
  let M₀ := 2 * ((s + d : ℕ) : ℝ) +
    2 * (Real.log 4 + B) / Real.log 2
  have hc : 0 < c := by
    dsimp only [c]
    exact mul_pos (by norm_num)
      (sq_pos_of_pos (represented_mass_toReal_pos P.toRepresented 0))
  have hCerr : 0 ≤ Cerr := combinedErrorConstant_nonneg E.beta K a
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog128 : 0 < Real.log 128 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hM₀ : 0 < M₀ := by
    dsimp only [M₀]
    positivity
  have hCK : 0 < 2 * K / Real.log 2 := by positivity
  have hc0 : 0 < (4 * P.mass.toReal ^ 2) / (4 * Real.log 128) := by
    change 0 < c / (4 * Real.log 128)
    positivity
  refine ⟨K, hK, hCK, hc0, max Nrad 5, M₀, hM₀, ?_⟩
  intro n hn m hnm q R' ℓ hq hR' hℓ houterLo houterHi hcoreLo hcoreHi hwide
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let I := Finset.Ico n m
  let U := ∑ k ∈ I, dyadicObservable D hfinite k
  let V := regularizedCutoff D hfinite I (explicitSupport a) (explicitWeights a)
  let T := ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D V)‖ ^ 2 +
    ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentTwo D V)‖ ^ 2
  let Lcore := Real.log (dyadicScale m / dyadicScale n)
  let h := Real.log (R' / dyadicScale n)
  let δ := regularizationDefectConstant E.beta
  have hnrad : Nrad ≤ n := (Nat.le_max_left Nrad 5).trans hn
  have hn5 : 5 ≤ n := (Nat.le_max_right Nrad 5).trans hn
  have hr : ∀ k ∈ I, 1 ≤ averagingRadius a k := by
    intro k hk
    simp only [I, Finset.mem_Ico] at hk
    exact hNrad k (hnrad.trans hk.1)
  have hshell : ∀ j < (m - n) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock n j, dyadicObservable D hfinite k‖ ^ 2 := by
    exact (actual_fixedRatio_unaveraged_shell_certificate
      E hradius S P n ((m - n) / 7) hn5).2
  let A := I.sup (fun k => ⌊averagingRadius a k⌋₊)
  have hI : ∀ k ∈ I, k ≤ m := by
    intro k hk
    simp only [I, Finset.mem_Ico] at hk
    omega
  have hs : ∀ k ∈ I, ∀ z ∈ explicitSupport a k, lInfinityDist z 0 ≤ A := by
    intro k hk z hz
    apply (lInfinityDist_mem_explicitSupport_le a k z hz).trans
    exact_mod_cast (Finset.le_sup (f := fun k => ⌊averagingRadius a k⌋₊) hk)
  have hη : ∀ k ∈ I, ∀ z ∈ explicitSupport a k, 0 ≤ explicitWeights a k z := by
    intro k hk
    exact explicitWeights_nonneg_of_radius a k (hr k hk)
  have hsum : ∀ k ∈ I, ∑ z ∈ explicitSupport a k, explicitWeights a k z = 1 := by
    intro k hk
    exact sum_explicitWeights_of_radius a k (hr k hk)
  have hclose : ‖U - V‖ ^ 2 ≤ δ := by
    exact unaveraged_regularized_sq_defect_le D E hradius hβ
      I (explicitSupport a) (explicitWeights a) hη hsum
  obtain ⟨ν, hνfin, hchar, hlow, hupp⟩ :=
    exists_native_regularizedCutoff_transverseSandwich D E hradius hcross S
      I (explicitSupport a) (explicitWeights a) m A hI hs hη hsum
  let _ : IsFiniteMeasure ν := hνfin
  have hdir : (∫ x, lambda x ∂ν) ≤ dirichletBoundConstant K a := by
    exact integral_lambda_regularizedCutoff_le D hfinite a I hr
      (fun k _hk => hmoment k) ν hchar
  have hraw := unregularized_log_secondMoment_lower S hfinite n m hnm c hc.le hshell
  have hreg := regularized_secondMoment_lower_of_unregularized D hfinite I
    (explicitSupport a) (explicitWeights a) hraw hclose
  have hloglower : (c / Real.log 128 * Lcore - c) - 2 * δ -
      (∫ x, lambda x ∂ν) / 4 ≤ T / 2 := by
    dsimp only [T, V, Lcore]
    nlinarith
  have hmomentI : ‖V‖ ^ 2 ≤ (I.card : ℝ) * K := by
    exact norm_regularizedCutoff_sq_le S hfinite I
      (explicitSupport a) (explicitWeights a) hη hsum K (fun k _hk => hmoment k)
  have hupp' : T ≤ 4 * ((I.card : ℝ) * K) := by
    exact hupp.trans (mul_le_mul_of_nonneg_left hmomentI (by norm_num))
  have hcard : ((I.card : ℕ) : ℝ) = ((m - n : ℕ) : ℝ) := by
    simp [I]
  have hlog : Lcore = ((m - n : ℕ) : ℝ) * Real.log 2 := by
    dsimp only [Lcore]
    calc
      _ = Real.log (dyadicScale (n + (m - n)) / dyadicScale n) :=
        congrArg (fun k : ℕ => Real.log (dyadicScale k / dyadicScale n))
          (by omega : m = n + (m - n))
      _ = _ := log_dyadicScale_ratio_add n (m - n)
  have hlogupper : T / 2 ≤ (2 * K / Real.log 2) * Lcore := by
    rw [hlog]
    rw [hcard] at hupp'
    calc
      T / 2 ≤ 2 * ((m - n : ℕ) : ℝ) * K := by nlinarith
      _ = (2 * K / Real.log 2) * (((m - n : ℕ) : ℝ) * Real.log 2) := by
        field_simp [hlog2.ne']
  have hbudget : 2 * δ + (∫ x, lambda x ∂ν) / 4 ≤ Cerr := by
    unfold Cerr combinedErrorConstant
    linarith
  have hlogq : Real.log 2 ≤ Real.log q :=
    Real.log_le_log (by norm_num) hq
  have hlogq0 : 0 < Real.log q := hlog2.trans_le hlogq
  have hfactor : 1 ≤ Real.log q / Real.log 2 := by
    exact (le_div_iff₀ hlog2).2 (by simpa using hlogq)
  have hfactorMul : Real.log 4 + B ≤
      (Real.log 4 + B) * (Real.log q / Real.log 2) := by
    calc
      Real.log 4 + B = (Real.log 4 + B) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hMid : M₀ * Real.log q = 2 * ((s + d : ℕ) : ℝ) * Real.log q +
      2 * (Real.log 4 + B) * (Real.log q / Real.log 2) := by
    dsimp only [M₀]
    ring
  have hAB : 2 * ((((s + d : ℕ) : ℝ) * Real.log q + Real.log 4) + B) ≤ h := by
    rw [hMid] at hwide
    dsimp only [h]
    nlinarith
  have hA : 2 * (((s + d : ℕ) : ℝ) * Real.log q + Real.log 4) ≤ h := by
    nlinarith
  have hBwide : 2 * B ≤ h := by
    have hA0 : 0 ≤ ((s + d : ℕ) : ℝ) * Real.log q + Real.log 4 := by positivity
    nlinarith
  have hcore : h / 2 ≤ Lcore ∧ Lcore ≤ h := by
    dsimp only [h, Lcore]
    exact fixedRatio_core_log_bounds s d (dyadicScale_pos n) (dyadicScale_pos m)
      hR' hℓ (by linarith) houterLo houterHi hcoreLo hcoreHi hA
  have hBcore : B ≤ Lcore := by linarith [hcore.1]
  have hBc : (c / Real.log 128) * B = 2 * (c + Cerr) := by
    dsimp only [B]
    field_simp [hc.ne', hlog128.ne']
  have hlarge : 2 * (c + Cerr) ≤ (c / Real.log 128) * Lcore := by
    have hmul := mul_le_mul_of_nonneg_left hBcore
      (div_nonneg hc.le hlog128.le)
    rwa [hBc] at hmul
  obtain ⟨_hcoef, hlinear, hupper⟩ := transverse_linear_growth_of_error_budget
    (P := T / 2) (L := Lcore) (c := c) (δ := δ) (K := K) (Cerr := Cerr)
    hc hloglower hlogupper hbudget hlarge
  change (c / (4 * Real.log 128)) * h ≤ T / 2 ∧
    T / 2 ≤ (2 * K / Real.log 2) * h
  constructor
  · calc
      (c / (4 * Real.log 128)) * h = (c / (2 * Real.log 128)) * (h / 2) := by ring
      _ ≤ (c / (2 * Real.log 128)) * Lcore :=
        mul_le_mul_of_nonneg_left hcore.1 (by positivity)
      _ ≤ T / 2 := hlinear
  · exact hupper.trans (mul_le_mul_of_nonneg_left hcore.2 (by positivity))

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioRealClient
