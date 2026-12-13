import SquareIce.Analysis.Comparison.TrialOrthogonality

/-! # Moment estimate for the lower part of the flux trial -/

set_option autoImplicit false
set_option maxHeartbeats 680000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.Analysis SquareIce.Analysis.RealPlanarRadiusSpectral
open SquareIce.Analysis.O3CelwideScalarTrial SquareIce.Analysis.O3CelwideSmoothCutoff
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2ActualBandLowFrequency O2StationaryComparison
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Components SquareIce.TorusLimit

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open TrialSymmetry SquareIce.ComponentBandBridge PhaseAugmented.FinitePVector Real

/-- The contribution of the product of two lower increments to the flux trial. -/
theorem exists_planar_lower_trial_moment
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (a : ℕ) (ha : 1 ≤ a) (hap : 16 ≤ (a : ℝ) * S.beta) :
    ∃ N : ℕ, ∀ {H : ℝ}, 0 < H → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {n i : ℕ}, N ≤ n → n ≤ i → ∀ (U : Rect) {w : ℕ}, 0 < w →
      ∀ {μ s : ℝ}, 0 < μ → 0 < s → 1 ≤ log s →
      ((w : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 → log ((2 : ℝ) ^ i / 2 ^ n) ≤ H * log s →
      let ψ := ∑ j ∈ Finset.Ico n i, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
        weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
      let A := X D U w s (comparisonV D 2 μ ψ 1 0)
      let b := stationaryFaceRestriction D U (dyadicInterval D n i)
      (∫ ω, ‖streamOperator U (b ω) (A ω)‖ ^ 2 ∂law D) ≤ K * s * (log s / s ^ 2) ^ 2 := by
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C,hC,N,_,hnorm⟩ := exists_planar_cutoffTrial_norm_bounds S E hcross hS a ha hap
  refine ⟨N, fun {H} hH => ?_⟩
  let G := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (4 : ℝ≥0)
  let B := G + (8 * sqrt Real.pi) * 12
  let T := 2 + H / log 2
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hG : 0 ≤ G := mul_nonneg (norm_nonneg _) (streamGradientMassUniformConstant_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨8 * C ^ 2 * (B * C) ^ 2 * T ^ 2, by positivity, ?_⟩
  intro n i hn hni U w hw μ s hμ hs hlog hI hgap ψ A b
  have ht : 2 + ((i - n : ℕ) : ℝ) ≤ T * log s := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow, ← sub_mul] at hgap
    unfold T
    rw [Nat.cast_sub hni, add_mul, div_mul_eq_mul_div]
    exact add_le_add (by linarith only [hlog]) ((le_div_iff₀ h₂).2 hgap)
  have hA : (sqrt μ)⁻¹ / (w : ℝ) ≤ 12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [div_pow, inv_pow, sq_sqrt hμ.le, div_eq_mul_inv, mul_comm, ← inv_pow]
    exact hI.trans_eq (by norm_num)
  have hA' : G + (8 * sqrt Real.pi) * (sqrt μ)⁻¹ / w ≤ B := by
    rw [mul_div_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hA (by positivity)) _
  let g₄ := planarObservableLp D (Ioc ((2 : ℝ) ^ n) (2 ^ i)) ⌈(2 : ℝ) ^ i⌉₊
    (by rw [preimage_add_two_Ioc]
        exact fun _ h => (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ i)])) 4
  obtain ⟨_,hu,_,hv,_,_⟩ := hnorm hn hni le_rfl
  have hh := mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht) hC.le
  have h₁ := hu.trans hh
  have h₂' : ‖g₄‖ ≤ C * sqrt (T * log s) := hv.trans hh
  obtain ⟨_,hQ⟩ := memLp_integral_streamOperator_cutoffGradient_le D U hw hμ
    ψ (dyadicInterval D n i) (averagedPlanarIntervalLp D 4 a n i) g₄
    (coeFn_averagedPlanarIntervalLp D 4 a n i).symm (coeFn_planarObservableLp D _ _ _ 4).symm
  have ht₀ : 0 ≤ T * log s := by linarith only [ht, Nat.cast_nonneg (α := ℝ) (i - n)]
  simp only [A, X, potentialGradient, map_smul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, integral_const_mul, inv_pow, sq_sqrt hs.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (by positivity))
    (by positivity)).trans ?_
  calc
    _ ≤ s⁻¹ * ((s ^ 2)⁻¹ * (8 * (C * sqrt (T * log s)) ^ 2 *
        (B * (C * sqrt (T * log s))) ^ 2)) := by
      have h₀ : 0 ≤ G + (8 * sqrt Real.pi) * (sqrt μ)⁻¹ / w := by positivity
      gcongr
    _ = _ := by
      simp only [mul_pow, sq_sqrt ht₀]
      field_simp

end
end SquareIce.FiniteCell.ShortInterval
