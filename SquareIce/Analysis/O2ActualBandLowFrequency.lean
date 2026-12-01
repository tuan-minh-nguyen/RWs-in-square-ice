import SquareIce.Analysis.O2RegularizedHigherMoments
import SquareIce.Analysis.O2LowFrequency
import SquareIce.Analysis.O2ExplicitAveraging
import SquareIce.Analysis.O2LogarithmicSplit
import SquareIce.Analysis.O2CorrectorExponentCompatibility

/-!
# Literal dyadic low-frequency sources

The manuscript band (2^j,2^(j+1)] is native band j+1. We retain that
index shift in all moment and averaging estimates. The Lp representative
is the actual L2 field; it is not a new stationary field.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Filter

namespace SquareIce.Analysis.O2ActualBandLowFrequency

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ExponentCompatibility
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency
open InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2RegularizedHigherMoments
open SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2AveragingDifference
open SquareIce.Analysis.O2ExplicitAveraging
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.O2LowFrequencyAssembly
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

private instance fact_one_le_eight : Fact (1 ≤ (8 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance fact_one_le_coe_eight : Fact (1 ≤ ((8 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by norm_num⟩

private lemma singleton_cutoff_eq_band (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) :
    regularizedCutoff D hfinite {j} (fun _ => {0}) (fun _ _ => 1) =
      dyadicObservable D hfinite j := by
  simp [regularizedCutoff,regularizedBand,averageObservable,translateLp_zero]

theorem memLp_nativeBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (p : ℝ≥0∞) : MemLp (dyadicObservable D hfinite (j+1)) p (law D) := by
  rw [← singleton_cutoff_eq_band D hfinite (j+1)]
  exact memLp_regularizedCutoff D hfinite {j+1} (fun _ => {0}) (fun _ _ => 1) p

def nativeBandLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (p : ℝ≥0∞) : Lp ℂ p (law D) :=
  (memLp_nativeBand D hfinite j p).toLp (dyadicObservable D hfinite (j+1))

theorem coeFn_nativeBandLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (p : ℝ≥0∞) :
    (nativeBandLp D hfinite j p : Ω → ℂ) =ᵐ[law D]
      (dyadicObservable D hfinite (j+1) : Ω → ℂ) :=
  (memLp_nativeBand D hfinite j p).coeFn_toLp

/-- Uniform moment of each actual manuscript band, from the sharp
regularized interval estimate with a singleton interval. -/
theorem exists_uniform_nativeBandLp_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (q : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≤ ((2*(q+1) : ℕ) : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≥ 1, ‖nativeBandLp D hfinite j p‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := exists_regularizedCutoff_eLpNorm_bound D S E hcross hfinite q
  refine ⟨C,hC,fun j hj => ?_⟩
  have h := hbound {j+1} (fun _ => {0}) (fun _ _ => 1) p hp
    (by intro k hk; have he : k = j+1 := Finset.mem_singleton.mp hk; omega)
    (by intro k hk z hz; norm_num) (by intro k hk; simp)
  rw [singleton_cutoff_eq_band] at h
  simp only [Finset.card_singleton,Nat.cast_one,Real.sqrt_one,mul_one] at h
  change ‖(memLp_nativeBand D hfinite j p).toLp
    (dyadicObservable D hfinite (j+1))‖ ≤ C
  rw [Lp.norm_toLp]
  exact h

/-- The exact normalized sampling radius prescribed by celreg. -/
def averagingRadius (a j : ℕ) : ℝ := (dyadicRate a j)⁻¹

lemma dyadicRate_pos (a j : ℕ) : 0 < dyadicRate a j := by
  unfold dyadicRate
  positivity

lemma averagingRadius_eq (a j : ℕ) :
    averagingRadius a j = (2:ℝ)^j / ((j:ℝ)+1)^a := by
  unfold averagingRadius dyadicRate
  rw [one_div,inv_pow]
  field_simp

theorem eventually_averagingRadius_ge_one (a : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, 1 ≤ averagingRadius a j := by
  have h := (summable_dyadicRate a).tendsto_atTop_zero
  have he : ∀ᶠ j in atTop, dyadicRate a j < 1 :=
    (tendsto_order.1 h).2 1 zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N,fun j hj => ?_⟩
  unfold averagingRadius
  exact (one_le_inv₀ (dyadicRate_pos a j)).2 (hN j hj).le

def regularizedNativeBandLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a j : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℂ p (law D) :=
  convolutionOperator D p
    (averagingCoefficient (covarianceBox ⌊averagingRadius a j⌋₊)
      (weights ⌊averagingRadius a j⌋₊))
    (nativeBandLp D hfinite j p)

/-- The average at any finite exponent has exactly the physical
regularized L2 representative. -/
theorem coeFn_regularizedNativeBandLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a j : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (regularizedNativeBandLp D hfinite a j p : Ω → ℂ) =ᵐ[law D]
      (regularizedBand D hfinite
        (fun _ => covarianceBox ⌊averagingRadius a j⌋₊)
        (fun _ => weights ⌊averagingRadius a j⌋₊) (j+1) : Ω → ℂ) := by
  unfold regularizedNativeBandLp regularizedBand
  rw [← convolutionOperator_averagingCoefficient_two]
  exact convolution_ae_eq_of_input_ae_eq D p 2
    (summable_averagingCoefficient _ _) _ _ (coeFn_nativeBandLp D hfinite j p)

/-- Uniform physical source estimates at the dyadic scale, without
abstract coefficient-bound assumptions. -/
theorem regularizedNativeBandLp_bounds (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a j : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hr : 1 ≤ averagingRadius a j)
    (C : ℝ) (hC : ‖nativeBandLp D hfinite j p‖ ≤ C) :
    let u := regularizedNativeBandLp D hfinite a j p
    ‖u‖ ≤ C ∧
      ‖phaseForcingOne D p u‖ ≤ 6400*C*dyadicRate a j ∧
      ‖phaseForcingTwo D p u‖ ≤ 6400*C*dyadicRate a j := by
  dsimp only
  let r : ℕ := ⌊averagingRadius a j⌋₊
  obtain ⟨hr',hl,_hu⟩ := floor_radius_bounds hr
  have hr0 : 0 < ⌊averagingRadius a j⌋₊ := by omega
  have hpos : 0 < (r : ℝ) := by exact_mod_cast hr0
  have hinv : 3200/(r : ℝ) ≤ 6400*dyadicRate a j := by
    rw [div_le_iff₀ hpos]
    change (averagingRadius a j)/2 ≤ (r : ℝ) at hl
    unfold averagingRadius at hl
    have h := (div_le_iff₀ (show (0:ℝ)<2 by norm_num)).1 hl
    have he := mul_le_mul_of_nonneg_right h (dyadicRate_pos a j).le
    rw [inv_mul_cancel₀ (dyadicRate_pos a j).ne'] at he
    nlinarith only [he]
  have hn := (explicit_average_norms D p r hr' (nativeBandLp D hfinite j p)).1
  obtain ⟨h₁,h₂⟩ := explicit_average_forcings D p r hr' (nativeBandLp D hfinite j p)
  have hc : (3200/(r : ℝ))*‖nativeBandLp D hfinite j p‖ ≤
      6400*C*dyadicRate a j := by
    calc
      _ ≤ (6400*dyadicRate a j)*C :=
        mul_le_mul hinv hC (norm_nonneg _)
          (mul_nonneg (by norm_num) (dyadicRate_nonneg a j))
      _ = _ := by ring
  exact ⟨hn.trans hC,h₁.trans hc,h₂.trans hc⟩

/-- Both physical sources satisfy the summable dyadic bound at the actual
exponent eight. This is the source input of the checked low-frequency
series theorem, with the manuscript's index shift made explicit. -/
theorem exists_actual_dyadic_forcing_bounds
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ j ≥ N,
      let u := regularizedNativeBandLp D hfinite a j (8:ℝ≥0∞)
      ‖u‖ ≤ C ∧
        ‖phaseForcingOne D 8 u‖ ≤ 6400*C*dyadicRate a j ∧
        ‖phaseForcingTwo D 8 u‖ ≤ 6400*C*dyadicRate a j := by
  obtain ⟨N,hN⟩ := eventually_averagingRadius_ge_one a
  obtain ⟨C,hC,hbound⟩ := exists_uniform_nativeBandLp_bound
    D S E hcross hfinite 3 (8:ℝ≥0∞) (by norm_num)
  refine ⟨max N 1,C,hC,fun j hj => ?_⟩
  exact regularizedNativeBandLp_bounds D hfinite a j 8
    (hN j ((le_max_left _ _).trans hj)) C (hbound j ((le_max_right _ _).trans hj))


/-- The two actual forcing operators, in the manuscript's axis order. -/
def nativeForcing (D : StationaryModel) (i : Fin 2) :
    Lp ℂ 8 (law D) →L[ℂ] Lp ℂ 8 (law D) :=
  if i = 0 then phaseForcingOne D 8 else phaseForcingTwo D 8

/-- Uniform positive constant for both half-rate estimates. -/
def lowBandConstant (C : ℝ) : ℝ :=
  C * (6401 + |16 * Real.sqrt Real.pi| +
    |2 * ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      streamGradientMassUniformConstant 8| +
    6400 * |8 * Real.sqrt Real.pi|)

theorem lowBandConstant_pos {C : ℝ} (hC : 0 < C) :
    0 < lowBandConstant C := by
  unfold lowBandConstant
  positivity

private theorem halfRate_one_eight (D : StationaryModel) {T : ℝ} (hT : 0 < T)
    (u : Lp ℂ 8 (law D)) :
    let w := (2 : ℂ) • streamCorrectorOne D 8 (2 / T) u
    ‖w‖ ≤ min (16 * Real.sqrt Real.pi * Real.sqrt T * ‖u‖)
        (T * ‖phaseForcingOne D 8 u‖) ∧
      ∀ i : Fin 2, ‖translateLp D 8 (step i) w - w‖ ≤
        min (2 * ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          (streamGradientMassUniformConstant 8 * ‖u‖))
          (8 * Real.sqrt Real.pi * Real.sqrt T * ‖phaseForcingOne D 8 u‖) := by
  exact halfRate_streamCorrectorOne_bounds D (8 : ℝ≥0) (by norm_num) hT u

private theorem halfRate_two_eight (D : StationaryModel) {T : ℝ} (hT : 0 < T)
    (u : Lp ℂ 8 (law D)) :
    let w := (2 : ℂ) • streamCorrectorTwo D 8 (2 / T) u
    ‖w‖ ≤ min (16 * Real.sqrt Real.pi * Real.sqrt T * ‖u‖)
        (T * ‖phaseForcingTwo D 8 u‖) ∧
      ∀ i : Fin 2, ‖translateLp D 8 (step i) w - w‖ ≤
        min (2 * ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          (streamGradientMassUniformConstant 8 * ‖u‖))
          (8 * Real.sqrt Real.pi * Real.sqrt T * ‖phaseForcingTwo D 8 u‖) := by
  exact halfRate_streamCorrectorTwo_bounds D (8 : ℝ≥0) (by norm_num) hT u

/-- Specialize both positive-mass bounds to the actual regularized
dyadic stream, retaining the minimum rather than just one bound. -/
theorem actual_halfRate_band_bounds
    (D : StationaryModel) (u : Lp ℂ 8 (law D)) (i : Fin 2)
    {T C r : ℝ} (hT : 0 < T) (hC : 0 < C) (hr : 0 ≤ r)
    (hu : ‖u‖ ≤ C) (hf : ‖nativeForcing D i u‖ ≤ 6400*C*r) :
    let f := nativeForcing D i u
    let w := (2 : ℂ) • walkResolvent D 8 (2 / T) f
    ‖f‖ ≤ lowBandConstant C*r ∧
    ‖w‖ ≤ lowBandConstant C*Real.sqrt T *
      min 1 (Real.sqrt T*r) ∧
    ∀ k : Fin 2, ‖translateLp D 8 (step k) w - w‖ ≤
      lowBandConstant C * min 1 (Real.sqrt T*r) := by
  dsimp only
  let A : ℝ := 16 * Real.sqrt Real.pi
  let B : ℝ := 2 * ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
    streamGradientMassUniformConstant 8
  let E : ℝ := 8 * Real.sqrt Real.pi
  let K := lowBandConstant C
  let f := nativeForcing D i u
  let w := (2 : ℂ) • walkResolvent D 8 (2 / T) f
  have hK : 0 < K := lowBandConstant_pos hC
  have hp8 : ((8 : ℝ≥0) : ℝ≥0∞) = (8 : ℝ≥0∞) := by norm_num
  have hK1 : 6400*C ≤ K := by
    dsimp [K,lowBandConstant]
    nlinarith only [hC,mul_nonneg hC.le (abs_nonneg A),
      mul_nonneg hC.le (abs_nonneg B),mul_nonneg hC.le (abs_nonneg E)]
  have hKA : |A| * C ≤ K := by
    dsimp [K,lowBandConstant]
    nlinarith only [hC,mul_nonneg hC.le (abs_nonneg B),
      mul_nonneg hC.le (abs_nonneg E)]
  have hKB : |B| * C ≤ K := by
    dsimp [K,lowBandConstant]
    nlinarith only [hC,mul_nonneg hC.le (abs_nonneg A),
      mul_nonneg hC.le (abs_nonneg E)]
  have hKE : |E| * (6400*C) ≤ K := by
    dsimp [K,lowBandConstant]
    nlinarith only [hC,mul_nonneg hC.le (abs_nonneg A),
      mul_nonneg hC.le (abs_nonneg B)]
  have hh : ‖w‖ ≤ min (A * Real.sqrt T * ‖u‖) (T * ‖f‖) ∧
      ∀ k : Fin 2, ‖translateLp D 8 (step k) w-w‖ ≤
        min (B * ‖u‖) (E * Real.sqrt T * ‖f‖) := by
    fin_cases i
    · simpa only [w,f,A,B,E,nativeForcing,streamCorrectorOne, Fin.reduceEq,
        Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_comp, Function.comp_def,
        mul_assoc, hp8] using
        halfRate_one_eight D hT u
    · simpa only [w,f,A,B,E,nativeForcing,streamCorrectorTwo, Fin.reduceEq,
        Fin.reduceFinMk, Fin.isValue, ite_true, ite_false,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_comp, Function.comp_def,
        mul_assoc, hp8] using
        halfRate_two_eight D hT u
  have hs := Real.sqrt_nonneg T
  have hs2 := Real.sq_sqrt hT.le
  change ‖f‖ ≤ K*r ∧ ‖w‖ ≤ K*Real.sqrt T*min 1 (Real.sqrt T*r) ∧
    ∀ k : Fin 2, ‖translateLp D 8 (step k) w-w‖ ≤ K*min 1 (Real.sqrt T*r)
  refine ⟨hf.trans (mul_le_mul_of_nonneg_right hK1 hr),?_,fun k => ?_⟩
  · rw [mul_min_of_nonneg _ _ (mul_nonneg hK.le hs),mul_one]
    apply le_min
    · calc
        ‖w‖ ≤ A*Real.sqrt T*‖u‖ := hh.1.trans (min_le_left _ _)
        _ ≤ |A| * Real.sqrt T*‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) hs) (norm_nonneg _)
        _ ≤ |A| * Real.sqrt T*C :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (|A| * C)*Real.sqrt T := by ring
        _ ≤ K*Real.sqrt T := mul_le_mul_of_nonneg_right hKA hs
    · calc
        ‖w‖ ≤ T*‖f‖ := hh.1.trans (min_le_right _ _)
        _ ≤ T*(6400*C*r) := mul_le_mul_of_nonneg_left hf hT.le
        _ ≤ T*(K*r) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hK1 hr) hT.le
        _ = K*Real.sqrt T*(Real.sqrt T*r) := by
          calc
            _ = K*T*r := by ring
            _ = _ := by nth_rewrite 1 [← hs2]; ring
  · rw [mul_min_of_nonneg _ _ hK.le,mul_one]
    apply le_min
    · calc
        _ ≤ B*‖u‖ := (hh.2 k).trans (min_le_left _ _)
        _ ≤ |B| * ‖u‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ |B| * C := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
        _ ≤ K := hKB
    · calc
        _ ≤ E*Real.sqrt T*‖f‖ := (hh.2 k).trans (min_le_right _ _)
        _ ≤ |E| * Real.sqrt T*‖f‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) hs) (norm_nonneg _)
        _ ≤ |E| * Real.sqrt T*(6400*C*r) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
        _ = (|E| * (6400*C))*(Real.sqrt T*r) := by ring
        _ ≤ K*(Real.sqrt T*r) := mul_le_mul_of_nonneg_right hKE (mul_nonneg hs hr)

/-- qlowmul with the same actual band and both physical directions. -/
theorem exists_actual_halfRate_band_bounds
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) :
    ∃ N : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ j ≥ N, ∀ i : Fin 2,
      ∀ T : ℝ, 0 < T →
      let f := nativeForcing D i (regularizedNativeBandLp D hfinite a j 8)
      let w := (2 : ℂ) • walkResolvent D 8 (2 / T) f
      ‖f‖ ≤ K*dyadicRate a j ∧
      ‖w‖ ≤ K*Real.sqrt T*min 1 (Real.sqrt T*dyadicRate a j) ∧
      ∀ k : Fin 2, ‖translateLp D 8 (step k) w-w‖ ≤
        K*min 1 (Real.sqrt T*dyadicRate a j) := by
  obtain ⟨N,C,hC,hbounds⟩ := exists_actual_dyadic_forcing_bounds D S E hcross hfinite a
  refine ⟨N,lowBandConstant C,lowBandConstant_pos hC,?_⟩
  intro j hj i T hT
  obtain ⟨hu,h1,h2⟩ := hbounds j hj
  apply actual_halfRate_band_bounds D _ i hT hC (dyadicRate_nonneg a j) hu
  fin_cases i
  · simpa [nativeForcing] using h1
  · simpa [nativeForcing] using h2


/-- The literal infinite low-frequency forcing series, including both
cases N ≤ J and J < N. The constant is independent of N, T and axis. -/
theorem exists_actual_summed_lowFrequency_bounds
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) :
    ∃ N₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ N ≥ N₀, ∀ i : Fin 2,
      ∀ T : ℝ, 1 ≤ T →
      (((a + 3 : ℕ) / Real.log 2 + 2 : ℝ) ^ a ≤ (1 + Real.log T)^2) →
      let f := fun k : ℕ => nativeForcing D i
        (regularizedNativeBandLp D hfinite a (N+k) 8)
      let v := ∑' k, f k
      let w := (2 : ℂ) • walkResolvent D 8 (2 / T) v
      let L := 1 + (max 0 (Real.log (Real.sqrt T / (2 : ℝ)^N)) +
        (a+2 : ℕ)*Real.log (1 + Real.log T)) / Real.log 2 +
        dyadicRateSum a + dyadicRateSum a ^ 2
      Summable f ∧
        ((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D 8 w = v ∧
        ‖w‖ ≤ K*Real.sqrt T*L ∧
        ∀ k : Fin 2, ‖translateLp D 8 (step k) w-w‖ ≤ K*L := by
  obtain ⟨N₀,K,hK,hband⟩ := exists_actual_halfRate_band_bounds D S E hcross hfinite a
  refine ⟨N₀,K,hK,?_⟩
  intro N hN i T hT hlarge
  dsimp only
  have ht : 0 < T := zero_lt_one.trans_le hT
  let f := fun k : ℕ => nativeForcing D i
    (regularizedNativeBandLp D hfinite a (N+k) 8)
  let W := (2 : ℂ) • walkResolvent D 8 (2/T)
  let G (i : Fin 2) := (translateLp D 8 (step i)).toContinuousLinearMap -
    ContinuousLinearMap.id ℂ (Lp ℂ 8 (law D))
  have hb (k : ℕ) := hband (N+k) (hN.trans (Nat.le_add_right N k)) i T ht
  have hf : ∀ k, ‖f k‖ ≤ K*dyadicRate a (N+k) := fun k => (hb k).1
  have hw : ∀ k, ‖W (f k)‖ ≤ K*Real.sqrt T*
      min 1 (Real.sqrt T*dyadicRate a (N+k)) := fun k => (hb k).2.1
  have hg : ∀ i k, ‖G i (W (f k))‖ ≤ K*
      min 1 (Real.sqrt T*dyadicRate a (N+k)) := fun i k => (hb k).2.2 i
  obtain ⟨J,hJ,hlog⟩ := exists_logarithmic_splitting_index a N hT hlarge
  have hs := (summable_and_norm_tsum_le_dyadicRate a N K hK.le f hf).1
  have hW := summable_min_from_logarithmic_split a N J (Real.sqrt T)
    (K*Real.sqrt T) (Real.sqrt_nonneg T) (by positivity) (fun k => W (f k)) hw hJ
  have hL : ((J-N : ℕ) : ℝ) + dyadicRateSum a + dyadicRateSum a^2 ≤
      1 + (max 0 (Real.log (Real.sqrt T / (2 : ℝ)^N)) +
        (a+2 : ℕ)*Real.log (1 + Real.log T)) / Real.log 2 +
        dyadicRateSum a + dyadicRateSum a^2 := by
    linarith only [hlog]
  have he : W (∑' k, f k) = ∑' k, W (f k) := W.map_tsum hs
  refine ⟨hs,halfRate_resolvent_rightInverse D 8 ht _,?_,?_⟩
  · change ‖W (∑' k, f k)‖ ≤ _
    rw [he]
    exact hW.2.trans (mul_le_mul_of_nonneg_left hL (by positivity))
  · intro k
    change ‖G k (W (∑' j, f j))‖ ≤ _
    rw [he,(G k).map_tsum hW.1]
    exact (summable_min_from_logarithmic_split a N J (Real.sqrt T)
      K (Real.sqrt_nonneg T) hK.le (fun j => G k (W (f j))) (hg k) hJ).2.trans
        (mul_le_mul_of_nonneg_left hL hK.le)

end

end SquareIce.Analysis.O2ActualBandLowFrequency
