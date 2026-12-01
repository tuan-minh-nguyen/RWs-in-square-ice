import SquareIce.Analysis.O2RegularizedHigherMoments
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
  have hpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hC0 := (norm_nonneg _).trans hC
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
        mul_le_mul hinv hC (norm_nonneg _) (by positivity)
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

end

end SquareIce.Analysis.O2ActualBandLowFrequency
