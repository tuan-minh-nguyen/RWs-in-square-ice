import SquareIce.Analysis.Comparison.TrialLowerCutoff
import SquareIce.Analysis.Comparison.TrialLowerMoment

/-! # The two pure trials at the original and intermediate radii -/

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

open TrialSymmetry SquareIce.ComponentBandBridge SaturatedActualPhase
variable {D : StationaryModel} {U : Rect} {n i m l : ℕ}

private theorem field_split (u v : phaseH D) :
    ∀ᵐ ω ∂law D, field D (u + v) ω = field D u ω + field D v ω := by
  simpa only [Complex.ofReal_one, one_smul] using field_add u v 1 1

private theorem trial_split (a : ℕ) (hni : n ≤ i) (him : i ≤ m)
    (U : Rect) (w : ℕ) (μ s : ℝ) :
    let v := fun j k => comparisonV D 2 μ (core D a j k) 1 0
    let u := fun j k => comparisonW D 2 μ (core D a j k) 1 0
    ∀ᵐ ω ∂law D, X D U w s (v n m) ω = X D U w s (v i m) ω + X D U w s (v n i) ω ∧
      potentialCurl D U w (u n m) ω = potentialCurl D U w (u i m) ω +
        potentialCurl D U w (u n i) ω := by
  intro v u
  have hd : core D a n m = core D a i m + core D a n i := by
    rw [add_comm]
    exact (Finset.sum_Ico_consecutive _ hni him).symm
  have hv : v n m = v i m + v n i := by
    simp only [v, comparisonV, hd, one_smul, zero_smul, add_zero, map_add, neg_add]
  have hu : u n m = u i m + u n i := by
    simp only [u, comparisonW, hd, one_smul, zero_smul, add_zero, map_add, map_sub]
    abel
  filter_upwards [field_split (v i m) (v n i), field_split (u i m) (u n i)] with ω h₁ h₂
  have he := gradient_pair U w (field D (v i m) ω) (field D (v n i) ω) 1 1
  have hj := curl_pair U w (field D (u i m) ω) (field D (u n i) ω) 1 1
  simp only [one_smul] at he hj
  simp only [X, potentialGradient, potentialCurl, hv, hu, h₁, h₂, he, hj, smul_add, and_self]

/-- Expected energy of the primal test in the first direction. -/
def primalTrial (D : StationaryModel) (U : Rect) (a n m l w : ℕ) (μ s : ℝ) : ℝ :=
  let u := comparisonW D 2 μ (core D a n m) 1 0
  let g := stationaryFaceRestriction D U (dyadicInterval D n l)
  ∫ ω, Perturbation.streamEnergy s (streamOperator U (g ω)) (E U s ![1,0] ω)
    ((Real.sqrt s)⁻¹ • potentialCurl D U w u ω) ∂law D

/-- Expected energy of the flux test in the first direction. -/
def fluxTrial (D : StationaryModel) (U : Rect) (a n m l w : ℕ) (μ s : ℝ) : ℝ :=
  let v := comparisonV D 2 μ (core D a n m) 1 0
  let g := stationaryFaceRestriction D U (dyadicInterval D n l)
  ∫ ω, Perturbation.streamEnergy s (streamOperator U (g ω)) (X D U w s v ω)
    (Real.sqrt s • constantField U ![1,0]) ∂law D

/-- The comparison holds at the original lower radius, with no term in the
square of the logarithmic length of the full interval. -/
theorem exists_planar_trial_cutoff_comparison
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E₀ : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E₀) (hS : CoherentE3Input D)
    (a : ℕ) (ha : 1 ≤ a) (hap : 16 ≤ (a : ℝ) * S.beta) :
    ∃ N : ℕ, ∀ {H : ℝ}, 0 < H → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {n i m l : ℕ}, N ≤ n → n ≤ i → i ≤ m → m ≤ l → ∀ (U : Rect) {w : ℕ}, 0 < w →
      ∀ {μ s M : ℝ}, 0 < μ → 0 < s → 1 ≤ Real.log s →
      ((w : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 → Real.log ((2 : ℝ) ^ i / 2 ^ n) ≤ H * Real.log s →
      primalTrial D U a i m l w μ s ≤ M → fluxTrial D U a i m l w μ s ≤ M →
      primalTrial D U a i m l w μ s ≤ primalTrial D U a n m l w μ s +
        (M + K) * (Real.log s / s ^ 2) ∧
      fluxTrial D U a i m l w μ s ≤ fluxTrial D U a n m l w μ s +
        (M + K) * (Real.log s / s ^ 2) := by
  obtain ⟨N,hN⟩ := exists_planar_lower_trial_moment S E₀ hcross hS a ha hap
  refine ⟨N, fun {H} hH => ?_⟩
  obtain ⟨K,hK,hbound⟩ := hN hH
  refine ⟨K,hK,?_⟩
  intro n i m l hn hni him hml U w hw μ s M hμ hs hlog hI hgap hp hq
  have hil := him.trans hml
  have hd : 0 < Real.log s / s ^ 2 := div_pos (zero_lt_one.trans_le hlog) (by positivity)
  obtain ⟨hb,hv,hu⟩ := lower_trials_centered (l := l) hS (ae_finiteComponentAt_of_source S)
    a hni hμ
  obtain ⟨hv',hu'⟩ := readsBands_trials (n := i) D a hml hμ
  let v := fun j k => comparisonV D 2 μ (core D a j k) 1 0
  let u := fun j k => comparisonW D 2 μ (core D a j k) 1 0
  have hsplit := trial_split (D := D) a hni him U w μ s
  constructor
  · have hj := (memLp_edgeField_two_of_coordinates U _
      (memLp_smoothCutoffCurl_apply D U w (u n i))).const_smul (Real.sqrt s)⁻¹
    have h := lower_cutoff_comparison (K := K) hs hd hni hil hb
      (UpperEdge.const ((Real.sqrt s)⁻¹ • constantField U ![1,0])) (upper_curl hu' U w s)
      (memLp_const (0 : EdgeField U)) hj lower_edge_zero (lower_curl hu U w s) hp
      (by simp only [map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
          exact mul_nonneg (mul_nonneg hK hs.le) (sq_nonneg _))
    refine h.trans_eq (congrArg (· + _) (integral_congr_ae ?_))
    filter_upwards [hsplit] with ω hω
    simp only [E, hω.2, smul_add, add_zero]
    rfl
  · have h := lower_cutoff_comparison hs hd hni hil hb (upper_gradient hv' U w s)
      (UpperEdge.const (Real.sqrt s • constantField U ![1,0]))
      (mem_X D U w s (v n i)) (memLp_const (0 : EdgeField U)) (lower_gradient hv U w s)
      lower_edge_zero hq (hbound hn hni U hw hμ hs hlog hI hgap)
    refine h.trans_eq (congrArg (· + _) (integral_congr_ae ?_))
    filter_upwards [hsplit] with ω hω
    simp only [hω.1, add_zero]
    rfl

end
end SquareIce.FiniteCell.ShortInterval
