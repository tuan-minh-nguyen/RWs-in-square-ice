import SquareIce.Analysis.SpectralEstimates.AveragingWeights
import SquareIce.Analysis.SpectralEstimates.AveragingDifference

/-!
# Explicit averaging on the actual stationary action

The weights of O2AveragingWeights have support in the covariance box.
Here we identify their reflected convolution coefficients and apply the
first-difference estimate directly, with no further support or
coefficient-bound hypotheses.
-/

open scoped BigOperators ENNReal NNReal Pointwise
open MeasureTheory
open Classical

namespace SquareIce.Analysis.O2ExplicitAveraging

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.MassiveHeat
open SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2AveragingDifference

noncomputable section

private lemma mem_box_iff (r : ℕ) (z : Lattice) :
    z ∈ covarianceBox r ↔
      -(r : ℤ) ≤ z.1 ∧ z.1 ≤ (r : ℤ) ∧
      -(r : ℤ) ≤ z.2 ∧ z.2 ≤ (r : ℤ) := by
  change z ∈ (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ
    Finset.Icc (-(r : ℤ)) (r : ℤ)) ↔ _
  simp only [Finset.mem_product, Finset.mem_Icc]
  tauto

private lemma weights_neg (r : ℕ) (z : Lattice) :
    weights r (-z) = weights r z := by
  rcases z with ⟨x,y⟩
  change weights r (-x,-y) = weights r (x,y)
  rw [(weights_symmetries r x (-y)).1, (weights_symmetries r x y).2.1]

private lemma weights_zero (r : ℕ) {z : Lattice} (hz : z ∉ covarianceBox r) :
    weights r z = 0 :=
  weights_eq_zero_of_not_mem r z hz

/-- The averaging weights are even, so the reflected coefficient
is simply the prescribed real weight on the entire lattice. -/
theorem averagingCoefficient_weights (r : ℕ) (z : Lattice) :
    averagingCoefficient (covarianceBox r) (weights r) z = (weights r z : ℂ) := by
  by_cases h : -z ∈ covarianceBox r
  · rw [averagingCoefficient, if_pos h, weights_neg]
  · rw [averagingCoefficient, if_neg h]
    have hz := weights_zero r h
    rw [weights_neg] at hz
    rw [hz, Complex.ofReal_zero]

/-- The convolution with these symmetric weights is the finite average
over the stated square. -/
theorem convolution_explicit_average_apply (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (u : Lp ℂ p (law D)) :
    convolutionOperator D p (averagingCoefficient (covarianceBox r) (weights r)) u =
      ∑ z ∈ covarianceBox r, weights r z • translateLp D p z u := by
  classical
  rw [convolutionOperator_apply D p (summable_averagingCoefficient _ _)]
  rw [tsum_eq_sum (s := covarianceBox r)]
  · simp only [averagingCoefficient_weights, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  · intro z hz
    rw [averagingCoefficient_weights, weights_zero r hz, Complex.ofReal_zero, zero_smul]

private lemma mem_box_add_step (r : ℕ) (z : Lattice) (i : Fin 2)
    (hz : z + step i ∈ covarianceBox r) : z ∈ covarianceBox (r+1) := by
  rw [mem_box_iff] at hz ⊢
  fin_cases i
  · change -(r : ℤ) ≤ z.1 + 1 ∧ z.1 + 1 ≤ (r : ℤ) ∧
      -(r : ℤ) ≤ z.2 + 0 ∧ z.2 + 0 ≤ (r : ℤ) at hz
    push_cast
    omega
  · change -(r : ℤ) ≤ z.1 + 0 ∧ z.1 + 0 ≤ (r : ℤ) ∧
      -(r : ℤ) ≤ z.2 + 1 ∧ z.2 + 1 ≤ (r : ℤ) at hz
    push_cast
    omega

private lemma mem_box_succ (r : ℕ) (z : Lattice)
    (hz : z ∈ covarianceBox r) : z ∈ covarianceBox (r+1) := by
  rw [mem_box_iff] at hz ⊢
  push_cast
  omega

theorem translatedCoefficient_weights_sub_eq_zero (r : ℕ) (i : Fin 2)
    (z : Lattice) (hz : z ∉ covarianceBox (r+1)) :
    translatedCoefficient (-step i) (averagingCoefficient (covarianceBox r) (weights r)) z -
      averagingCoefficient (covarianceBox r) (weights r) z = 0 := by
  simp only [translatedCoefficient, sub_neg_eq_add, averagingCoefficient_weights]
  rw [weights_zero r (fun h => hz (mem_box_add_step r z i h)),
    weights_zero r (fun h => hz (mem_box_succ r z h)), Complex.ofReal_zero, sub_self]

theorem norm_translatedCoefficient_weights_sub_le (r : ℕ) (hr : 1 ≤ r)
    (i : Fin 2) (z : Lattice) :
    ‖translatedCoefficient (-step i) (averagingCoefficient (covarianceBox r) (weights r)) z -
      averagingCoefficient (covarianceBox r) (weights r) z‖ ≤ 64 / (r : ℝ)^3 := by
  simp only [translatedCoefficient, sub_neg_eq_add, averagingCoefficient_weights,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases z with ⟨x,y⟩
  fin_cases i
  · change |weights r (x+1,y+0) - weights r (x,y)| ≤ _
    simpa only [add_zero] using abs_weights_firstDifference_horizontal r hr x y
  · change |weights r (x+0,y+1) - weights r (x,y)| ≤ _
    rw [add_zero, (weights_symmetries r x (y+1)).2.2.symm,
      (weights_symmetries r x y).2.2.symm]
    exact abs_weights_firstDifference_horizontal r hr y x

private lemma coefficient_card_bound (r : ℕ) (hr : 1 ≤ r) :
    (((2 * (r+1) + 1)^2 : ℕ) : ℝ) * (64 / (r : ℝ)^3) ≤ 1600 / (r : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := by linarith
  have h : 2 * ((r : ℝ)+1) + 1 ≤ 5 * (r : ℝ) := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((r : ℝ)+1) + 1) h 2
  push_cast
  calc
    _ ≤ (5*(r:ℝ))^2 * (64/(r:ℝ)^3) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by field_simp; ring

/-- The explicit weights contract the stationary norm and reduce both
backward differences by order 1/r. -/
theorem explicit_average_norms (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (hr : 1 ≤ r)
    (v : Lp ℂ p (law D)) :
    let u := convolutionOperator D p (averagingCoefficient (covarianceBox r) (weights r)) v
    ‖u‖ ≤ ‖v‖ ∧
      ∀ i : Fin 2, ‖translateLp D p (-step i) u - u‖ ≤
        (1600 / (r : ℝ)) * ‖v‖ := by
  dsimp only
  refine ⟨norm_average_le D p _ _ v (fun z _ => weights_nonneg r hr z)
    (sum_weights r hr), fun i => ?_⟩
  have h := norm_translate_sub_convolutionOperator_le D p (-step i)
    (summable_averagingCoefficient (covarianceBox r) (weights r)) v
    (r+1) (64/(r:ℝ)^3)
    (fun z hz => translatedCoefficient_weights_sub_eq_zero r i z hz)
    (fun z _ => norm_translatedCoefficient_weights_sub_le r hr i z)
  exact h.trans (mul_le_mul_of_nonneg_right (coefficient_card_bound r hr) (norm_nonneg _))

/-- Both physical forcings of the explicit average have the required
order 1/r, at every finite exponent, including 8. -/
theorem explicit_average_forcings (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (hr : 1 ≤ r)
    (v : Lp ℂ p (law D)) :
    let u := convolutionOperator D p (averagingCoefficient (covarianceBox r) (weights r)) v
    ‖phaseForcingOne D p u‖ ≤ (3200 / (r : ℝ)) * ‖v‖ ∧
      ‖phaseForcingTwo D p u‖ ≤ (3200 / (r : ℝ)) * ‖v‖ := by
  dsimp only
  have h := (explicit_average_norms D p r hr v).2
  constructor
  · calc
      _ ≤ 2 * ‖translateLp D p (-step 1) _ - _‖ :=
        norm_phaseForcingOne_le_backwardDifference D p _
      _ ≤ 2 * ((1600/(r:ℝ)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (h 1) (by norm_num)
      _ = _ := by ring
  · calc
      _ ≤ 2 * ‖translateLp D p (-step 0) _ - _‖ :=
        norm_phaseForcingTwo_le_backwardDifference D p _
      _ ≤ 2 * ((1600/(r:ℝ)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left (h 0) (by norm_num)
      _ = _ := by ring

end

end SquareIce.Analysis.O2ExplicitAveraging
