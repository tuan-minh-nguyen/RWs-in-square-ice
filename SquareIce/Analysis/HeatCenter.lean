import SquareIce.Analysis.BesselNormalization
import SquareIce.Analysis.HeatMultiplier

/-!
# The central value of the classical lattice heat kernel

This file proves the exact normalized cosine-integral formula for the order-zero
modified Bessel function.  The proof expands the exponential, integrates the
series using an explicit summable majorant, and evaluates the cosine moments by
their two-step integral recurrence.  No Fourier inversion theorem is used.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce.MassiveHeat
noncomputable section

/-- The unnormalized `n`-th cosine moment on the fundamental period. -/
def cosineMoment (n : ℕ) : ℝ := ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ n

lemma cosineMoment_add_two (n : ℕ) :
    cosineMoment (n + 2) = (n + 1) / (n + 2) * cosineMoment n := by
  unfold cosineMoment
  rw [integral_cos_pow]
  simp

lemma cosineMoment_zero : cosineMoment 0 = 2 * Real.pi := by
  simp [cosineMoment, intervalIntegral.integral_const]
  ring

lemma cosineMoment_one : cosineMoment 1 = 0 := by
  simp [cosineMoment, integral_cos]

/-- The even cosine moments in factorial form. -/
theorem cosineMoment_even (j : ℕ) :
    cosineMoment (2 * j) = 2 * Real.pi * ((2 * j).factorial : ℝ) /
      (4 ^ j * (j.factorial : ℝ) ^ 2) := by
  induction j with
  | zero => simp [cosineMoment_zero]
  | succ j ih =>
      have hrec := cosineMoment_add_two (2 * j)
      rw [show 2 * j + 2 = 2 * (j + 1) by omega] at hrec
      rw [hrec, ih]
      have hfac_even : ((2 * (j + 1)).factorial : ℝ) =
          (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast
        ring
      have hfac : ((j + 1).factorial : ℝ) =
          ((j : ℝ) + 1) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hfac_even, hfac, pow_succ]
      have hj : (j.factorial : ℝ) ≠ 0 := by positivity
      have heven : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-- Every odd cosine moment on the symmetric period vanishes. -/
theorem cosineMoment_odd (j : ℕ) : cosineMoment (2 * j + 1) = 0 := by
  induction j with
  | zero => exact cosineMoment_one
  | succ j ih =>
      have hrec := cosineMoment_add_two (2 * j + 1)
      rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega] at hrec
      rw [hrec, ih, mul_zero]

/-- The `n`-th term in the exponential series of `exp (2s cos θ)`. -/
def expCosTerm (s : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (2 * s * Real.cos θ) ^ n / (n.factorial : ℝ)

lemma integral_expCosTerm (s : ℝ) (n : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, expCosTerm s n θ) =
      (2 * s) ^ n / (n.factorial : ℝ) * cosineMoment n := by
  simp only [expCosTerm, mul_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  unfold cosineMoment
  ring

lemma integral_expCosTerm_even (s : ℝ) (j : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, expCosTerm s (2 * j) θ) =
      2 * Real.pi * (s ^ (2 * j) /
        ((j.factorial : ℝ) * (j.factorial : ℝ))) := by
  rw [integral_expCosTerm, cosineMoment_even]
  have hpow : (2 * s) ^ (2 * j) = 4 ^ j * s ^ (2 * j) := by
    rw [mul_pow, pow_mul]
    norm_num
  rw [hpow]
  have hfac : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have hjfac : (j.factorial : ℝ) ≠ 0 := by positivity
  have hfour : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

lemma integral_expCosTerm_odd (s : ℝ) (j : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, expCosTerm s (2 * j + 1) θ) = 0 := by
  rw [integral_expCosTerm, cosineMoment_odd, mul_zero]

/-- Termwise integration of the exponential series is justified by the
constant summable majorant `|2s|^n / n!` on the bounded period. -/
theorem hasSum_integral_expCosTerm (s : ℝ) :
    HasSum (fun n : ℕ => ∫ θ in (-Real.pi)..Real.pi, expCosTerm s n θ)
      (∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * s * Real.cos θ)) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n (_θ : ℝ) => |2 * s| ^ n / (n.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
  · intro n
    apply Continuous.aestronglyMeasurable
    unfold expCosTerm
    fun_prop
  · intro n
    filter_upwards with θ
    intro _hθ
    unfold expCosTerm
    have hcos : ‖Real.cos θ‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hmul : ‖2 * s * Real.cos θ‖ ≤ |2 * s| := by
      rw [norm_mul, Real.norm_eq_abs]
      calc
        |2 * s| * ‖Real.cos θ‖ ≤ |2 * s| * 1 :=
          mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
        _ = |2 * s| := mul_one _
    rw [norm_div, norm_pow, norm_natCast]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hmul n) (by positivity)
  · filter_upwards with θ
    intro _hθ
    exact Real.summable_pow_div_factorial |2 * s|
  · exact intervalIntegrable_const
  · filter_upwards with θ
    intro _hθ
    simpa only [expCosTerm, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (2 * s * Real.cos θ))

lemma modifiedBesselI_zero_two_mul (s : ℝ) :
    modifiedBesselI 0 (2 * s) =
      ∑' j : ℕ, s ^ (2 * j) /
        ((j.factorial : ℝ) * (j.factorial : ℝ)) := by
  unfold modifiedBesselI besselSeriesTerm
  simp only [Nat.add_zero, show 2 * s / 2 = s by ring]

/-- The exponential cosine integral is exactly the order-zero Bessel series,
including the `2π` normalization of the full-period integral. -/
theorem integral_exp_two_mul_cos (s : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * s * Real.cos θ)) =
      2 * Real.pi * modifiedBesselI 0 (2 * s) := by
  have hsum := hasSum_integral_expCosTerm s
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := by
    intro a b hab
    change 2 * a = 2 * b at hab
    omega
  have heven : Summable
      (fun j : ℕ => ∫ θ in (-Real.pi)..Real.pi, expCosTerm s (2 * j) θ) := by
    simpa only [Function.comp_def] using hsum.summable.comp_injective hinj
  have hodd : HasSum
      (fun j : ℕ => ∫ θ in (-Real.pi)..Real.pi, expCosTerm s (2 * j + 1) θ) 0 := by
    simpa only [integral_expCosTerm_odd] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  have hsplit := HasSum.even_add_odd
    (f := fun n : ℕ => ∫ θ in (-Real.pi)..Real.pi, expCosTerm s n θ)
    heven.hasSum hodd
  have hInt :
      (∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * s * Real.cos θ)) =
        ∑' j : ℕ, ∫ θ in (-Real.pi)..Real.pi, expCosTerm s (2 * j) θ := by
    exact (hsum.unique hsplit).trans (add_zero _)
  calc
    (∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * s * Real.cos θ)) =
        ∑' j : ℕ, ∫ θ in (-Real.pi)..Real.pi, expCosTerm s (2 * j) θ := hInt
    _ = ∑' j : ℕ, 2 * Real.pi * (s ^ (2 * j) /
          ((j.factorial : ℝ) * (j.factorial : ℝ))) :=
      tsum_congr (integral_expCosTerm_even s)
    _ = 2 * Real.pi * ∑' j : ℕ, s ^ (2 * j) /
          ((j.factorial : ℝ) * (j.factorial : ℝ)) := tsum_mul_left
    _ = 2 * Real.pi * modifiedBesselI 0 (2 * s) := by
      rw [modifiedBesselI_zero_two_mul]

/-- The normalized order-zero Bessel/cosine-average identity. -/
theorem modifiedBesselI_zero_eq_cosineAverage (s : ℝ) :
    modifiedBesselI 0 (2 * s) =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * s * Real.cos θ) := by
  rw [integral_exp_two_mul_cos]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

lemma returnIntegrand_eq_exp_neg_mul_exp_cos (s θ : ℝ) :
    returnIntegrand s θ =
      Real.exp (-2 * s) * Real.exp (2 * s * Real.cos θ) := by
  unfold returnIntegrand
  rw [← Real.exp_add]
  congr 1
  ring

/-- The return amplitude has the explicit exponential-times-Bessel form. -/
theorem returnAmplitude_eq_exp_mul_modifiedBesselI (s : ℝ) :
    returnAmplitude s =
      Real.exp (-2 * s) * modifiedBesselI 0 (2 * s) := by
  unfold returnAmplitude
  simp_rw [returnIntegrand_eq_exp_neg_mul_exp_cos]
  rw [intervalIntegral.integral_const_mul, integral_exp_two_mul_cos]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-- The actual central-value identity for the integrated classical walk kernel.
No nonnegativity hypothesis on `s` is needed for this algebraic/analytic
identity; in particular it holds on the required range `0 ≤ s`. -/
theorem classicalWalkKernel_zero_eq_returnAmplitude (s : ℝ) :
    classicalWalkKernel s 0 = returnAmplitude s := by
  unfold classicalWalkKernel
  simp only [Int.natAbs_zero]
  exact (returnAmplitude_eq_exp_mul_modifiedBesselI s).symm

#print axioms cosineMoment_even
#print axioms hasSum_integral_expCosTerm
#print axioms integral_exp_two_mul_cos
#print axioms modifiedBesselI_zero_eq_cosineAverage
#print axioms classicalWalkKernel_zero_eq_returnAmplitude

end
end SquareIce.MassiveHeat
