import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-!
# Order monotonicity of integer modified Bessel functions

We use the normalization
`Iₙ(x) = Σₖ (x/2)^(2k+n) / (k! (k+n)!)`.
The proof of order monotonicity is a global AM--GM pairing of adjacent terms;
in particular, it is not a termwise ratio argument and works for arbitrarily
large nonnegative `x`.
-/

namespace SquareIce
namespace MassiveHeat

open scoped BigOperators

/-- The summand in the integer modified-Bessel series, with argument `y`. -/
noncomputable def besselSeriesTerm (n k : ℕ) (y : ℝ) : ℝ :=
  y ^ (2 * k + n) / ((k.factorial : ℝ) * ((k + n).factorial : ℝ))

/-- Integer modified Bessel function of the first kind, with its standard
power-series normalization. -/
noncomputable def modifiedBesselI (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, besselSeriesTerm n k (x / 2)

lemma besselSeriesTerm_nonneg {y : ℝ} (hy : 0 ≤ y) (n k : ℕ) :
    0 ≤ besselSeriesTerm n k y := by
  unfold besselSeriesTerm
  positivity

lemma summable_besselSeriesTerm (n : ℕ) (y : ℝ) :
    Summable (fun k : ℕ => besselSeriesTerm n k y) := by
  have hmajorant : Summable
      (fun k : ℕ => |y| ^ n * ((|y| ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (|y| ^ 2)).mul_left (|y| ^ n)
  apply Summable.of_norm_bounded hmajorant
  intro k
  have hfac : (1 : ℝ) ≤ ((k + n).factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_pos (k + n))
  have hden : (k.factorial : ℝ) ≤
      (k.factorial : ℝ) * ((k + n).factorial : ℝ) := by
    calc
      (k.factorial : ℝ) = (k.factorial : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k.factorial : ℝ) * ((k + n).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
  have hpow : |y| ^ (2 * k + n) = |y| ^ n * (|y| ^ 2) ^ k := by
    rw [pow_add, pow_mul]
    ring
  simp only [besselSeriesTerm, norm_div, norm_pow, norm_mul, norm_natCast,
    Real.norm_eq_abs]
  rw [hpow]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

lemma summable_modifiedBesselI (n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ => besselSeriesTerm n k (x / 2)) :=
  summable_besselSeriesTerm n (x / 2)


/-- If nonnegative sequences satisfy the adjacent geometric-mean bound, then
AM--GM and one telescoping reindexing compare their sums. -/
lemma tsum_le_tsum_of_sq_le_mul {E O : ℕ → ℝ}
    (hE : ∀ k, 0 ≤ E k) (hO : ∀ k, 0 ≤ O k)
    (hEs : Summable E) (hOs : Summable O)
    (hsq : ∀ k, O k ^ 2 ≤ E k * E (k + 1)) :
    ∑' k, O k ≤ ∑' k, E k := by
  have hshift : Summable (fun k => E (k + 1)) := (summable_nat_add_iff 1).2 hEs
  have hpoint (k : ℕ) : O k ≤ (2 : ℝ)⁻¹ * (E k + E (k + 1)) := by
    have hsquare : (2 * O k) ^ 2 ≤ (E k + E (k + 1)) ^ 2 := by
      nlinarith [sq_nonneg (E k - E (k + 1)), hsq k]
    have h := (sq_le_sq₀ (by nlinarith [hO k])
      (by nlinarith [hE k, hE (k + 1)])).mp hsquare
    linarith
  have hRs : Summable (fun k => (2 : ℝ)⁻¹ * (E k + E (k + 1))) :=
    (hEs.add hshift).mul_left (2 : ℝ)⁻¹
  have hcomp := hOs.tsum_le_tsum hpoint hRs
  calc
    ∑' k, O k ≤ ∑' k, (2 : ℝ)⁻¹ * (E k + E (k + 1)) := hcomp
    _ = (2 : ℝ)⁻¹ * ((∑' k, E k) + ∑' k, E (k + 1)) := by
      rw [tsum_mul_left, hEs.tsum_add hshift]
    _ ≤ ∑' k, E k := by
      rw [hEs.tsum_eq_zero_add]
      have h0 := hE 0
      norm_num
      linarith


/-- The Bessel-specific adjacent-product bound.  It holds for every real `y`;
the sign of `y` cancels in the squared and product numerators. -/
lemma besselSeriesTerm_succ_sq_le (n k : ℕ) (y : ℝ) :
    (besselSeriesTerm (n + 1) k y) ^ 2 ≤
      besselSeriesTerm n k y * besselSeriesTerm n (k + 1) y := by
  have hnum : (y ^ (2 * k + (n + 1))) ^ 2 =
      y ^ (2 * k + n) * y ^ (2 * (k + 1) + n) := by
    simp only [pow_two, ← pow_add]
    congr 1
    omega
  have hC : ((k + n + 1).factorial : ℝ) =
      ((k : ℝ) + n + 1) * ((k + n).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hK : ((k + 1).factorial : ℝ) =
      ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hQ : 0 ≤ (k.factorial : ℝ) ^ 2 * ((k + n).factorial : ℝ) ^ 2 *
      ((k : ℝ) + n + 1) := by positivity
  have hden :
      ((k.factorial : ℝ) * ((k + n).factorial : ℝ)) *
          (((k + 1).factorial : ℝ) * ((k + n + 1).factorial : ℝ)) ≤
        ((k.factorial : ℝ) * ((k + n + 1).factorial : ℝ)) ^ 2 := by
    calc
      ((k.factorial : ℝ) * ((k + n).factorial : ℝ)) *
          (((k + 1).factorial : ℝ) * ((k + n + 1).factorial : ℝ)) =
          ((k.factorial : ℝ) ^ 2 * ((k + n).factorial : ℝ) ^ 2 *
            ((k : ℝ) + n + 1)) * ((k : ℝ) + 1) := by
              simp only [hC, hK]
              ring
      _ ≤ ((k.factorial : ℝ) ^ 2 * ((k + n).factorial : ℝ) ^ 2 *
            ((k : ℝ) + n + 1)) * ((k : ℝ) + n + 1) := by
              apply mul_le_mul_of_nonneg_left _ hQ
              exact_mod_cast (show k + 1 ≤ k + n + 1 by omega)
      _ = ((k.factorial : ℝ) * ((k + n + 1).factorial : ℝ)) ^ 2 := by
              simp only [hC]
              ring
  simp only [besselSeriesTerm]
  rw [show k + (n + 1) = k + n + 1 by omega,
    show k + 1 + n = k + n + 1 by omega]
  rw [div_pow, div_mul_div_comm, ← hnum]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden


/-- Order monotonicity of the auxiliary Bessel series for every nonnegative
argument.  Adjacent terms of the order-`n` series dominate the order-`n+1`
series after AM--GM; no restriction on the size of `y` is needed. -/
theorem tsum_besselSeriesTerm_succ_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑' k : ℕ, besselSeriesTerm (n + 1) k y ≤ ∑' k : ℕ, besselSeriesTerm n k y := by
  apply tsum_le_tsum_of_sq_le_mul
    (fun k => besselSeriesTerm_nonneg hy n k)
    (fun k => besselSeriesTerm_nonneg hy (n + 1) k)
    (summable_besselSeriesTerm n y) (summable_besselSeriesTerm (n + 1) y)
  intro k
  exact besselSeriesTerm_succ_sq_le n k y

lemma modifiedBesselI_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ modifiedBesselI n x := by
  apply tsum_nonneg
  intro k
  exact besselSeriesTerm_nonneg (by positivity) n k

/-- The exact order-monotonicity input for the classical walk's heat kernel. -/
theorem modifiedBesselI_succ_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    modifiedBesselI (n + 1) x ≤ modifiedBesselI n x := by
  exact tsum_besselSeriesTerm_succ_le n (by positivity : 0 ≤ x / 2)

/-- The order is nonincreasing on all natural-number orders. -/
theorem modifiedBesselI_antitone {x : ℝ} (hx : 0 ≤ x) :
    Antitone (fun n : ℕ => modifiedBesselI n x) :=
  antitone_nat_of_succ_le (fun n => modifiedBesselI_succ_le n hx)

/-- The zeroth order at zero is one, with no hidden normalization factor. -/
theorem modifiedBesselI_zero_zero : modifiedBesselI 0 0 = 1 := by
  unfold modifiedBesselI
  rw [tsum_eq_single 0]
  · norm_num [besselSeriesTerm]
  · intro k hk
    have hexp : 2 * k ≠ 0 := by omega
    simp [besselSeriesTerm, hexp]

/-- The one-dimensional continuous-time classical-walk kernel used by the
paper: `p_s(k) = exp (-2s) I_|k|(2s)`.  Its total-mass and Fourier identities
are deliberately not part of this definition or of the present theorem. -/
noncomputable def classicalWalkKernel (s : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-2 * s) * modifiedBesselI k.natAbs (2 * s)

lemma classicalWalkKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    0 ≤ classicalWalkKernel s k :=
  mul_nonneg (Real.exp_nonneg _) (modifiedBesselI_nonneg _ (by positivity))

lemma classicalWalkKernel_even (s : ℝ) (k : ℤ) :
    classicalWalkKernel s (-k) = classicalWalkKernel s k := by
  unfold classicalWalkKernel
  rw [Int.natAbs_neg]

/-- This is syntactically the `hpm` premise of `tsum_product_diffs_same` in `HeatMultiplier.lean`, specialized
to the actual exponential-times-Bessel classical-walk kernel. -/
theorem classicalWalkKernel_succ_le_nat {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    classicalWalkKernel s ((n : ℤ) + 1) ≤ classicalWalkKernel s (n : ℤ) := by
  have hI := modifiedBesselI_succ_le n (show 0 ≤ 2 * s by positivity)
  unfold classicalWalkKernel
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.natAbs_natCast, Int.natAbs_natCast]
  exact mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)

end MassiveHeat
end SquareIce
