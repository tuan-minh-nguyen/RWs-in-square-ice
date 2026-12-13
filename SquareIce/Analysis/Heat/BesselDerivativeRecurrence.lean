import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology
import SquareIce.Analysis.Heat.BesselNormalization

/-!
# Differentiation of the series-defined integer modified Bessel functions

The series is differentiated at its actual `y`-argument. A local uniform
majorant is supplied by a factorial series at `2 * (R + 1)`; no complex
Jacobi--Anger identity and no interchange of a time integral is assumed.
-/

open scoped BigOperators Topology
open Filter Set

namespace SquareIce.MassiveHeat

noncomputable section

/-- The Bessel power series before substituting `y = x / 2`. -/
noncomputable def besselSeriesY (n : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, besselSeriesTerm n k y

/-- The ordinary derivative of one Bessel series coefficient with respect to
its displayed argument `y`. The natural subtraction is harmless because the
factor `2*k+n` vanishes when the exponent is zero. -/
noncomputable def besselSeriesYDerivTerm (n k : ℕ) (y : ℝ) : ℝ :=
  ((2 * k + n : ℕ) : ℝ) * y ^ (2 * k + n - 1) /
    ((k.factorial : ℝ) * ((k + n).factorial : ℝ))

lemma modifiedBesselI_eq_besselSeriesY (n : ℕ) (x : ℝ) :
    modifiedBesselI n x = besselSeriesY n (x / 2) := rfl

lemma summable_besselSeriesY (n : ℕ) (y : ℝ) :
    Summable (fun k => besselSeriesTerm n k y) :=
  summable_besselSeriesTerm n y

lemma hasDerivAt_besselSeriesTerm (n k : ℕ) (y : ℝ) :
    HasDerivAt (fun z => besselSeriesTerm n k z)
      (besselSeriesYDerivTerm n k y) y := by
  unfold besselSeriesTerm besselSeriesYDerivTerm
  simpa only [Pi.pow_apply, id_eq, mul_one] using
    ((hasDerivAt_id y).pow (2 * k + n)).div_const
      ((k.factorial : ℝ) * ((k + n).factorial : ℝ))

/-- The elementary bound `m*R^(m-1) ≤ (2*(R+1))^m` for nonnegative `R`.
It is deliberately crude; the unchanged factorial denominator is what makes
the resulting majorant summable. -/
lemma natCast_mul_pow_pred_le (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (m : ℝ) * R ^ (m - 1) ≤ (2 * (R + 1)) ^ m := by
  have hR1 : (0 : ℝ) ≤ R + 1 := by linarith
  have hR1' : (1 : ℝ) ≤ R + 1 := by linarith
  have hpred : R ^ (m - 1) ≤ (R + 1) ^ m := by
    calc
      R ^ (m - 1) ≤ (R + 1) ^ (m - 1) :=
        pow_le_pow_left₀ hR (by linarith) _
      _ ≤ (R + 1) ^ m := pow_le_pow_right₀ hR1' (Nat.sub_le _ _)
  have hm : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    (m : ℝ) * R ^ (m - 1) ≤ (m : ℝ) * (R + 1) ^ m :=
      mul_le_mul_of_nonneg_left hpred (Nat.cast_nonneg _)
    _ ≤ (2 : ℝ) ^ m * (R + 1) ^ m :=
      mul_le_mul_of_nonneg_right hm (pow_nonneg hR1 _)
    _ = (2 * (R + 1)) ^ m := (mul_pow 2 (R + 1) m).symm

lemma norm_besselSeriesYDerivTerm_le {R y : ℝ}
    (hR : 0 ≤ R) (hy : |y| ≤ R) (n k : ℕ) :
    ‖besselSeriesYDerivTerm n k y‖ ≤
      besselSeriesTerm n k (2 * (R + 1)) := by
  have hy0 : (0 : ℝ) ≤ |y| := abs_nonneg y
  have hbase : (((2 * k + n : ℕ) : ℝ)) * |y| ^ (2 * k + n - 1) ≤
      (2 * (R + 1)) ^ (2 * k + n) := by
    calc
      (((2 * k + n : ℕ) : ℝ)) * |y| ^ (2 * k + n - 1) ≤
          (((2 * k + n : ℕ) : ℝ)) * R ^ (2 * k + n - 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hy0 hy _) (Nat.cast_nonneg _)
      _ ≤ (2 * (R + 1)) ^ (2 * k + n) :=
        natCast_mul_pow_pred_le (2 * k + n) hR
  have hden : (0 : ℝ) < (k.factorial : ℝ) * ((k + n).factorial : ℝ) := by
    positivity
  simp only [besselSeriesYDerivTerm, besselSeriesTerm, norm_div, norm_mul,
    norm_pow, norm_natCast, Real.norm_eq_abs]
  exact (div_le_div_iff_of_pos_right hden).2 hbase

/-- Coefficient-level summability of the differentiated series. -/
lemma summable_besselSeriesYDerivTerm (n : ℕ) (y : ℝ) :
    Summable (fun k => besselSeriesYDerivTerm n k y) := by
  let R := |y| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply Summable.of_norm_bounded
    (summable_besselSeriesTerm n (2 * (R + 1)))
  intro k
  exact norm_besselSeriesYDerivTerm_le hR (by dsimp [R]; linarith) n k

/-- Termwise differentiation is justified on every bounded open interval,
and hence at every real point. -/
lemma hasDerivAt_besselSeriesY_tsum (n : ℕ) (y : ℝ) :
    HasDerivAt (fun z => besselSeriesY n z)
      (∑' k : ℕ, besselSeriesYDerivTerm n k y) y := by
  let R := |y| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hyabs : |y| < R := by dsimp [R]; linarith
  have hy : y ∈ Set.Ioo (-R) R := abs_lt.mp hyabs
  have hzero : (0 : ℝ) ∈ Set.Ioo (-R) R := by constructor <;> linarith
  unfold besselSeriesY
  exact hasDerivAt_tsum_of_isPreconnected
    (u := fun k => besselSeriesTerm n k (2 * (R + 1)))
    (t := Set.Ioo (-R) R) (y₀ := 0)
    (summable_besselSeriesTerm n (2 * (R + 1))) isOpen_Ioo isPreconnected_Ioo
    (fun k z _ => hasDerivAt_besselSeriesTerm n k z)
    (fun k z hz => norm_besselSeriesYDerivTerm_le hR.le (abs_lt.2 hz).le n k)
    hzero (by simpa using summable_besselSeriesTerm n 0) hy

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

noncomputable section

/-- The order-`q` series shifted by one summation index, with a zero inserted
at index zero. -/
noncomputable def besselSeriesShiftTerm (q k : ℕ) (y : ℝ) : ℝ :=
  match k with
  | 0 => 0
  | j + 1 => besselSeriesTerm q j y

lemma summable_besselSeriesShiftTerm (q : ℕ) (y : ℝ) :
    Summable (fun k => besselSeriesShiftTerm q k y) := by
  apply (summable_nat_add_iff
    (f := fun k => besselSeriesShiftTerm q k y) 1).1
  simpa [besselSeriesShiftTerm, Nat.add_comm] using summable_besselSeriesTerm q y

lemma tsum_besselSeriesShiftTerm (q : ℕ) (y : ℝ) :
    (∑' k, besselSeriesShiftTerm q k y) = besselSeriesY q y := by
  rw [(summable_besselSeriesShiftTerm q y).tsum_eq_zero_add]
  simp only [besselSeriesShiftTerm, zero_add]
  rfl

/-- Order zero is exceptional: both halves of the usual adjacent-order
formula reindex to order one. -/
lemma besselSeriesYDerivTerm_zero (k : ℕ) (y : ℝ) :
    besselSeriesYDerivTerm 0 k y = 2 * besselSeriesShiftTerm 1 k y := by
  cases k with
  | zero => simp [besselSeriesYDerivTerm, besselSeriesShiftTerm]
  | succ k =>
      simp only [besselSeriesYDerivTerm, besselSeriesShiftTerm, besselSeriesTerm,
        Nat.add_zero]
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      rw [Nat.factorial_succ (n := k)]
      push_cast
      field_simp [Nat.factorial_ne_zero]

/-- For positive order, the derivative splits into the unshifted preceding
order and the once-shifted following order. -/
lemma besselSeriesYDerivTerm_succ (n k : ℕ) (y : ℝ) :
    besselSeriesYDerivTerm (n + 1) k y =
      besselSeriesTerm n k y + besselSeriesShiftTerm (n + 2) k y := by
  cases k with
  | zero =>
      simp only [besselSeriesYDerivTerm, besselSeriesTerm,
        besselSeriesShiftTerm, Nat.mul_zero, Nat.zero_add,
        Nat.factorial_zero, Nat.cast_one, one_mul]
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp [Nat.factorial_ne_zero]
      ring
  | succ k =>
      simp only [besselSeriesYDerivTerm, besselSeriesTerm,
        besselSeriesShiftTerm]
      rw [show 2 * (k + 1) + (n + 1) - 1 = 2 * (k + 1) + n by omega,
        show k + (n + 2) = (k + n + 1) + 1 by omega,
        show k + 1 + (n + 1) = (k + n + 1) + 1 by omega,
        Nat.factorial_succ (n := k), Nat.factorial_succ (n := k + n + 1)]
      push_cast
      field_simp [Nat.factorial_ne_zero]
      ring

lemma tsum_besselSeriesYDerivTerm_zero (y : ℝ) :
    (∑' k, besselSeriesYDerivTerm 0 k y) = 2 * besselSeriesY 1 y := by
  calc
    (∑' k, besselSeriesYDerivTerm 0 k y) =
        ∑' k, 2 * besselSeriesShiftTerm 1 k y := by
      apply tsum_congr
      intro k
      exact besselSeriesYDerivTerm_zero k y
    _ = 2 * ∑' k, besselSeriesShiftTerm 1 k y := tsum_mul_left
    _ = 2 * besselSeriesY 1 y := by rw [tsum_besselSeriesShiftTerm]

lemma tsum_besselSeriesYDerivTerm_succ (n : ℕ) (y : ℝ) :
    (∑' k, besselSeriesYDerivTerm (n + 1) k y) =
      besselSeriesY n y + besselSeriesY (n + 2) y := by
  calc
    (∑' k, besselSeriesYDerivTerm (n + 1) k y) =
        ∑' k, (besselSeriesTerm n k y + besselSeriesShiftTerm (n + 2) k y) := by
      apply tsum_congr
      intro k
      exact besselSeriesYDerivTerm_succ n k y
    _ = (∑' k, besselSeriesTerm n k y) +
        ∑' k, besselSeriesShiftTerm (n + 2) k y :=
      (summable_besselSeriesTerm n y).tsum_add
        (summable_besselSeriesShiftTerm (n + 2) y)
    _ = besselSeriesY n y + besselSeriesY (n + 2) y := by
      rw [tsum_besselSeriesShiftTerm]
      rfl

/-- The order-zero ordinary derivative formula for the actual series. -/
theorem hasDerivAt_besselSeriesY_zero (y : ℝ) :
    HasDerivAt (fun z => besselSeriesY 0 z) (2 * besselSeriesY 1 y) y := by
  convert hasDerivAt_besselSeriesY_tsum 0 y using 1
  exact (tsum_besselSeriesYDerivTerm_zero y).symm

/-- The positive-order ordinary derivative formula, including exact
coefficient summability through `hasDerivAt_besselSeriesY_tsum`. -/
theorem hasDerivAt_besselSeriesY_succ (n : ℕ) (y : ℝ) :
    HasDerivAt (fun z => besselSeriesY (n + 1) z)
      (besselSeriesY n y + besselSeriesY (n + 2) y) y := by
  convert hasDerivAt_besselSeriesY_tsum (n + 1) y using 1
  exact (tsum_besselSeriesYDerivTerm_succ n y).symm

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

noncomputable section

/-- `I₀'(x) = I₁(x)` for the canonical `modifiedBesselI`. -/
theorem hasDerivAt_modifiedBesselI_zero (x : ℝ) :
    HasDerivAt (modifiedBesselI 0) (modifiedBesselI 1 x) x := by
  have hi : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) x := by
    convert (hasDerivAt_id x).div_const 2 using 1 <;> rfl
  have h := (hasDerivAt_besselSeriesY_zero (x / 2)).comp x hi
  change HasDerivAt (fun z => besselSeriesY 0 (z / 2)) (modifiedBesselI 1 x) x
  convert h using 1 <;> try rfl
  rw [modifiedBesselI_eq_besselSeriesY]
  ring

/-- For natural orders, `I_{n+1}'(x) = (I_n(x)+I_{n+2}(x))/2`. -/
theorem hasDerivAt_modifiedBesselI_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (modifiedBesselI (n + 1))
      ((modifiedBesselI n x + modifiedBesselI (n + 2) x) / 2) x := by
  have hi : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) x := by
    convert (hasDerivAt_id x).div_const 2 using 1 <;> rfl
  have h := (hasDerivAt_besselSeriesY_succ n (x / 2)).comp x hi
  change HasDerivAt (fun z => besselSeriesY (n + 1) (z / 2))
    ((modifiedBesselI n x + modifiedBesselI (n + 2) x) / 2) x
  convert h using 1 <;> try rfl
  simp only [modifiedBesselI_eq_besselSeriesY]
  ring

lemma hasDerivAt_modifiedBesselI_two_mul_zero (s : ℝ) :
    HasDerivAt (fun t => modifiedBesselI 0 (2 * t))
      (2 * modifiedBesselI 1 (2 * s)) s := by
  convert (hasDerivAt_modifiedBesselI_zero (2 * s)).comp s
    ((hasDerivAt_id s).const_mul (2 : ℝ)) using 1 <;> try rfl
  ring

lemma hasDerivAt_modifiedBesselI_two_mul_succ (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => modifiedBesselI (n + 1) (2 * t))
      (modifiedBesselI n (2 * s) + modifiedBesselI (n + 2) (2 * s)) s := by
  convert (hasDerivAt_modifiedBesselI_succ n (2 * s)).comp s
    ((hasDerivAt_id s).const_mul (2 : ℝ)) using 1 <;> try rfl
  ring

lemma hasDerivAt_exp_neg_two_mul (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-2 * t))
      (-2 * Real.exp (-2 * s)) s := by
  convert ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp using 1 <;>
    simp only [id_eq, one_mul, mul_comm]

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

noncomputable section

/-- Center case of the Skellam heat equation. -/
lemma hasDerivAt_classicalWalkKernel_zero (s : ℝ) :
    HasDerivAt (fun t => classicalWalkKernel t 0)
      (classicalWalkKernel s (-1) - 2 * classicalWalkKernel s 0 +
        classicalWalkKernel s 1) s := by
  have h := (hasDerivAt_exp_neg_two_mul s).mul
    (hasDerivAt_modifiedBesselI_two_mul_zero s)
  convert h using 1 <;> try rfl
  norm_num [classicalWalkKernel]
  ring

/-- Positive-index case of the Skellam heat equation. -/
lemma hasDerivAt_classicalWalkKernel_ofNatSucc (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => classicalWalkKernel t ((n + 1 : ℕ) : ℤ))
      (classicalWalkKernel s (((n + 1 : ℕ) : ℤ) - 1) -
        2 * classicalWalkKernel s ((n + 1 : ℕ) : ℤ) +
        classicalWalkKernel s (((n + 1 : ℕ) : ℤ) + 1)) s := by
  have hm : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
  have hp : (((n + 1 : ℕ) : ℤ) + 1) = ((n + 2 : ℕ) : ℤ) := by omega
  rw [hm, hp]
  have h := (hasDerivAt_exp_neg_two_mul s).mul
    (hasDerivAt_modifiedBesselI_two_mul_succ n s)
  convert h using 1 <;> try rfl
  simp only [classicalWalkKernel, Int.natAbs_natCast]
  ring

/-- Negative-index case of the Skellam heat equation. -/
lemma hasDerivAt_classicalWalkKernel_negSucc (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => classicalWalkKernel t (Int.negSucc n))
      (classicalWalkKernel s (Int.negSucc n - 1) -
        2 * classicalWalkKernel s (Int.negSucc n) +
        classicalWalkKernel s (Int.negSucc n + 1)) s := by
  have hm : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
  have hp : Int.negSucc n + 1 = -(n : ℤ) := by omega
  rw [hm, hp]
  have h := (hasDerivAt_exp_neg_two_mul s).mul
    (hasDerivAt_modifiedBesselI_two_mul_succ n s)
  convert h using 1 <;> try rfl
  simp only [classicalWalkKernel, Int.natAbs_negSucc, Int.natAbs_neg,
    Int.natAbs_natCast]
  ring

/-- The exact ordinary discrete heat equation for the canonical
series-defined Skellam kernel. No Fourier representation is involved. -/
theorem hasDerivAt_classicalWalkKernel (s : ℝ) (k : ℤ) :
    HasDerivAt (fun t => classicalWalkKernel t k)
      (classicalWalkKernel s (k - 1) - 2 * classicalWalkKernel s k +
        classicalWalkKernel s (k + 1)) s := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => exact hasDerivAt_classicalWalkKernel_zero s
      | succ n => exact hasDerivAt_classicalWalkKernel_ofNatSucc n s
  | negSucc n => exact hasDerivAt_classicalWalkKernel_negSucc n s

/-- `deriv` form of the actual Skellam heat equation. -/
theorem deriv_classicalWalkKernel (s : ℝ) (k : ℤ) :
    deriv (fun t => classicalWalkKernel t k) s =
      classicalWalkKernel s (k - 1) - 2 * classicalWalkKernel s k +
        classicalWalkKernel s (k + 1) :=
  (hasDerivAt_classicalWalkKernel s k).deriv

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

noncomputable section

/-- Positive orders vanish at zero, directly from their defining series. -/
lemma modifiedBesselI_succ_zero (n : ℕ) : modifiedBesselI (n + 1) 0 = 0 := by
  unfold modifiedBesselI
  calc
    (∑' k : ℕ, besselSeriesTerm (n + 1) k (0 / 2)) = ∑' _k : ℕ, (0 : ℝ) := by
      apply tsum_congr
      intro k
      simp [besselSeriesTerm, zero_pow (show 2 * k + (n + 1) ≠ 0 by omega)]
    _ = 0 := tsum_zero

/-- The one-dimensional walk starts at the point mass at zero. -/
lemma classicalWalkKernel_zero (k : ℤ) :
    classicalWalkKernel 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => simp [classicalWalkKernel, modifiedBesselI_zero_zero]
      | succ n =>
          have hnat : ((n : ℤ) + 1).natAbs = n + 1 := by
            rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
            exact Int.natAbs_natCast _
          simp only [classicalWalkKernel, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one,
            mul_zero, Real.exp_zero, one_mul]
          rw [hnat, if_neg (by positivity : ¬(n : ℤ) + 1 = 0)]
          exact modifiedBesselI_succ_zero n
  | negSucc n => simp [classicalWalkKernel, modifiedBesselI_succ_zero]

end
end SquareIce.MassiveHeat
