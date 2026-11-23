import SquareIce.Analysis.B2A2RawL2

/-!
# Directional massless limits of the mixed first-family symbols

The massless B2A2 diagonal limit `1` is already proved in
`B2A2RawL2`.  This file adds the exact anti-diagonal restriction and its limit
`-1`, together with the corresponding B1A1 formulas obtained from the literal
negative coordinate-swap identity.  Thus arbitrarily small neighbourhoods of
the zero frequency contain diagonal sectors with real part near `1` and
anti-diagonal sectors with real part near `-1`; in particular the massless
symbol has no continuous extension at the origin.

This is a direction-aware obstruction to a positive/sectorial or continuously
regularized low-frequency argument.  It is not a disproof of the genuine
mass-uniform Calderón--Zygmund estimate, and it proves no finite-`p`,
transference, `eq:mul1`, `thm:main`, or `qip` statement.
-/

open scoped Topology Real ComplexConjugate
open Filter
open SquareIce Transverse

namespace SquareIce.MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

/-- The useful product on an anti-diagonal, with no inverse or zero-division
convention hidden in the calculation. -/
theorem unitExp_sub_one_mul_neg_sub_one (t : ℝ) :
    (unitExp t - 1) * (unitExp (-t) - 1) =
      ((2 - 2 * Real.cos t : ℝ) : ℂ) := by
  rw [unitExp_eq_cos_add_sin, unitExp_eq_cos_add_sin, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

lemma masslessDenominator_antidiagonal (t : ℝ) :
    (massiveDenominator 0 t (-t) : ℂ) =
      2 * ((2 - 2 * Real.cos t : ℝ) : ℂ) := by
  unfold massiveDenominator massiveLambda
  rw [Real.cos_neg]
  push_cast
  ring

lemma massless_denominator_factor_ne_zero {t : ℝ}
    (ht0 : 0 < t) (ht2 : t < 2 * Real.pi) :
    (2 - 2 * Real.cos t : ℝ) ≠ 0 := by
  intro hz
  have hcos : Real.cos t = 1 := by linarith
  have hz' := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_pos]) ht2).mp hcos
  exact ht0.ne' hz'

/-- Exact massless anti-diagonal restriction of the literal B2A2 symbol. -/
theorem firstFamilyB2A2_massless_antidiagonal {t : ℝ}
    (ht : (2 - 2 * Real.cos t : ℝ) ≠ 0) :
    firstFamilyB2A2 0 t (-t) = -(unitExp (-t) + 1) / 2 := by
  have hnum : (unitExp (-t) - 1) * Transverse.A2 t (-t) =
      -((unitExp t - 1) * (unitExp (-t) - 1)) * (unitExp (-t) + 1) := by
    unfold Transverse.A2
    ring
  have htC : ((2 - 2 * Real.cos t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [firstFamilyB2A2, masslessDenominator_antidiagonal, hnum,
    unitExp_sub_one_mul_neg_sub_one]
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) htC)).2
  ring

/-- Exact massless anti-diagonal restriction of the literal B1A1 symbol. -/
theorem firstMassiveSymbol_massless_antidiagonal {t : ℝ}
    (ht : (2 - 2 * Real.cos t : ℝ) ≠ 0) :
    firstMassiveSymbol 0 t (-t) = (unitExp t + 1) / 2 := by
  have hden : (massiveDenominator 0 t (-t) : ℂ) =
      2 * ((2 - 2 * Real.cos t : ℝ) : ℂ) := masslessDenominator_antidiagonal t
  have hnum : massiveNumerator t (-t) =
      ((unitExp t - 1) * (unitExp (-t) - 1)) * (unitExp t + 1) := by
    unfold massiveNumerator gradientComponent Transverse.A1
    ring
  have htC : ((2 - 2 * Real.cos t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [firstMassiveSymbol, hden, hnum, unitExp_sub_one_mul_neg_sub_one]
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) htC)).2
  ring

/-- The B1A1 diagonal formula opposite to the previously established B2A2
formula, using only the literal negative coordinate-swap identity. -/
theorem firstMassiveSymbol_massless_diagonal {t : ℝ}
    (ht : (2 - 2 * Real.cos t : ℝ) ≠ 0) :
    firstMassiveSymbol 0 t t = -unitExp t * (unitExp t + 1) / 2 := by
  calc
    firstMassiveSymbol 0 t t = -firstFamilyB2A2 0 t t := by
      rw [firstFamilyB2A2_eq_neg_swap]
      simp
    _ = -unitExp t * (unitExp t + 1) / 2 := by
      rw [firstFamilyB2A2_massless_diagonal ht]
      ring

/-- The same exact restrictions in the period-one coordinates used for the
raw Fourier coefficients. -/
theorem periodicB2A2Coefficient_massless_antidiagonal {t : ℝ}
    (ht : (2 - 2 * Real.cos (2 * Real.pi * t) : ℝ) ≠ 0) :
    periodicB2A2Coefficient 0 t (-t) =
      -(unitExp (-(2 * Real.pi * t)) + 1) / 2 := by
  simpa [periodicB2A2Coefficient, mul_neg] using
    (firstFamilyB2A2_massless_antidiagonal (t := 2 * Real.pi * t) ht)

/-- Period-one B1A1 anti-diagonal restriction for the literal raw kernel. -/
theorem periodicB1A1Coefficient_massless_antidiagonal {t : ℝ}
    (ht : (2 - 2 * Real.cos (2 * Real.pi * t) : ℝ) ≠ 0) :
    periodicB1A1Coefficient 0 t (-t) = (unitExp (2 * Real.pi * t) + 1) / 2 := by
  simpa [periodicB1A1Coefficient, mul_neg] using
    (firstMassiveSymbol_massless_antidiagonal (t := 2 * Real.pi * t) ht)

/-- Period-one B1A1 diagonal restriction for the literal raw kernel. -/
theorem periodicB1A1Coefficient_massless_diagonal {t : ℝ}
    (ht : (2 - 2 * Real.cos (2 * Real.pi * t) : ℝ) ≠ 0) :
    periodicB1A1Coefficient 0 t t =
      -unitExp (2 * Real.pi * t) * (unitExp (2 * Real.pi * t) + 1) / 2 := by
  simpa [periodicB1A1Coefficient] using
    (firstMassiveSymbol_massless_diagonal (t := 2 * Real.pi * t) ht)

/-- Period-one B2A2 diagonal restriction, complementary to the anti-diagonal
formula above and specializing the previously accepted diagonal identity. -/
theorem periodicB2A2Coefficient_massless_diagonal {t : ℝ}
    (ht : (2 - 2 * Real.cos (2 * Real.pi * t) : ℝ) ≠ 0) :
    periodicB2A2Coefficient 0 t t =
      unitExp (2 * Real.pi * t) * (unitExp (2 * Real.pi * t) + 1) / 2 := by
  simpa [periodicB2A2Coefficient] using
    (firstFamilyB2A2_massless_diagonal (t := 2 * Real.pi * t) ht)

lemma tendsto_unitExp_right : Tendsto unitExp (𝓝[>] 0) (𝓝 1) := by
  have h := (contDiff_unitExp.continuous.tendsto 0).mono_left
    (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa [Transverse.unitExp] using h

lemma tendsto_unitExp_neg_right : Tendsto (fun t : ℝ => unitExp (-t)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun t : ℝ => unitExp (-t)) :=
    contDiff_unitExp.continuous.comp continuous_neg
  have h := (hc.tendsto 0).mono_left
    (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa [Transverse.unitExp] using h

/-- The new anti-diagonal limit is `-1`, opposite to the existing diagonal
limit `1`. -/
theorem tendsto_firstFamilyB2A2_massless_antidiagonal :
    Tendsto (fun t => firstFamilyB2A2 0 t (-t)) (𝓝[>] 0) (𝓝 (-1)) := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 2 * Real.pi :=
    (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.pi))
  have heq : (fun t => firstFamilyB2A2 0 t (-t)) =ᶠ[𝓝[>] 0]
      (fun t => -(unitExp (-t) + 1) / 2) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht0 ht2
    exact firstFamilyB2A2_massless_antidiagonal
      (massless_denominator_factor_ne_zero ht0 ht2)
  have hconst : Tendsto (fun _t : ℝ => (1 : ℂ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds
  have hh0 : Tendsto (fun t : ℝ => -(unitExp (-t) + 1) / 2)
      (𝓝[>] 0) (𝓝 (-(1 + 1) / 2 : ℂ)) :=
    (tendsto_unitExp_neg_right.add hconst).neg.div_const (2 : ℂ)
  have hh : Tendsto (fun t : ℝ => -(unitExp (-t) + 1) / 2)
      (𝓝[>] 0) (𝓝 (-1)) := by simpa using hh0
  exact hh.congr' heq.symm

/-- B1A1 has the opposite anti-diagonal low-frequency limit. -/
theorem tendsto_firstMassiveSymbol_massless_antidiagonal :
    Tendsto (fun t => firstMassiveSymbol 0 t (-t)) (𝓝[>] 0) (𝓝 1) := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 2 * Real.pi :=
    (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.pi))
  have heq : (fun t => firstMassiveSymbol 0 t (-t)) =ᶠ[𝓝[>] 0]
      (fun t => (unitExp t + 1) / 2) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht0 ht2
    exact firstMassiveSymbol_massless_antidiagonal
      (massless_denominator_factor_ne_zero ht0 ht2)
  have hconst : Tendsto (fun _t : ℝ => (1 : ℂ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds
  have hh0 : Tendsto (fun t : ℝ => (unitExp t + 1) / 2)
      (𝓝[>] 0) (𝓝 ((1 + 1) / 2 : ℂ)) :=
    (tendsto_unitExp_right.add hconst).div_const (2 : ℂ)
  have hh : Tendsto (fun t : ℝ => (unitExp t + 1) / 2)
      (𝓝[>] 0) (𝓝 1) := by simpa using hh0
  exact hh.congr' heq.symm

/-- B1A1 diagonal limit, immediate from the established B2A2 diagonal limit
and the exact negative-swap relation. -/
theorem tendsto_firstMassiveSymbol_massless_diagonal :
    Tendsto (fun t => firstMassiveSymbol 0 t t) (𝓝[>] 0) (𝓝 (-1)) := by
  have heq : (fun t => firstMassiveSymbol 0 t t) =
      (fun t => -firstFamilyB2A2 0 t t) := by
    funext t
    rw [firstFamilyB2A2_eq_neg_swap]
    simp
  rw [heq]
  simpa using tendsto_firstFamilyB2A2_massless_diagonal.neg

/-- Positive real parts occur on arbitrarily small diagonal frequencies. -/
theorem eventually_re_firstFamilyB2A2_massless_diagonal_gt :
    ∀ᶠ t in 𝓝[>] 0, (1 / 2 : ℝ) < (firstFamilyB2A2 0 t t).re := by
  have hre : Tendsto (fun t => (firstFamilyB2A2 0 t t).re)
      (𝓝[>] 0) (𝓝 1) := by
    change Tendsto (Complex.re ∘ fun t => firstFamilyB2A2 0 t t)
      (𝓝[>] 0) (𝓝 1)
    exact Complex.continuous_re.continuousAt.tendsto.comp
      tendsto_firstFamilyB2A2_massless_diagonal
  exact hre.eventually_const_lt (by norm_num)

/-- Negative real parts occur on equally small anti-diagonal frequencies. -/
theorem eventually_re_firstFamilyB2A2_massless_antidiagonal_lt :
    ∀ᶠ t in 𝓝[>] 0, (firstFamilyB2A2 0 t (-t)).re < (-1 / 2 : ℝ) := by
  have hre : Tendsto (fun t => (firstFamilyB2A2 0 t (-t)).re)
      (𝓝[>] 0) (𝓝 (-1)) := by
    change Tendsto (Complex.re ∘ fun t => firstFamilyB2A2 0 t (-t))
      (𝓝[>] 0) (𝓝 (-1))
    exact Complex.continuous_re.continuousAt.tendsto.comp
      tendsto_firstFamilyB2A2_massless_antidiagonal
  exact hre.eventually_lt_const (by norm_num)

/-- The literal massless B2A2 symbol has no continuous extension at the zero
frequency.  The proof uses the two distinct path limits, not a Taylor model. -/
theorem not_continuousAt_firstFamilyB2A2_zero :
    ¬ ContinuousAt (Function.uncurry (firstFamilyB2A2 0)) (0, 0) := by
  intro hc
  have hpath : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hzero : Tendsto (Function.uncurry (firstFamilyB2A2 0) ∘ fun t : ℝ => (t, t))
      (𝓝[>] 0) (𝓝 (firstFamilyB2A2 0 0 0)) :=
    hc.tendsto.comp hpath
  have hone : Tendsto (Function.uncurry (firstFamilyB2A2 0) ∘ fun t : ℝ => (t, t))
      (𝓝[>] 0) (𝓝 1) := by
    change Tendsto (fun t => firstFamilyB2A2 0 t t) (𝓝[>] 0) (𝓝 1)
    exact tendsto_firstFamilyB2A2_massless_diagonal
  have heq : firstFamilyB2A2 0 0 0 = 1 :=
    tendsto_nhds_unique hzero hone
  simp [firstFamilyB2A2, Transverse.A2, Transverse.unitExp] at heq

/-- B1A1 likewise has no continuous massless extension at zero. -/
theorem not_continuousAt_firstMassiveSymbol_zero :
    ¬ ContinuousAt (Function.uncurry (firstMassiveSymbol 0)) (0, 0) := by
  intro hc
  have hpath : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hzero : Tendsto (Function.uncurry (firstMassiveSymbol 0) ∘ fun t : ℝ => (t, t))
      (𝓝[>] 0) (𝓝 (firstMassiveSymbol 0 0 0)) :=
    hc.tendsto.comp hpath
  have hneg : Tendsto (Function.uncurry (firstMassiveSymbol 0) ∘ fun t : ℝ => (t, t))
      (𝓝[>] 0) (𝓝 (-1)) := by
    change Tendsto (fun t => firstMassiveSymbol 0 t t) (𝓝[>] 0) (𝓝 (-1))
    exact tendsto_firstMassiveSymbol_massless_diagonal
  have heq : firstMassiveSymbol 0 0 0 = -1 :=
    tendsto_nhds_unique hzero hneg
  simp [firstMassiveSymbol, massiveNumerator, gradientComponent, Transverse.unitExp] at heq

end
end SquareIce.MassiveMultiplier
