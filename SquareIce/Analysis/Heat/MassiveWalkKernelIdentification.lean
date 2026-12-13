import SquareIce.Analysis.Heat.ComplexJacobiAnger

/-!
# The massive periodic resolvent kernel is the time-integrated walk kernel

This file adds only the time/period Fubini step to the complex Jacobi--Anger
identity.  The frequency function used in the measure-theoretic arguments is
continuous and is dominated by `exp (-μ * s)` uniformly on the period square.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal
open Filter MeasureTheory Set
open Complex

namespace SquareIce.MassiveHeat
namespace ComplexJacobiAnger

open DiscreteMikhlin

noncomputable section

set_option maxHeartbeats 800000

/-- The explicit exponential frequency integrand, with the resolvent mass
included.  The character coefficient is `2 cos x + 2 cos y - 4`. -/
def massiveWalkFrequencyIntegrand (μ s x y : ℝ) : ℂ :=
  Complex.exp ((s * (2 * Real.cos (2 * Real.pi * x) +
    2 * Real.cos (2 * Real.pi * y) - 4 - μ) : ℝ) : ℂ)

/-- Damping of the actual Bessel heat characteristic. -/
def dampedComplexHeatCharacteristic (μ s : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => (Real.exp (-(μ * s)) : ℂ) * twoDimComplexHeatCharacteristic s x y

lemma dampedComplexHeatCharacteristic_eq_frequencyIntegrand
    (μ s x y : ℝ) :
    dampedComplexHeatCharacteristic μ s x y =
      massiveWalkFrequencyIntegrand μ s x y := by
  unfold dampedComplexHeatCharacteristic massiveWalkFrequencyIntegrand
  rw [twoDimComplexHeatCharacteristic_eq_cos, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] lemma norm_massiveWalkFrequencyIntegrand (μ s x y : ℝ) :
    ‖massiveWalkFrequencyIntegrand μ s x y‖ =
      Real.exp (s * (2 * Real.cos (2 * Real.pi * x) +
        2 * Real.cos (2 * Real.pi * y) - 4 - μ)) := by
  simp only [massiveWalkFrequencyIntegrand, Complex.norm_exp, Complex.ofReal_re]

lemma norm_massiveWalkFrequencyIntegrand_le {μ s x y : ℝ}
    (_hμ : 0 < μ) (hs : 0 ≤ s) :
    ‖massiveWalkFrequencyIntegrand μ s x y‖ ≤ Real.exp (-μ * s) := by
  rw [norm_massiveWalkFrequencyIntegrand]
  apply Real.exp_le_exp.mpr
  have hx := Real.cos_le_one (2 * Real.pi * x)
  have hy := Real.cos_le_one (2 * Real.pi * y)
  have hnonpos : s * (2 * Real.cos (2 * Real.pi * x) +
      2 * Real.cos (2 * Real.pi * y) - 4) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hs
    linarith
  nlinarith

lemma continuous_massiveWalkFrequencyIntegrand (μ : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ =>
      massiveWalkFrequencyIntegrand μ p.1 p.2.1 p.2.2) := by
  unfold massiveWalkFrequencyIntegrand
  fun_prop

/-- Joint integrability of the phase-weighted frequency function in the order
`(time, outer period), inner period`. -/
lemma integrable_frequency_phase_prod {μ : ℝ} (hμ : 0 < μ)
    (n₀ n₁ : ℤ) :
    Integrable
      (fun p : (ℝ × ℝ) × ℝ =>
        periodicPhase n₀ p.1.2 *
          (periodicPhase n₁ p.2 *
            massiveWalkFrequencyIntegrand μ p.1.1 p.1.2 p.2))
      (((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioc (0 : ℝ) 1))).prod
          (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let mt := volume.restrict (Ioi (0 : ℝ))
  let mx := volume.restrict (Ioc (0 : ℝ) 1)
  let my := volume.restrict (Ioc (0 : ℝ) 1)
  have ht : Integrable (fun s : ℝ => Real.exp (-μ * s)) mt := by
    exact integrableOn_exp_mul_Ioi (a := -μ) (by linarith) 0
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) my := integrable_const 1
  have hty : Integrable (fun p : ℝ × ℝ => Real.exp (-μ * p.1)) (mt.prod my) := by
    simpa using ht.mul_prod hone
  have hg : Integrable (fun p : (ℝ × ℝ) × ℝ => Real.exp (-μ * p.1.1))
      ((mt.prod mx).prod my) := by
    have hmx : Integrable (fun _ : ℝ => (1 : ℝ)) mx := integrable_const 1
    have htm : Integrable (fun p : ℝ × ℝ => Real.exp (-μ * p.1)) (mt.prod mx) := by
      simpa using ht.mul_prod hmx
    simpa using htm.mul_prod hone
  apply hg.mono'
  · have hc := (continuous_massiveWalkFrequencyIntegrand μ).comp
      (show Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2, p.2)) by fun_prop)
    exact (Continuous.mul ((continuous_periodicPhase n₀).comp (by fun_prop))
      (Continuous.mul ((continuous_periodicPhase n₁).comp continuous_snd) hc)).aestronglyMeasurable
  · dsimp only [mt, mx, my]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((measurableSet_Ioi.prod measurableSet_Ioc).prod measurableSet_Ioc)] with p hp
    rcases hp with ⟨⟨hs, hx⟩, hy⟩
    rw [norm_mul, norm_periodicPhase, one_mul, norm_mul,
      norm_periodicPhase, one_mul]
    exact norm_massiveWalkFrequencyIntegrand_le hμ hs.le

/-- For each fixed outer period variable, the time and inner-period orders can
be swapped. -/
lemma integrable_frequency_phase_time_inner {μ : ℝ} (hμ : 0 < μ)
    (n₁ : ℤ) (x : ℝ) :
    Integrable (Function.uncurry fun s y : ℝ =>
      periodicPhase n₁ y * massiveWalkFrequencyIntegrand μ s x y)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let mt := volume.restrict (Ioi (0 : ℝ))
  let my := volume.restrict (Ioc (0 : ℝ) 1)
  have ht : Integrable (fun s : ℝ => Real.exp (-μ * s)) mt :=
    integrableOn_exp_mul_Ioi (a := -μ) (by linarith) 0
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) my := integrable_const 1
  have hg : Integrable (fun p : ℝ × ℝ => Real.exp (-μ * p.1)) (mt.prod my) := by
    simpa using ht.mul_prod hone
  apply hg.mono'
  · exact (by
      unfold massiveWalkFrequencyIntegrand Function.uncurry
      fun_prop : Continuous (Function.uncurry fun s y : ℝ =>
        periodicPhase n₁ y * massiveWalkFrequencyIntegrand μ s x y)).aestronglyMeasurable
  · dsimp only [mt, my]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    rcases hp with ⟨hs, hy⟩
    change ‖periodicPhase n₁ p.2 * massiveWalkFrequencyIntegrand μ p.1 x p.2‖ ≤ _
    rw [norm_mul, norm_periodicPhase, one_mul]
    exact norm_massiveWalkFrequencyIntegrand_le hμ hs.le

lemma periodicKernel_integral_time_frequency {μ : ℝ} (hμ : 0 < μ)
    (n : ℤ) (x : ℝ) :
    periodicKernel (fun y => ∫ s in Ioi (0 : ℝ),
      massiveWalkFrequencyIntegrand μ s x y) n =
      ∫ s in Ioi (0 : ℝ),
        periodicKernel (fun y => massiveWalkFrequencyIntegrand μ s x y) n := by
  rw [periodicKernel_eq_phase_integral]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hInt := integrable_frequency_phase_time_inner hμ n x
  calc
    (∫ y in Ioc (0 : ℝ) 1, periodicPhase n y *
        ∫ s in Ioi (0 : ℝ), massiveWalkFrequencyIntegrand μ s x y) =
        ∫ y in Ioc (0 : ℝ) 1, ∫ s in Ioi (0 : ℝ),
          periodicPhase n y * massiveWalkFrequencyIntegrand μ s x y := by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_const_mul]
    _ = ∫ s in Ioi (0 : ℝ), ∫ y in Ioc (0 : ℝ) 1,
          periodicPhase n y * massiveWalkFrequencyIntegrand μ s x y :=
      (MeasureTheory.integral_integral_swap hInt).symm
    _ = ∫ s in Ioi (0 : ℝ),
        periodicKernel (fun y => massiveWalkFrequencyIntegrand μ s x y) n := by
      apply integral_congr_ae
      filter_upwards with s
      rw [periodicKernel_eq_phase_integral,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

lemma integrable_frequency_phase_outer {μ : ℝ} (hμ : 0 < μ)
    (n₀ n₁ : ℤ) :
    Integrable (fun p : ℝ × ℝ =>
      periodicPhase n₀ p.2 *
        periodicKernel (fun y => massiveWalkFrequencyIntegrand μ p.1 p.2 y) n₁)
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have h := (integrable_frequency_phase_prod hμ n₀ n₁).integral_prod_left
  apply h.congr
  filter_upwards with p
  rw [periodicKernel_eq_phase_integral,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_const_mul]

/-- Both period integrals commute with the massive time integral. -/
lemma periodicKernel2_integral_time_frequency {μ : ℝ} (hμ : 0 < μ)
    (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y => ∫ s in Ioi (0 : ℝ),
      massiveWalkFrequencyIntegrand μ s x y) n =
      ∫ s in Ioi (0 : ℝ),
        periodicKernel2 (massiveWalkFrequencyIntegrand μ s) n := by
  rw [periodicKernel2]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hOuter := integrable_frequency_phase_outer hμ (n 0) (n 1)
  calc
    (∫ x in Ioc (0 : ℝ) 1, periodicPhase (n 0) x *
        periodicKernel (fun y => ∫ s in Ioi (0 : ℝ),
          massiveWalkFrequencyIntegrand μ s x y) (n 1)) =
        ∫ x in Ioc (0 : ℝ) 1, periodicPhase (n 0) x *
          ∫ s in Ioi (0 : ℝ),
            periodicKernel (fun y => massiveWalkFrequencyIntegrand μ s x y) (n 1) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [periodicKernel_integral_time_frequency hμ]
    _ = ∫ x in Ioc (0 : ℝ) 1, ∫ s in Ioi (0 : ℝ),
          periodicPhase (n 0) x *
            periodicKernel (fun y => massiveWalkFrequencyIntegrand μ s x y) (n 1) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_const_mul]
    _ = ∫ s in Ioi (0 : ℝ), ∫ x in Ioc (0 : ℝ) 1,
          periodicPhase (n 0) x *
            periodicKernel (fun y => massiveWalkFrequencyIntegrand μ s x y) (n 1) :=
      (MeasureTheory.integral_integral_swap hOuter).symm
    _ = ∫ s in Ioi (0 : ℝ),
        periodicKernel2 (massiveWalkFrequencyIntegrand μ s) n := by
      apply integral_congr_ae
      filter_upwards with s
      rw [periodicKernel2,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

lemma periodicKernel2_const_mul_left (c : ℂ) (m : ℝ → ℝ → ℂ)
    (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y => c * m x y) n = c * periodicKernel2 m n := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [show (fun y : ℝ => periodicPhase (n 0) x *
      (periodicPhase (n 1) y * (c * m x y))) =
    (fun y : ℝ => c * (periodicPhase (n 0) x *
      (periodicPhase (n 1) y * m x y))) by
    funext y
    ring, intervalIntegral.integral_const_mul]

lemma periodicKernel2_dampedComplexHeatCharacteristic {μ s : ℝ}
    (hs : 0 ≤ s) (n : Fin 2 → ℤ) :
    periodicKernel2 (dampedComplexHeatCharacteristic μ s) n =
      (Real.exp (-(μ * s)) : ℂ) *
        (productKernel (oneDimHeatKernel s) ((finTwoArrowEquiv ℤ) n) : ℂ) := by
  rw [show dampedComplexHeatCharacteristic μ s = fun x y =>
    (Real.exp (-(μ * s)) : ℂ) * twoDimComplexHeatCharacteristic s x y by rfl,
    periodicKernel2_const_mul_left, periodicKernel2_twoDimComplexHeatCharacteristic hs]

/-- The time integral of the explicit frequency integrand is exactly the
positive-mass resolvent multiplier. -/
lemma integral_massiveWalkFrequencyIntegrand {μ : ℝ} (hμ : 0 < μ)
    (x y : ℝ) :
    (∫ s in Ioi (0 : ℝ), massiveWalkFrequencyIntegrand μ s x y) =
      massiveWalkPeriodicSymbol μ x y := by
  let a : ℂ := ((2 * Real.cos (2 * Real.pi * x) +
    2 * Real.cos (2 * Real.pi * y) - 4 - μ : ℝ) : ℂ)
  have ha : a.re < 0 := by
    have hD := massiveWalkPeriodicDenominator_pos hμ x y
    dsimp [a]
    unfold massiveWalkPeriodicDenominator at hD
    linarith
  have hfun : (fun s : ℝ => massiveWalkFrequencyIntegrand μ s x y) =
      fun s : ℝ => Complex.exp (a * (s : ℂ)) := by
    funext s
    unfold massiveWalkFrequencyIntegrand
    congr 1
    dsimp [a]
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex_Ioi ha 0]
  have haD : a = -(massiveWalkPeriodicDenominator μ x y : ℂ) := by
    dsimp [a]
    unfold massiveWalkPeriodicDenominator
    push_cast
    ring
  rw [haD]
  simp [one_div]
  rfl

lemma integral_periodicKernel2_dampedComplexHeatCharacteristic {μ : ℝ}
    (n : Fin 2 → ℤ) :
    (∫ s in Ioi (0 : ℝ),
      periodicKernel2 (dampedComplexHeatCharacteristic μ s) n) =
      (massiveWalkKernel μ ((finTwoArrowEquiv ℤ) n) : ℂ) := by
  let z := (finTwoArrowEquiv ℤ) n
  calc
    (∫ s in Ioi (0 : ℝ),
        periodicKernel2 (dampedComplexHeatCharacteristic μ s) n) =
        ∫ s in Ioi (0 : ℝ),
          ((Real.exp (-(μ * s)) * productKernel (oneDimHeatKernel s) z : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [periodicKernel2_dampedComplexHeatCharacteristic hs.le]
      exact (Complex.ofReal_mul _ _).symm
    _ = ∫ s in Ioi (0 : ℝ),
          ((Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with s
      unfold productKernel
      rw [oneDimHeatKernel_eq_classicalWalkKernel, oneDimHeatKernel_eq_classicalWalkKernel]
    _ = (∫ s in Ioi (0 : ℝ),
          Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z : ℝ) :=
      integral_ofReal
    _ = (massiveWalkKernel μ ((finTwoArrowEquiv ℤ) n) : ℂ) := rfl

/-- **The exact periodic-kernel/massive-walk identity.**  The coefficients of
`1 / (μ + 4 - 2 cos - 2 cos)` are the actual time-integrated Bessel walk
coefficients, with the `Fin 2` Fourier indices mapped to the square lattice. -/
theorem periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel
    {μ : ℝ} (hμ : 0 < μ) (n : Fin 2 → ℤ) :
    periodicKernel2 (massiveWalkPeriodicSymbol μ) n =
      (massiveWalkKernel μ ((finTwoArrowEquiv ℤ) n) : ℂ) := by
  calc
    periodicKernel2 (massiveWalkPeriodicSymbol μ) n =
        periodicKernel2 (fun x y => ∫ s in Ioi (0 : ℝ),
          massiveWalkFrequencyIntegrand μ s x y) n := by
      apply congrArg (fun m : ℝ → ℝ → ℂ => periodicKernel2 m n)
      funext x y
      exact (integral_massiveWalkFrequencyIntegrand hμ x y).symm
    _ = ∫ s in Ioi (0 : ℝ),
        periodicKernel2 (massiveWalkFrequencyIntegrand μ s) n :=
      periodicKernel2_integral_time_frequency hμ n
    _ = ∫ s in Ioi (0 : ℝ),
        periodicKernel2 (dampedComplexHeatCharacteristic μ s) n := by
      apply integral_congr_ae
      filter_upwards with s
      apply congrArg (fun m : ℝ → ℝ → ℂ => periodicKernel2 m n)
      funext x y
      exact (dampedComplexHeatCharacteristic_eq_frequencyIntegrand μ s x y).symm
    _ = (massiveWalkKernel μ ((finTwoArrowEquiv ℤ) n) : ℂ) :=
      integral_periodicKernel2_dampedComplexHeatCharacteristic n

/-- The same identification in the lattice indexing consumed by the regular
periodic transference modules. -/
theorem smoothPeriodicKernel2Lattice_massiveWalkPeriodicSymbol_eq_massiveWalkKernel
    {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    smoothPeriodicKernel2Lattice (massiveWalkPeriodicSymbol μ) z =
      (massiveWalkKernel μ z : ℂ) := by
  unfold smoothPeriodicKernel2Lattice
  rw [periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ]
  simp only [Equiv.apply_symm_apply]

end
end ComplexJacobiAnger
end SquareIce.MassiveHeat
