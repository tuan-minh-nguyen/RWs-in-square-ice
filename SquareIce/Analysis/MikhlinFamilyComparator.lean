import SquareIce.Analysis.B1A2LowModelZeroThirdCell

/-!
# An ordered torus Mikhlin comparator and its exact massless blow-up

The positive-mass statement is stated in the period-one coordinates of
`periodicKernel2`, on the centered fundamental cell.  It includes every
ordered coordinate partial through order three (up to equality of mixed
partials), with the Euclidean radius rather than the sine metric.

The massless statement is a separate exact blow-up limit of the literal local
Riesz factor.  It is not a smooth-periodic theorem at zero mass and not a
discrete Mikhlin or `Lp` conclusion.
-/

open scoped Topology Real ContDiff
open Filter
open SquareIce DiscreteMikhlin

namespace SquareIce.MassiveMultiplier.MikhlinComparator

noncomputable section

/-- Constants for the six distinct derivative types through order three in
two variables.  Mixed partials are counted once, using `YX` and `YXX`/`XYY`. -/
structure TorusMikhlinConstants where
  order0 : ℝ
  order1 : ℝ
  order2Pure : ℝ
  order2Mixed : ℝ
  order3Pure : ℝ
  order3Mixed : ℝ

/-- A third-order ordered-partial Mikhlin bound on the centered period cell.
The symbol is smooth and separately one-periodic for the positive-mass use
below; only the derivative estimates are restricted to the centered cell.
The weights are `r^k`, `r = sqrt (x^2+y^2)`, in period-one coordinates. -/
structure OrderedTorusMikhlin3 (m : ℝ → ℝ → ℂ)
    (C : TorusMikhlinConstants) : Prop where
  regular : SmoothPeriodicLow m
  order0 : ∀ x y, ‖m x y‖ ≤ C.order0
  order1X : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) * ‖partialX m x y‖ ≤ C.order1
  order1Y : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) * ‖partialY m x y‖ ≤ C.order1
  order2XX : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) ^ 2 * ‖partialX (partialX m) x y‖ ≤ C.order2Pure
  order2YY : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) ^ 2 * ‖partialY (partialY m) x y‖ ≤ C.order2Pure
  order2YX : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) ^ 2 * ‖partialY (partialX m) x y‖ ≤ C.order2Mixed
  order3XXX : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) ^ 3 *
      ‖partialX (partialX (partialX m)) x y‖ ≤ C.order3Pure
  order3YYY : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) ^ 3 *
      ‖partialY (partialY (partialY m)) x y‖ ≤ C.order3Pure
  order3YXX : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) ^ 3 *
      ‖partialY (partialX (partialX m)) x y‖ ≤ C.order3Mixed
  order3XYY : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
    Real.sqrt (x ^ 2 + y ^ 2) ^ 3 *
      ‖partialX (partialY (partialY m)) x y‖ ≤ C.order3Mixed

lemma sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  rw [Real.sqrt_le_left (add_nonneg (abs_nonneg x) (abs_nonneg y))]
  nlinarith [sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

lemma sqrt_sq_add_sq_sq (x y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := by
  exact Real.sq_sqrt (by positivity)

/-- The proved constants of the literal localized B1A2 zero model, with no
additional mass parameter hidden in any entry. -/
def b1A2LowModelZeroConstants : TorusMikhlinConstants where
  order0 := 2
  order1 := b1A2LowModelZeroAngularC1
  order2Pure := b1A2LowModelZeroAngularC2
  order2Mixed := b1A2LowModelZeroAngularCxy
  order3Pure := b1A2LowModelZeroCellThirdPureBound
  order3Mixed := b1A2LowModelZeroCellThirdMixedBound

/-- All ten ordered-partial estimates through order three for the literal
period-one B1A2 zero model.  The constant is independent of `0 < μ`. -/
theorem b1A2LowModelZero_orderedTorusMikhlin3 {μ : ℝ} (hμ : 0 < μ) :
    OrderedTorusMikhlin3 (b1A2LowModelZero μ) b1A2LowModelZeroConstants := by
  have hr (x y : ℝ) : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| :=
    sqrt_sq_add_sq_le_abs_add_abs x y
  refine
    { regular := smoothPeriodicLow_b1A2LowModelZero hμ
      order0 := norm_b1A2LowModelZero_le_two hμ
      order1X := ?_
      order1Y := ?_
      order2XX := ?_
      order2YY := ?_
      order2YX := ?_
      order3XXX := ?_
      order3YYY := ?_
      order3YXX := ?_
      order3XYY := ?_ }
  · intro x y hx hy
    exact (mul_le_mul_of_nonneg_right (hr x y) (norm_nonneg _)).trans
      (b1A2LowModelZero_angular_cell hμ hx hy).2.1
  · intro x y hx hy
    exact (mul_le_mul_of_nonneg_right (hr x y) (norm_nonneg _)).trans
      (b1A2LowModelZero_angular_cell hμ hx hy).2.2.1
  · intro x y hx hy
    rw [sqrt_sq_add_sq_sq]
    exact (b1A2LowModelZero_angular_cell hμ hx hy).2.2.2.1
  · intro x y hx hy
    rw [sqrt_sq_add_sq_sq]
    exact (b1A2LowModelZero_angular_cell hμ hx hy).2.2.2.2.1
  · intro x y hx hy
    rw [sqrt_sq_add_sq_sq]
    exact (b1A2LowModelZero_angular_cell hμ hx hy).2.2.2.2.2
  · intro x y hx hy
    exact (b1A2LowModelZero_cubic_angular_cell hμ hx hy).1
  · intro x y hx hy
    exact (b1A2LowModelZero_cubic_angular_cell hμ hx hy).2.1
  · intro x y hx hy
    exact (b1A2LowModelZero_cubic_angular_cell hμ hx hy).2.2.1
  · intro x y hx hy
    exact (b1A2LowModelZero_cubic_angular_cell hμ hx hy).2.2.2

/-- The degree-zero rational Riesz comparator in real coordinates.  Lean's
zero-division convention gives it value zero at the origin. -/
def homogeneousRiesz (x y : ℝ) : ℝ := x ^ 2 / (x ^ 2 + y ^ 2)

/-- Sine divided by the blow-up parameter, with the `2π` period-one
normalization retained exactly. -/
lemma tendsto_sin_two_pi_mul_div (x : ℝ) :
    Tendsto (fun t : ℝ => Real.sin (2 * Real.pi * (t * x)) / t)
      (𝓝[>] 0) (𝓝 (2 * Real.pi * x)) := by
  have ht : HasDerivAt (fun t : ℝ => 2 * Real.pi * (t * x))
      (2 * Real.pi * x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_mul (2 * Real.pi)
  have hs : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (t * x)))
      (2 * Real.pi * x) 0 := by
    have hcomp := (Real.hasDerivAt_sin (2 * Real.pi * (0 * x))).comp 0 ht
    simpa only [Function.comp_def, zero_mul, mul_zero, Real.cos_zero, one_mul] using hcomp
  have h := hs.tendsto_slope_zero_right
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h

/-- At zero mass, the literal local periodic Riesz factor has the exact
homogeneous rational blow-up limit away from `(x,y) = 0`. -/
theorem tendsto_b1A2LocalRieszReal_zero_scaling {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    Tendsto (fun t : ℝ => b1A2LocalRieszReal 0 (t * x) (t * y))
      (𝓝[>] 0) (𝓝 (homogeneousRiesz x y)) := by
  have hx := (tendsto_sin_two_pi_mul_div x).pow 2
  have hy := (tendsto_sin_two_pi_mul_div y).pow 2
  have hcoef : (2 * Real.pi * x) ^ 2 + (2 * Real.pi * y) ^ 2 ≠ 0 := by
    rw [show (2 * Real.pi * x) ^ 2 + (2 * Real.pi * y) ^ 2 =
      (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (by norm_num) Real.pi_ne_zero)) hxy
  have hlim := hx.div (hx.add hy) hcoef
  have htarget : (2 * Real.pi * x) ^ 2 /
      ((2 * Real.pi * x) ^ 2 + (2 * Real.pi * y) ^ 2) = homogeneousRiesz x y := by
    unfold homogeneousRiesz
    have hp : (2 * Real.pi) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    field_simp [hp, hxy]
  have hlim' : Tendsto
      (fun t : ℝ => (Real.sin (2 * Real.pi * (t * x)) / t) ^ 2 /
        ((Real.sin (2 * Real.pi * (t * x)) / t) ^ 2 +
          (Real.sin (2 * Real.pi * (t * y)) / t) ^ 2))
      (𝓝[>] 0) (𝓝 (homogeneousRiesz x y)) := by
    rw [← htarget]
    exact hlim
  apply hlim'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  dsimp [b1A2LocalRieszReal, b1A2LocalDenominator, b1A2LocalSine]
  field_simp [ht0]
  ring

/-- The same blow-up for the literal complex zero model.  Near the origin its
cutoff is exactly one, so the limit is twice the homogeneous Riesz factor. -/
theorem tendsto_b1A2LowModelZero_zero_scaling {x y : ℝ}
    (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    Tendsto (fun t : ℝ => b1A2LowModelZero 0 (t * x) (t * y))
      (𝓝[>] 0) (𝓝 (2 * (homogeneousRiesz x y : ℂ))) := by
  have hreal := tendsto_b1A2LocalRieszReal_zero_scaling hxy
  have hcomplex : Tendsto
      (fun t : ℝ => (b1A2LocalRieszReal 0 (t * x) (t * y) : ℂ))
      (𝓝[>] 0) (𝓝 (homogeneousRiesz x y : ℂ)) := by
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have htwice := hcomplex.const_mul (2 : ℂ)
  have hpath : Tendsto (fun t : ℝ => (t * x, t * y)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have hx : ContinuousAt (fun t : ℝ => t * x) 0 :=
      (continuous_id.mul_const x).continuousAt
    have hy : ContinuousAt (fun t : ℝ => t * y) 0 :=
      (continuous_id.mul_const y).continuousAt
    have h := (hx.prodMk hy).tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using h
  have hrho : Tendsto (fun t : ℝ => b1A2LowCutoffRho (t * x) (t * y))
      (𝓝[>] 0) (𝓝 0) := by
    have h := contDiff_b1A2LowCutoffRho.continuous.continuousAt.tendsto.comp hpath
    simpa [Function.comp_def, Function.uncurry, b1A2LowCutoffRho] using h
  have hcut : ∀ᶠ t : ℝ in 𝓝[>] 0,
      b1A2LowCutoffRho (t * x) (t * y) < (1 / 16 : ℝ) :=
    hrho.eventually (Iio_mem_nhds (by norm_num))
  apply htwice.congr'
  filter_upwards [hcut] with t ht
  rw [b1A2LowModelZero, b1A2LowCutoff, b1A2LowCutoffReal_eq_one ht.le]
  simp [b1A2LocalRiesz]

/-- On the nonsingular set the comparator vanishes exactly on the `y`-axis. -/
theorem homogeneousRiesz_eq_zero_iff {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    homogeneousRiesz x y = 0 ↔ x = 0 := by
  unfold homogeneousRiesz
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact eq_zero_of_pow_eq_zero h
    · exact (hxy h).elim
  · intro hx
    exact Or.inl (by rw [hx]; norm_num)

/-- The comparator is one on the punctured `x`-axis. -/
lemma homogeneousRiesz_x_axis {x : ℝ} (hx : x ≠ 0) :
    homogeneousRiesz x 0 = 1 := by
  unfold homogeneousRiesz
  field_simp [pow_ne_zero 2 hx]
  ring

/-- The rational comparator has no continuous extension at the origin.  This
is a directional-singularity statement, not a disproof of Mikhlin bounds away
from the origin. -/
theorem not_continuousAt_homogeneousRiesz :
    ¬ ContinuousAt (Function.uncurry homogeneousRiesz) (0, 0) := by
  intro hc
  have hpath : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have hid : ContinuousAt (fun t : ℝ => t) 0 := continuous_id.continuousAt
    have hconst : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuousAt_const
    have h := (hid.prodMk hconst).tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using h
  have hzero : Tendsto
      (Function.uncurry homogeneousRiesz ∘ fun t : ℝ => (t, (0 : ℝ)))
      (𝓝[>] 0) (𝓝 (homogeneousRiesz 0 0)) := hc.tendsto.comp hpath
  have heq : (fun t : ℝ => homogeneousRiesz t 0) =ᶠ[𝓝[>] 0] (fun _ => 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact homogeneousRiesz_x_axis (ne_of_gt ht)
  have hone : Tendsto
      (Function.uncurry homogeneousRiesz ∘ fun t : ℝ => (t, (0 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
    exact tendsto_const_nhds.congr' heq.symm
  have hval : homogeneousRiesz 0 0 = 1 := tendsto_nhds_unique hzero hone
  norm_num [homogeneousRiesz] at hval

/-- The literal zero-mass local Riesz factor itself is directionally singular
at the origin: along the diagonal its limit is `1/2`, while its value at the
origin is zero.  Positive-mass smoothness does not conceal this massless fact. -/
theorem not_continuousAt_b1A2LocalRieszReal_zero :
    ¬ ContinuousAt (Function.uncurry (b1A2LocalRieszReal 0)) (0, 0) := by
  intro hc
  have hpath : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have hid : ContinuousAt (fun t : ℝ => t) 0 := continuous_id.continuousAt
    have h := (hid.prodMk hid).tendsto.mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using h
  have hzero : Tendsto
      (Function.uncurry (b1A2LocalRieszReal 0) ∘ fun t : ℝ => (t, t))
      (𝓝[>] 0) (𝓝 (b1A2LocalRieszReal 0 0 0)) := hc.tendsto.comp hpath
  have hscale := tendsto_b1A2LocalRieszReal_zero_scaling
    (x := 1) (y := 1) (by norm_num)
  have hdiag : Tendsto (fun t : ℝ => b1A2LocalRieszReal 0 t t)
      (𝓝[>] 0) (𝓝 (homogeneousRiesz 1 1)) := by
    simpa using hscale
  have hval : b1A2LocalRieszReal 0 0 0 = homogeneousRiesz 1 1 :=
    tendsto_nhds_unique hzero hdiag
  norm_num [b1A2LocalRieszReal, b1A2LocalDenominator, b1A2LocalSine,
    homogeneousRiesz] at hval

end

end SquareIce.MassiveMultiplier.MikhlinComparator
