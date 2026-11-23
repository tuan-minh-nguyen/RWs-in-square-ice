import SquareIce.Analysis.SecondOrderPeriodicKernel

/-!
# Absolute summability from second-order periodic symbol bounds

Off the coordinate axes this uses Plancherel for the mixed first derivative,
not the sixth mixed derivative used by repeated integration by parts. The two
axes use ordinary quadratic decay. This is the analytic engine for the regular
(non-dyadic) part of the first-family multiplier decomposition.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable section

set_option maxHeartbeats 800000

open DiscreteMikhlin

/-- The integer quadratic weight, with the correct value zero at the origin. -/
def quadraticWeightSecondOrder (n : ℤ) : ℝ := 1 / |(n : ℝ)| ^ 2

lemma quadraticWeightSecondOrder_nonneg (n : ℤ) :
    0 ≤ quadraticWeightSecondOrder n := by
  unfold quadraticWeightSecondOrder
  positivity

lemma quadraticWeightSecondOrder_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    quadraticWeightSecondOrder n = |(n : ℝ)|⁻¹ ^ 2 := by
  simp [quadraticWeightSecondOrder, div_eq_mul_inv]

lemma summable_quadraticWeightSecondOrder : Summable quadraticWeightSecondOrder := by
  have hs : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have habs := hs.abs
  apply habs.congr
  intro n
  simp only [quadraticWeightSecondOrder, abs_div, abs_one, abs_pow, abs_abs,
    Real.norm_eq_abs, one_div]
  rw [abs_inv, ← abs_pow]

/-- The weight of a single integer point. -/
def singleWeightSecondOrder (n : ℤ) : ℝ := if n = 0 then 1 else 0

lemma singleWeightSecondOrder_nonneg (n : ℤ) : 0 ≤ singleWeightSecondOrder n := by
  simp only [singleWeightSecondOrder]
  split_ifs <;> norm_num

lemma summable_singleWeightSecondOrder : Summable singleWeightSecondOrder := by
  exact (hasSum_single (0 : ℤ) (fun n hn => by simp [singleWeightSecondOrder, hn])).summable

lemma tsum_singleWeightSecondOrder : ∑' n, singleWeightSecondOrder n = 1 := by
  exact (hasSum_single (0 : ℤ) (fun n hn => by simp [singleWeightSecondOrder, hn])).tsum_eq

/-- Products of nonnegative summable integer sequences are summable on the
square lattice, with the expected product sum. -/
lemma summable_and_tsum_twoIndex_prod_of_nonneg {f g : ℤ → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) :
    Summable (fun n : TwoIndex => f (n 0) * g (n 1)) ∧
      (∑' n : TwoIndex, f (n 0) * g (n 1)) = (∑' n, f n) * ∑' n, g n := by
  have hfnorm : Summable (fun n => ‖f n‖) := by
    simpa only [Real.norm_of_nonneg (hf0 _)] using hf
  have hgnorm : Summable (fun n => ‖g n‖) := by
    simpa only [Real.norm_of_nonneg (hg0 _)] using hg
  have hp : Summable (fun p : ℤ × ℤ => f p.1 * g p.2) :=
    (hfnorm.mul_norm hgnorm).of_norm
  have hs : Summable (fun n : TwoIndex => f (n 0) * g (n 1)) := by
    exact (finTwoArrowEquiv ℤ).summable_iff.mpr hp
  refine ⟨hs, ?_⟩
  calc
    (∑' n : TwoIndex, f (n 0) * g (n 1)) = ∑' p : ℤ × ℤ, f p.1 * g p.2 := by
      exact ((finTwoArrowEquiv ℤ).symm.tsum_eq
        (fun n : TwoIndex => f (n 0) * g (n 1))).symm
    _ = ∑' x : ℤ, ∑' y : ℤ, f x * g y := hp.tsum_prod
    _ = ∑' x : ℤ, f x * (∑' y : ℤ, g y) := by
      apply tsum_congr
      intro x
      exact tsum_mul_left
    _ = (∑' x : ℤ, f x) * ∑' y : ℤ, g y := tsum_mul_right

/-- Derivative and periodicity data needed for the second-order estimate. -/
structure PeriodicMixedSecondOrder
    (m mx mx2 my my2 mxy : ℝ → ℝ → ℂ) : Prop where
  continuous_m : Continuous (Function.uncurry m)
  continuous_mx : Continuous (Function.uncurry mx)
  continuous_mx2 : Continuous (Function.uncurry mx2)
  continuous_my2 : Continuous (Function.uncurry my2)
  continuous_mxy : Continuous (Function.uncurry mxy)
  periodic_x_m : ∀ y, Function.Periodic (fun x => m x y) 1
  periodic_x_mx : ∀ y, Function.Periodic (fun x => mx x y) 1
  periodic_x_mx2 : ∀ y, Function.Periodic (fun x => mx2 x y) 1
  deriv_x_m : ∀ x y, HasDerivAt (fun x => m x y) (mx x y) x
  deriv_x_mx : ∀ x y, HasDerivAt (fun x => mx x y) (mx2 x y) x
  periodic_y_m : ∀ x, Function.Periodic (m x) 1
  periodic_y_my : ∀ x, Function.Periodic (my x) 1
  periodic_y_mx : ∀ x, Function.Periodic (mx x) 1
  deriv_y_m : ∀ x y, HasDerivAt (m x) (my x y) y
  deriv_y_my : ∀ x y, HasDerivAt (my x) (my2 x y) y
  deriv_y_mx : ∀ x y, HasDerivAt (mx x) (mxy x y) y

/-- The second-order derivative tower is automatic for a smooth periodic symbol. -/
theorem periodicMixedSecondOrder_of_contDiff {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m))
    (hpx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hpy : ∀ x, Function.Periodic (m x) 1) :
    PeriodicMixedSecondOrder m (partialX m) (partialX (partialX m))
      (partialY m) (partialY (partialY m)) (partialY (partialX m)) := by
  have hmx := contDiff_partialX hm
  have hmx2 := contDiff_partialX hmx
  have hmy := contDiff_partialY hm
  have hmy2 := contDiff_partialY hmy
  have hmxy := contDiff_partialY hmx
  have hdm := hm.differentiable (by simp)
  have hdx := hmx.differentiable (by simp)
  have hdy := hmy.differentiable (by simp)
  exact {
    continuous_m := hm.continuous
    continuous_mx := hmx.continuous
    continuous_mx2 := hmx2.continuous
    continuous_my2 := hmy2.continuous
    continuous_mxy := hmxy.continuous
    periodic_x_m := hpx
    periodic_x_mx := periodicX_partialX hdm hpx
    periodic_x_mx2 := periodicX_partialX hdx (periodicX_partialX hdm hpx)
    deriv_x_m := hasDerivAt_partialX hdm
    deriv_x_mx := hasDerivAt_partialX hdx
    periodic_y_m := hpy
    periodic_y_my := periodicY_partialY hdm hpy
    periodic_y_mx := periodicY_partialX hdm hpy
    deriv_y_m := hasDerivAt_partialY hdm
    deriv_y_my := hasDerivAt_partialY hdy
    deriv_y_mx := hasDerivAt_partialY hdx }

/-- Quadratic decay on the outer coordinate axis. -/
theorem norm_periodicKernel2_le_second_outer_axis {m mx mx2 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedSecondOrder m mx mx2 my my2 mxy) (Cx : ℝ)
    (hCx : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖mx2 x y‖ ≤ Cx)
    (n : TwoIndex) (hn : n 0 ≠ 0) :
    ‖periodicKernel2 m n‖ ≤ (Cx / (2 * Real.pi) ^ 2) * quadraticWeightSecondOrder (n 0) := by
  rw [periodicKernel2_eq_second_outer_secondOrder h.continuous_m h.continuous_mx
    h.continuous_mx2 h.periodic_x_m h.periodic_x_mx h.periodic_x_mx2
    h.deriv_x_m h.deriv_x_mx n hn, norm_div, norm_pow, norm_fourier_denominator,
    quadraticWeightSecondOrder_of_ne_zero hn]
  have hcoef := norm_periodicKernel2_le_of_bound Cx hCx n
  calc
    ‖periodicKernel2 mx2 n‖ / (2 * Real.pi * |(n 0 : ℝ)|) ^ 2
        ≤ Cx / (2 * Real.pi * |(n 0 : ℝ)|) ^ 2 :=
      div_le_div_of_nonneg_right hcoef (by positivity)
    _ = (Cx / (2 * Real.pi) ^ 2) * |(n 0 : ℝ)|⁻¹ ^ 2 := by ring

/-- Quadratic decay on the inner coordinate axis. -/
theorem norm_periodicKernel2_le_second_inner_axis {m mx mx2 my my2 mxy : ℝ → ℝ → ℂ}
    (h : PeriodicMixedSecondOrder m mx mx2 my my2 mxy) (Cy : ℝ)
    (hCy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖my2 x y‖ ≤ Cy)
    (n : TwoIndex) (hn : n 1 ≠ 0) :
    ‖periodicKernel2 m n‖ ≤ (Cy / (2 * Real.pi) ^ 2) * quadraticWeightSecondOrder (n 1) := by
  rw [periodicKernel2_eq_second_inner_secondOrder h.periodic_y_m h.periodic_y_my
    h.deriv_y_m h.deriv_y_my (continuous_right h.continuous_my2) n hn,
    norm_div, norm_pow, norm_fourier_denominator,
    quadraticWeightSecondOrder_of_ne_zero hn]
  have hcoef := norm_periodicKernel2_le_of_bound Cy hCy n
  calc
    ‖periodicKernel2 my2 n‖ / (2 * Real.pi * |(n 1 : ℝ)|) ^ 2
        ≤ Cy / (2 * Real.pi * |(n 1 : ℝ)|) ^ 2 :=
      div_le_div_of_nonneg_right hcoef (by positivity)
    _ = (Cy / (2 * Real.pi) ^ 2) * |(n 1 : ℝ)|⁻¹ ^ 2 := by ring

/-- The off-axis comparison supplied by the mixed derivative and Plancherel. -/
theorem two_norm_periodicKernel2_le_off_axis {m mx mx2 my my2 mxy : ℝ → ℝ → ℂ}
    (h : PeriodicMixedSecondOrder m mx mx2 my my2 mxy)
    (n : TwoIndex) (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) :
    2 * ‖periodicKernel2 m n‖ ≤
      quadraticWeightSecondOrder (n 0) * quadraticWeightSecondOrder (n 1) +
        (2 * Real.pi)⁻¹ ^ 4 * ‖periodicKernel2 mxy n‖ ^ 2 := by
  let a : ℝ := |(n 0 : ℝ)|⁻¹ * |(n 1 : ℝ)|⁻¹
  let b : ℝ := (2 * Real.pi)⁻¹ ^ 2 * ‖periodicKernel2 mxy n‖
  have heq := periodicKernel2_eq_first_mixed_secondOrder h.continuous_m h.continuous_mx
    h.periodic_x_m h.periodic_x_mx h.deriv_x_m h.periodic_y_mx h.deriv_y_mx
    (continuous_right h.continuous_mxy) n hn0 hn1
  have hnorm : ‖periodicKernel2 m n‖ = a * b := by
    rw [heq, norm_div, norm_mul, norm_fourier_denominator, norm_fourier_denominator]
    simp only [a, b, div_eq_mul_inv, mul_inv_rev, norm_mul, inv_pow]
    ring
  rw [hnorm, quadraticWeightSecondOrder_of_ne_zero hn0,
    quadraticWeightSecondOrder_of_ne_zero hn1]
  calc
    2 * (a * b) = 2 * a * b := by ring
    _ ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b
    _ = |(n 0 : ℝ)|⁻¹ ^ 2 * |(n 1 : ℝ)|⁻¹ ^ 2 +
        (2 * Real.pi)⁻¹ ^ 4 * ‖periodicKernel2 mxy n‖ ^ 2 := by
      dsimp [a, b]
      ring

/-- **Quantitative absolute summability from second-order symbol bounds.**
The constant depends only on the four displayed symbol bounds and the fixed
quadratic integer series. -/
theorem summable_periodicKernel2_secondOrder_and_tsum_le
    {m mx mx2 my my2 mxy : ℝ → ℝ → ℂ}
    (h : PeriodicMixedSecondOrder m mx mx2 my my2 mxy)
    {C0 Cx Cy Cxy : ℝ} (hC0 : 0 ≤ C0) (hCx0 : 0 ≤ Cx) (hCy0 : 0 ≤ Cy)
    (hC0bound : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ C0)
    (hCx : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖mx2 x y‖ ≤ Cx)
    (hCy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖my2 x y‖ ≤ Cy)
    (hCxy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖mxy x y‖ ≤ Cxy) :
    Summable (periodicKernel2 m) ∧
      (∑' n : TwoIndex, ‖periodicKernel2 m n‖) ≤
        C0 + (Cx / (2 * Real.pi) ^ 2 + Cy / (2 * Real.pi) ^ 2) *
            (∑' n : ℤ, quadraticWeightSecondOrder n) +
          ((∑' n : TwoIndex, quadraticWeightSecondOrder (n 0) *
              quadraticWeightSecondOrder (n 1)) +
            (2 * Real.pi)⁻¹ ^ 4 * Cxy ^ 2) / 2 := by
  let qw := quadraticWeightSecondOrder
  let sw := singleWeightSecondOrder
  let W : TwoIndex → ℝ := fun n => qw (n 0) * qw (n 1)
  let X : TwoIndex → ℝ := fun n => qw (n 0) * sw (n 1)
  let Y : TwoIndex → ℝ := fun n => sw (n 0) * qw (n 1)
  let O : TwoIndex → ℝ := fun n => sw (n 0) * sw (n 1)
  let D : TwoIndex → ℝ := fun n => ‖periodicKernel2 mxy n‖ ^ 2
  let M : TwoIndex → ℝ := fun n => C0 * O n + (Cx / (2 * Real.pi) ^ 2) * X n +
    (Cy / (2 * Real.pi) ^ 2) * Y n + (W n + (2 * Real.pi)⁻¹ ^ 4 * D n) / 2
  have hqw := summable_quadraticWeightSecondOrder
  have hsw := summable_singleWeightSecondOrder
  have hW := (summable_and_tsum_twoIndex_prod_of_nonneg hqw hqw
    quadraticWeightSecondOrder_nonneg quadraticWeightSecondOrder_nonneg)
  have hX := (summable_and_tsum_twoIndex_prod_of_nonneg hqw hsw
    quadraticWeightSecondOrder_nonneg singleWeightSecondOrder_nonneg)
  have hY := (summable_and_tsum_twoIndex_prod_of_nonneg hsw hqw
    singleWeightSecondOrder_nonneg quadraticWeightSecondOrder_nonneg)
  have hO := (summable_and_tsum_twoIndex_prod_of_nonneg hsw hsw
    singleWeightSecondOrder_nonneg singleWeightSecondOrder_nonneg)
  have hD := summable_sq_periodicKernel2_and_tsum_le h.continuous_mxy hCxy
  have hlast : Summable (fun n => (W n + (2 * Real.pi)⁻¹ ^ 4 * D n) / 2) := by
    have hsum := (hW.1.add (hD.1.mul_left ((2 * Real.pi)⁻¹ ^ 4))).mul_right (2⁻¹ : ℝ)
    simpa only [div_eq_mul_inv, one_div] using hsum
  have hfirst : Summable (fun n => C0 * O n + (Cx / (2 * Real.pi) ^ 2) * X n +
      (Cy / (2 * Real.pi) ^ 2) * Y n) := by
    exact ((hO.1.mul_left C0).add (hX.1.mul_left (Cx / (2 * Real.pi) ^ 2))).add
      (hY.1.mul_left (Cy / (2 * Real.pi) ^ 2))
  have hM : Summable M := by
    exact hfirst.add hlast
  have hpoint (n : TwoIndex) : ‖periodicKernel2 m n‖ ≤ M n := by
    by_cases hn0 : n 0 = 0
    · by_cases hn1 : n 1 = 0
      · have hn : n = 0 := by
          funext i
          fin_cases i <;> assumption
        subst n
        have hk := norm_periodicKernel2_le_of_bound C0 hC0bound (0 : TwoIndex)
        have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ ^ 4 * D 0 := by positivity
        simp [M, O, X, Y, W, sw, singleWeightSecondOrder, qw,
          quadraticWeightSecondOrder] at *
        nlinarith
      · have hk := norm_periodicKernel2_le_second_inner_axis h Cy hCy n hn1
        have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ ^ 4 * D n := by positivity
        have h0 : 0 ≤ C0 * O n := mul_nonneg hC0
          (mul_nonneg (singleWeightSecondOrder_nonneg _) (singleWeightSecondOrder_nonneg _))
        have hX0 : 0 ≤ (Cx / (2 * Real.pi) ^ 2) * X n := by
          dsimp [X, qw]
          exact mul_nonneg (div_nonneg hCx0 (by positivity))
            (mul_nonneg (quadraticWeightSecondOrder_nonneg _) (singleWeightSecondOrder_nonneg _))
        have hW0 : 0 ≤ W n := by
          exact mul_nonneg (quadraticWeightSecondOrder_nonneg _)
            (quadraticWeightSecondOrder_nonneg _)
        simp only [M, Y, sw, singleWeightSecondOrder, hn0, hn1, ↓reduceIte, one_mul,
          O, zero_mul, add_zero] at *
        dsimp only [Y, qw] at hk ⊢
        nlinarith
    · by_cases hn1 : n 1 = 0
      · have hk := norm_periodicKernel2_le_second_outer_axis h Cx hCx n hn0
        have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ ^ 4 * D n := by positivity
        have h0 : 0 ≤ C0 * O n := mul_nonneg hC0
          (mul_nonneg (singleWeightSecondOrder_nonneg _) (singleWeightSecondOrder_nonneg _))
        have hY0 : 0 ≤ (Cy / (2 * Real.pi) ^ 2) * Y n := by
          dsimp [Y, qw]
          exact mul_nonneg (div_nonneg hCy0 (by positivity))
            (mul_nonneg (singleWeightSecondOrder_nonneg _) (quadraticWeightSecondOrder_nonneg _))
        have hW0 : 0 ≤ W n := by
          exact mul_nonneg (quadraticWeightSecondOrder_nonneg _)
            (quadraticWeightSecondOrder_nonneg _)
        simp only [M, X, sw, singleWeightSecondOrder, hn1, ↓reduceIte, mul_one,
          O, zero_mul, zero_add] at *
        dsimp only [X, qw] at hk ⊢
        nlinarith
      · have hk := two_norm_periodicKernel2_le_off_axis h n hn0 hn1
        have hO0 : 0 ≤ C0 * O n := mul_nonneg hC0
          (mul_nonneg (singleWeightSecondOrder_nonneg _) (singleWeightSecondOrder_nonneg _))
        have hX0 : 0 ≤ (Cx / (2 * Real.pi) ^ 2) * X n := by
          exact mul_nonneg (div_nonneg hCx0 (by positivity))
            (mul_nonneg (quadraticWeightSecondOrder_nonneg _) (singleWeightSecondOrder_nonneg _))
        have hY0 : 0 ≤ (Cy / (2 * Real.pi) ^ 2) * Y n := by
          exact mul_nonneg (div_nonneg hCy0 (by positivity))
            (mul_nonneg (singleWeightSecondOrder_nonneg _) (quadraticWeightSecondOrder_nonneg _))
        dsimp [M, W, D, qw] at *
        nlinarith
  have hnorm : Summable (fun n => ‖periodicKernel2 m n‖) :=
    hM.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
  refine ⟨hnorm.of_norm, ?_⟩
  have hle := Summable.tsum_le_tsum hpoint hnorm hM
  have hOsum : (∑' n, C0 * O n) = C0 := by
    rw [tsum_mul_left]
    change C0 * (∑' n : TwoIndex, sw (n 0) * sw (n 1)) = C0
    rw [hO.2, tsum_singleWeightSecondOrder]
    ring
  have hXsum : (∑' n, (Cx / (2 * Real.pi) ^ 2) * X n) =
      (Cx / (2 * Real.pi) ^ 2) * ∑' n : ℤ, qw n := by
    rw [tsum_mul_left]
    change (Cx / (2 * Real.pi) ^ 2) * (∑' n : TwoIndex, qw (n 0) * sw (n 1)) = _
    rw [hX.2, tsum_singleWeightSecondOrder]
    ring
  have hYsum : (∑' n, (Cy / (2 * Real.pi) ^ 2) * Y n) =
      (Cy / (2 * Real.pi) ^ 2) * ∑' n : ℤ, qw n := by
    rw [tsum_mul_left]
    change (Cy / (2 * Real.pi) ^ 2) * (∑' n : TwoIndex, sw (n 0) * qw (n 1)) = _
    rw [hY.2, tsum_singleWeightSecondOrder]
    ring
  have hDb : (∑' n, D n) ≤ Cxy ^ 2 := hD.2
  have hcoef : 0 ≤ (2 * Real.pi)⁻¹ ^ 4 := by positivity
  have hprod : (2 * Real.pi)⁻¹ ^ 4 * (∑' n, D n) ≤
      (2 * Real.pi)⁻¹ ^ 4 * Cxy ^ 2 := mul_le_mul_of_nonneg_left hDb hcoef
  calc
    (∑' n, ‖periodicKernel2 m n‖) ≤ ∑' n, M n := hle
    _ = (∑' n : TwoIndex, (C0 * O n + (Cx / (2 * Real.pi) ^ 2) * X n +
          (Cy / (2 * Real.pi) ^ 2) * Y n)) +
        ∑' n, (W n + (2 * Real.pi)⁻¹ ^ 4 * D n) / 2 := by
      exact congrArg (fun t => t) (hfirst.tsum_add hlast)
    _ = ((∑' n, C0 * O n) + (∑' n, (Cx / (2 * Real.pi) ^ 2) * X n)) +
          (∑' n, (Cy / (2 * Real.pi) ^ 2) * Y n) +
        ((∑' n, W n) + ∑' n, (2 * Real.pi)⁻¹ ^ 4 * D n) / 2 := by
      rw [((hO.1.mul_left C0).add (hX.1.mul_left (Cx / (2 * Real.pi) ^ 2))).tsum_add
        (hY.1.mul_left (Cy / (2 * Real.pi) ^ 2)),
        (hO.1.mul_left C0).tsum_add (hX.1.mul_left (Cx / (2 * Real.pi) ^ 2)),
        tsum_div_const,
        hW.1.tsum_add (hD.1.mul_left ((2 * Real.pi)⁻¹ ^ 4))]
    _ ≤ C0 + (Cx / (2 * Real.pi) ^ 2 + Cy / (2 * Real.pi) ^ 2) *
          (∑' n : ℤ, qw n) + ((∑' n, W n) + (2 * Real.pi)⁻¹ ^ 4 * Cxy ^ 2) / 2 := by
      rw [hOsum, hXsum, hYsum, tsum_mul_left]
      have hhalf := div_le_div_of_nonneg_right (add_le_add (le_refl (∑' n, W n)) hprod)
        (by norm_num : (0 : ℝ) ≤ 2)
      calc
        C0 + Cx / (2 * Real.pi) ^ 2 * (∑' n : ℤ, qw n) +
            Cy / (2 * Real.pi) ^ 2 * (∑' n : ℤ, qw n) +
            ((∑' n, W n) + (2 * Real.pi)⁻¹ ^ 4 * (∑' n, D n)) / 2 =
          C0 + (Cx / (2 * Real.pi) ^ 2 + Cy / (2 * Real.pi) ^ 2) *
              (∑' n : ℤ, qw n) + ((∑' n, W n) + (2 * Real.pi)⁻¹ ^ 4 * (∑' n, D n)) / 2 := by
            ring
        _ ≤ _ := add_le_add (le_refl _) hhalf


end
end SquareIce.MassiveMultiplier
