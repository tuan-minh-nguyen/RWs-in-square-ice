import SquareIce.Analysis.MassiveGreenCoefficients
import SquareIce.Analysis.HeatCharacteristic

/-!
# Exact real Laurent generating function of the massive walk resolvent

We integrate the proved two-dimensional Laurent characteristic of the
classical walk against `exp (-μs)`.  The only frequencies used here are
positive real multiplicative frequencies.  At such a frequency the absolute
convergence condition is exactly that the mass exceed the heat exponent.
No complex value is substituted into a real Laurent theorem, and no Fourier
inversion or Mikhlin theorem is used.
-/

open scoped BigOperators Topology Real ENNReal
open Filter MeasureTheory Set

namespace SquareIce.MassiveHeat

noncomputable section

set_option maxHeartbeats 800000

/-- The exponent occurring in the heat characteristic at two positive real
multiplicative frequencies. -/
def walkLaurentExponent (r₁ r₂ : ℝ) : ℝ :=
  r₁ + r₁⁻¹ + r₂ + r₂⁻¹ - 4

/-- A damped two-dimensional heat generating summand. -/
noncomputable def dampedHeatGeneratingTerm (μ r₁ r₂ : ℝ)
    (s : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp (-(μ * s)) * twoDimHeatGeneratingTerm s r₁ r₂ z

/-- The corresponding coefficient of the actual massive walk Green kernel. -/
noncomputable def massiveGeneratingCoefficient (μ r₁ r₂ : ℝ)
    (z : ℤ × ℤ) : ℝ :=
  massiveWalkKernel μ z * r₁ ^ z.1 * r₂ ^ z.2

lemma two_le_add_inv {r : ℝ} (hr : 0 < r) : 2 ≤ r + r⁻¹ := by
  have hid : r + r⁻¹ - 2 = (r - 1) ^ 2 / r := by
    field_simp [hr.ne']
    ring
  have hs : 0 ≤ (r - 1) ^ 2 / r := div_nonneg (sq_nonneg _) hr.le
  linarith

lemma walkLaurentExponent_nonneg {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) : 0 ≤ walkLaurentExponent r₁ r₂ := by
  unfold walkLaurentExponent
  linarith [two_le_add_inv hr₁, two_le_add_inv hr₂]

lemma twoDimHeatGeneratingTerm_nonneg {s r₁ r₂ : ℝ}
    (hs : 0 ≤ s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (z : ℤ × ℤ) :
    0 ≤ twoDimHeatGeneratingTerm s r₁ r₂ z := by
  unfold twoDimHeatGeneratingTerm productKernel
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (oneDimHeatKernel_nonneg hs z.1) (oneDimHeatKernel_nonneg hs z.2))
      (zpow_nonneg hr₁.le _))
    (zpow_nonneg hr₂.le _)

lemma dampedHeatGeneratingTerm_nonneg {μ r₁ r₂ s : ℝ}
    (hs : 0 ≤ s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (z : ℤ × ℤ) :
    0 ≤ dampedHeatGeneratingTerm μ r₁ r₂ s z :=
  mul_nonneg (Real.exp_nonneg _) (twoDimHeatGeneratingTerm_nonneg hs hr₁ hr₂ z)

lemma summable_dampedHeatGeneratingTerm_time (μ r₁ r₂ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Summable (dampedHeatGeneratingTerm μ r₁ r₂ s) := by
  exact (summable_twoDimHeatGeneratingTerm hs hr₁ hr₂).mul_left
    (Real.exp (-(μ * s)))

lemma summable_abs_dampedHeatGeneratingTerm_time (μ r₁ r₂ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Summable (fun z => |dampedHeatGeneratingTerm μ r₁ r₂ s z|) := by
  apply (summable_dampedHeatGeneratingTerm_time μ r₁ r₂ hs hr₁ hr₂).congr
  intro z
  exact (abs_of_nonneg (dampedHeatGeneratingTerm_nonneg hs hr₁ hr₂ z)).symm

/-- The exact time-wise sum, including its domain of absolute convergence. -/
lemma tsum_abs_dampedHeatGeneratingTerm_time (μ r₁ r₂ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (∑' z, |dampedHeatGeneratingTerm μ r₁ r₂ s z|) =
      Real.exp ((walkLaurentExponent r₁ r₂ - μ) * s) := by
  calc
    (∑' z, |dampedHeatGeneratingTerm μ r₁ r₂ s z|) =
        ∑' z, dampedHeatGeneratingTerm μ r₁ r₂ s z := by
      apply tsum_congr
      intro z
      exact abs_of_nonneg (dampedHeatGeneratingTerm_nonneg hs hr₁ hr₂ z)
    _ = Real.exp (-(μ * s)) * ∑' z, twoDimHeatGeneratingTerm s r₁ r₂ z := by
      exact tsum_mul_left
    _ = Real.exp (-(μ * s)) * Real.exp (s * walkLaurentExponent r₁ r₂) := by
      rw [tsum_twoDimHeatGeneratingTerm hs hr₁ hr₂]
      rfl
    _ = Real.exp ((walkLaurentExponent r₁ r₂ - μ) * s) := by
      rw [← Real.exp_add]
      congr 1
      ring

lemma integrableOn_dampedHeatGeneratingTerm {μ r₁ r₂ : ℝ}
    (hμ : 0 < μ) (z : ℤ × ℤ) :
    IntegrableOn (dampedHeatGeneratingTerm μ r₁ r₂ · z) (Ioi 0) := by
  have h := (integrableOn_damped_productKernel hμ z).mul_const
    (r₁ ^ z.1 * r₂ ^ z.2)
  apply h.congr
  filter_upwards with s
  simp only [dampedHeatGeneratingTerm, twoDimHeatGeneratingTerm, productKernel,
    oneDimHeatKernel_eq_classicalWalkKernel]
  ring

/-- Tonelli for the positive real Laurent coefficients.  The absolute sum is
exactly an exponential, so all domination hypotheses are checked rather than
inferred from formal power-series algebra. -/
theorem summable_and_tsum_massiveGeneratingCoefficient {μ r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hconv : walkLaurentExponent r₁ r₂ < μ) :
    Summable (massiveGeneratingCoefficient μ r₁ r₂) ∧
      (∑' z, massiveGeneratingCoefficient μ r₁ r₂ z) =
        (μ - walkLaurentExponent r₁ r₂)⁻¹ := by
  have hμ : 0 < μ :=
    (walkLaurentExponent_nonneg hr₁ hr₂).trans_lt hconv
  let f : (ℤ × ℤ) → ℝ → ℝ := fun z s => dampedHeatGeneratingTerm μ r₁ r₂ s z
  have hf (z : ℤ × ℤ) : IntegrableOn (f z) (Ioi 0) :=
    integrableOn_dampedHeatGeneratingTerm hμ z
  have htime {s : ℝ} (hs : 0 < s) :
      (∑' z, ‖f z s‖) = Real.exp ((walkLaurentExponent r₁ r₂ - μ) * s) := by
    simpa only [Real.norm_eq_abs] using
      tsum_abs_dampedHeatGeneratingTerm_time μ r₁ r₂ hs.le hr₁ hr₂
  have hswap := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi 0)) (F := f)
    (bound := fun z s => ‖f z s‖)
    (fun z => (hf z).1) (fun z => Filter.Eventually.of_forall (fun s => le_rfl))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      simpa only [f, Real.norm_eq_abs] using
        (summable_abs_dampedHeatGeneratingTerm_time μ r₁ r₂ hs.le hr₁ hr₂))
    (by
      apply (integrableOn_exp_mul_Ioi (a := walkLaurentExponent r₁ r₂ - μ)
        (by linarith) 0).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (htime hs).symm)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (summable_dampedHeatGeneratingTerm_time
        μ r₁ r₂ hs.le hr₁ hr₂).hasSum)
  have hleft : (fun z => ∫ s in Ioi 0, f z s) =
      massiveGeneratingCoefficient μ r₁ r₂ := by
    funext z
    simp only [f, dampedHeatGeneratingTerm, twoDimHeatGeneratingTerm, productKernel,
      oneDimHeatKernel_eq_classicalWalkKernel, massiveGeneratingCoefficient,
      massiveWalkKernel]
    change (∫ s in Ioi 0, Real.exp (-(μ * s)) *
      (productKernel (classicalWalkKernel s) z * r₁ ^ z.1 * r₂ ^ z.2)) = _
    rw [show (fun s => Real.exp (-(μ * s)) *
        (productKernel (classicalWalkKernel s) z * r₁ ^ z.1 * r₂ ^ z.2)) =
      (fun s => (Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z) *
        r₁ ^ z.1 * r₂ ^ z.2) by
      funext s
      ring]
    rw [integral_mul_const, integral_mul_const]
    rfl
  rw [hleft] at hswap
  refine ⟨hswap.summable, hswap.tsum_eq.trans ?_⟩
  have hright : (fun s => ∑' z, f z s) =ᵐ[volume.restrict (Ioi 0)]
      fun s => Real.exp ((walkLaurentExponent r₁ r₂ - μ) * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← htime hs]
    apply tsum_congr
    intro z
    exact (Real.norm_of_nonneg (dampedHeatGeneratingTerm_nonneg hs.le hr₁ hr₂ z)).symm
  rw [integral_congr_ae hright, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  have h₁ : walkLaurentExponent r₁ r₂ - μ ≠ 0 := sub_ne_zero.mpr hconv.ne
  have h₂ : μ - walkLaurentExponent r₁ r₂ ≠ 0 := sub_ne_zero.mpr hconv.ne'
  field_simp [h₁, h₂]
  ring

/-- Absolute summability of the massive Green coefficients themselves. -/
theorem summable_massiveWalkKernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (massiveWalkKernel μ) := by
  have h := (summable_and_tsum_massiveGeneratingCoefficient
    (μ := μ) (r₁ := 1) (r₂ := 1) zero_lt_one zero_lt_one (by
      norm_num [walkLaurentExponent]
      exact hμ)).1
  apply h.congr
  intro z
  simp [massiveGeneratingCoefficient]

/-- The total mass of the massive resolvent is exactly `μ⁻¹`. -/
theorem tsum_massiveWalkKernel {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, massiveWalkKernel μ z) = μ⁻¹ := by
  have h := (summable_and_tsum_massiveGeneratingCoefficient
    (μ := μ) (r₁ := 1) (r₂ := 1) zero_lt_one zero_lt_one (by
      norm_num [walkLaurentExponent]
      exact hμ)).2
  simp only [massiveGeneratingCoefficient, one_zpow, mul_one, walkLaurentExponent,
    inv_one] at h
  convert h using 1
  ring

/-- Translation acts on a real Laurent generating function by an inverse
frequency factor.  The only premise is summability of the weighted source
coefficients; in particular, this is valid for signed first-difference
kernels as well as for the nonnegative Green kernel. -/
lemma summable_and_tsum_weightedDifference {f : (ℤ × ℤ) → ℝ} {a : ℤ × ℤ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hf : Summable (fun z => f z * r₁ ^ z.1 * r₂ ^ z.2)) :
    Summable (fun z => difference a f z * r₁ ^ z.1 * r₂ ^ z.2) ∧
      (∑' z, difference a f z * r₁ ^ z.1 * r₂ ^ z.2) =
        ((r₁ ^ a.1 * r₂ ^ a.2)⁻¹ - 1) *
          ∑' z, f z * r₁ ^ z.1 * r₂ ^ z.2 := by
  let g : (ℤ × ℤ) → ℝ := fun z => f z * r₁ ^ z.1 * r₂ ^ z.2
  let gs : (ℤ × ℤ) → ℝ := fun z => f (z + a) * r₁ ^ z.1 * r₂ ^ z.2
  let q : ℝ := r₁ ^ a.1 * r₂ ^ a.2
  have hq : q ≠ 0 := by
    exact mul_ne_zero (zpow_ne_zero _ hr₁.ne') (zpow_ne_zero _ hr₂.ne')
  change Summable g at hf
  have hpoint (z : ℤ × ℤ) : q * gs z = g (z + a) := by
    simp only [q, gs, g, Prod.fst_add, Prod.snd_add,
      zpow_add₀ hr₁.ne', zpow_add₀ hr₂.ne']
    ring
  have hgshift : Summable (fun z => g (z + a)) :=
    (Equiv.addRight a).summable_iff.mpr hf
  have hmul : Summable (fun z => q * gs z) := by
    apply hgshift.congr
    intro z
    exact (hpoint z).symm
  have hgs : Summable gs := (summable_mul_left_iff (f := gs) hq).mp hmul
  have hd : (fun z => difference a f z * r₁ ^ z.1 * r₂ ^ z.2) =
      fun z => gs z - g z := by
    funext z
    simp only [difference, gs, g]
    ring
  have hqsum : q * (∑' z, gs z) = ∑' z, g z := by
    calc
      q * (∑' z, gs z) = ∑' z, q * gs z := tsum_mul_left.symm
      _ = ∑' z, g (z + a) := tsum_congr hpoint
      _ = ∑' z, g z := (Equiv.addRight a).tsum_eq g
  have hgsum : (∑' z, gs z) = q⁻¹ * ∑' z, g z := by
    calc
      (∑' z, gs z) = q⁻¹ * (q * ∑' z, gs z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      _ = q⁻¹ * ∑' z, g z := by rw [hqsum]
  constructor
  · rw [hd]
    exact hgs.sub hf
  · rw [hd, hgs.tsum_sub hf, hgsum]
    dsimp only [q]
    ring

/-- The exact real-frequency multiplier of the actual integrated
first-difference kernel.  The inverse direction factor is forced by the
forward-difference convention `f (z+a)-f z` and the weight `r^z`. -/
theorem summable_and_tsum_massiveFirstDifferenceKernel_weighted
    {μ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hconv : walkLaurentExponent r₁ r₂ < μ) (a : CardinalDirection) :
    Summable (fun z => massiveFirstDifferenceKernel μ a z * r₁ ^ z.1 * r₂ ^ z.2) ∧
      (∑' z, massiveFirstDifferenceKernel μ a z * r₁ ^ z.1 * r₂ ^ z.2) =
        ((r₁ ^ (directionVector a).1 * r₂ ^ (directionVector a).2)⁻¹ - 1) *
          (μ - walkLaurentExponent r₁ r₂)⁻¹ := by
  have hμ : 0 < μ := (walkLaurentExponent_nonneg hr₁ hr₂).trans_lt hconv
  have hbase := summable_and_tsum_massiveGeneratingCoefficient hr₁ hr₂ hconv
  have hbaseS : Summable (fun z =>
      massiveWalkKernel μ z * r₁ ^ z.1 * r₂ ^ z.2) := by
    change Summable (massiveGeneratingCoefficient μ r₁ r₂)
    exact hbase.1
  have hbaseT : (∑' z, massiveWalkKernel μ z * r₁ ^ z.1 * r₂ ^ z.2) =
      (μ - walkLaurentExponent r₁ r₂)⁻¹ := by
    change (∑' z, massiveGeneratingCoefficient μ r₁ r₂ z) = _
    exact hbase.2
  have hbase' : Summable (fun z =>
      massiveWalkKernel μ z * r₁ ^ z.1 * r₂ ^ z.2) ∧
      (∑' z, massiveWalkKernel μ z * r₁ ^ z.1 * r₂ ^ z.2) =
        (μ - walkLaurentExponent r₁ r₂)⁻¹ := ⟨hbaseS, hbaseT⟩
  have h := summable_and_tsum_weightedDifference
    (f := massiveWalkKernel μ) (a := directionVector a) hr₁ hr₂ hbase'.1
  rw [hbase'.2] at h
  have hfun : (fun z => difference (directionVector a) (massiveWalkKernel μ) z *
      r₁ ^ z.1 * r₂ ^ z.2) = fun z =>
        massiveFirstDifferenceKernel μ a z * r₁ ^ z.1 * r₂ ^ z.2 := by
    funext z
    rw [massiveFirstDifferenceKernel_eq_difference hμ a z]
  rw [hfun] at h
  exact h

/-- The exact real-frequency multiplier of the actual integrated
second-difference kernel, obtained by applying the translation theorem to the
proved first-difference coefficients themselves. -/
theorem summable_and_tsum_massiveSecondDifferenceKernel_weighted
    {μ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hconv : walkLaurentExponent r₁ r₂ < μ) (a b : CardinalDirection) :
    Summable (fun z =>
      massiveSecondDifferenceKernel μ a b z * r₁ ^ z.1 * r₂ ^ z.2) ∧
      (∑' z, massiveSecondDifferenceKernel μ a b z * r₁ ^ z.1 * r₂ ^ z.2) =
        ((r₁ ^ (directionVector b).1 * r₂ ^ (directionVector b).2)⁻¹ - 1) *
          (((r₁ ^ (directionVector a).1 * r₂ ^ (directionVector a).2)⁻¹ - 1) *
            (μ - walkLaurentExponent r₁ r₂)⁻¹) := by
  have hμ : 0 < μ := (walkLaurentExponent_nonneg hr₁ hr₂).trans_lt hconv
  have hfirst := summable_and_tsum_massiveFirstDifferenceKernel_weighted
    hr₁ hr₂ hconv a
  have h := summable_and_tsum_weightedDifference
    (f := massiveFirstDifferenceKernel μ a) (a := directionVector b) hr₁ hr₂ hfirst.1
  rw [hfirst.2] at h
  have hfa : massiveFirstDifferenceKernel μ a =
      difference (directionVector a) (massiveWalkKernel μ) :=
    funext (massiveFirstDifferenceKernel_eq_difference hμ a)
  have hfun : (fun z => difference (directionVector b)
      (massiveFirstDifferenceKernel μ a) z * r₁ ^ z.1 * r₂ ^ z.2) = fun z =>
        massiveSecondDifferenceKernel μ a b z * r₁ ^ z.1 * r₂ ^ z.2 := by
    funext z
    rw [massiveSecondDifferenceKernel_eq_difference hμ a b z, hfa]
  rw [hfun] at h
  exact h

#print axioms summable_and_tsum_massiveGeneratingCoefficient
#print axioms summable_massiveWalkKernel
#print axioms tsum_massiveWalkKernel
#print axioms summable_and_tsum_weightedDifference
#print axioms summable_and_tsum_massiveFirstDifferenceKernel_weighted
#print axioms summable_and_tsum_massiveSecondDifferenceKernel_weighted

end
end SquareIce.MassiveHeat
