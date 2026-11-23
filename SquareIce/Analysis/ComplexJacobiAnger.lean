import SquareIce.Analysis.SmoothPeriodicResolvent
import SquareIce.Analysis.MassiveResolventGenerating

/-!
# Complex Laurent characteristic of the series-defined Bessel walk

The reindexing is the same `skellamEquiv` used in `HeatCharacteristic`, but the
weights here are genuinely complex.  No real positive-frequency theorem is
applied to a complex frequency.
-/

open scoped BigOperators Topology Real ComplexConjugate
open Filter MeasureTheory Set
open Complex

namespace SquareIce.MassiveHeat
namespace ComplexJacobiAnger

noncomputable section

set_option maxHeartbeats 800000

/-- Two complex Poisson weights. -/
def complexPoissonPairTerm (s : ℝ) (z : ℂ) (q : ℕ × ℕ) : ℂ :=
  (((s : ℂ) * z) ^ q.1 / (q.1.factorial : ℂ)) *
    (((s : ℂ) / z) ^ q.2 / (q.2.factorial : ℂ))

/-- A complex character weight on a summand of the actual real Bessel series. -/
def complexWeightedBesselDouble (s : ℝ) (z : ℂ) (q : ℤ × ℕ) : ℂ :=
  (modifiedBesselTerm s q.2 q.1.natAbs : ℂ) * z ^ q.1

lemma complexWeightedBesselDouble_eq_complexPoissonPairTerm
    {s : ℝ} {z : ℂ} (hz : z ≠ 0) (q : ℤ × ℕ) :
    complexWeightedBesselDouble s z q =
      complexPoissonPairTerm s z (poissonIndexEquiv q) := by
  rcases q with ⟨k, j⟩
  cases k with
  | ofNat n =>
      simp [complexWeightedBesselDouble, complexPoissonPairTerm,
        modifiedBesselTerm, poissonIndexEquiv, skellamEquiv, zpow_natCast,
        pow_add, mul_pow, div_pow]
      field_simp
      ring
  | negSucc n =>
      simp [complexWeightedBesselDouble, complexPoissonPairTerm,
        modifiedBesselTerm, poissonIndexEquiv, skellamEquiv, zpow_neg,
        zpow_natCast, pow_add, mul_pow, div_pow, hz]
      field_simp
      ring

lemma summable_norm_complexPow_div_factorial (a : ℂ) :
    Summable (fun n : ℕ => ‖a ^ n / (n.factorial : ℂ)‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => le_of_eq ?_) (Real.summable_pow_div_factorial ‖a‖)
  simp only [norm_div, norm_pow, norm_natCast, Real.norm_of_nonneg]

lemma summable_complexPoissonPairTerm (s : ℝ) (z : ℂ) :
    Summable (complexPoissonPairTerm s z) := by
  unfold complexPoissonPairTerm
  exact summable_mul_of_summable_norm
    (f := fun R : ℕ => ((s : ℂ) * z) ^ R / (R.factorial : ℂ))
    (g := fun L : ℕ => ((s : ℂ) / z) ^ L / (L.factorial : ℂ))
    (summable_norm_complexPow_div_factorial ((s : ℂ) * z))
    (summable_norm_complexPow_div_factorial ((s : ℂ) / z))

lemma tsum_complexPoissonPairTerm (s : ℝ) (z : ℂ) :
    (∑' q : ℕ × ℕ, complexPoissonPairTerm s z q) =
      Complex.exp ((s : ℂ) * z + (s : ℂ) / z) := by
  have hR := summable_norm_complexPow_div_factorial ((s : ℂ) * z)
  have hL := summable_norm_complexPow_div_factorial ((s : ℂ) / z)
  calc
    (∑' q : ℕ × ℕ, complexPoissonPairTerm s z q) =
        (∑' R : ℕ, ((s : ℂ) * z) ^ R / (R.factorial : ℂ)) *
          ∑' L : ℕ, ((s : ℂ) / z) ^ L / (L.factorial : ℂ) := by
      exact (tsum_mul_tsum_of_summable_norm hR hL).symm
    _ = Complex.exp ((s : ℂ) * z) * Complex.exp ((s : ℂ) / z) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact congrArg₂ (· * ·)
        (NormedSpace.expSeries_div_hasSum_exp ((s : ℂ) * z)).tsum_eq
        (NormedSpace.expSeries_div_hasSum_exp ((s : ℂ) / z)).tsum_eq
    _ = Complex.exp ((s : ℂ) * z + (s : ℂ) / z) := (Complex.exp_add _ _).symm

lemma summable_complexWeightedBesselDouble {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
    Summable (complexWeightedBesselDouble s z) := by
  have hcomp : Summable (fun q : ℤ × ℕ =>
      complexPoissonPairTerm s z (poissonIndexEquiv q)) :=
    (poissonIndexEquiv.summable_iff
      (f := complexPoissonPairTerm s z)).mpr (summable_complexPoissonPairTerm s z)
  exact hcomp.congr
    (fun q => (complexWeightedBesselDouble_eq_complexPoissonPairTerm hz q).symm)

lemma tsum_complexWeightedBesselDouble {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
    (∑' q : ℤ × ℕ, complexWeightedBesselDouble s z q) =
      Complex.exp ((s : ℂ) * z + (s : ℂ) / z) := by
  calc
    (∑' q : ℤ × ℕ, complexWeightedBesselDouble s z q) =
        ∑' q : ℤ × ℕ, complexPoissonPairTerm s z (poissonIndexEquiv q) :=
      tsum_congr (complexWeightedBesselDouble_eq_complexPoissonPairTerm hz)
    _ = ∑' q : ℕ × ℕ, complexPoissonPairTerm s z q :=
      poissonIndexEquiv.tsum_eq (complexPoissonPairTerm s z)
    _ = Complex.exp ((s : ℂ) * z + (s : ℂ) / z) :=
      tsum_complexPoissonPairTerm s z

lemma oneDimHeatKernel_mul_zpow_eq_tsum_complex (s : ℝ) (z : ℂ) (k : ℤ) :
    (oneDimHeatKernel s k : ℂ) * z ^ k =
      (Real.exp (-2 * s) : ℂ) * ∑' j : ℕ, complexWeightedBesselDouble s z (k, j) := by
  simp only [oneDimHeatKernel, modifiedBessel, complexWeightedBesselDouble,
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_tsum, mul_assoc,
    ← tsum_mul_right]

lemma summable_oneDimHeatKernel_mul_zpow_complex {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
    Summable (fun k : ℤ => (oneDimHeatKernel s k : ℂ) * z ^ k) := by
  have hdouble := summable_complexWeightedBesselDouble (s := s) hz
  have houter : Summable
      (fun k : ℤ => ∑' j : ℕ, complexWeightedBesselDouble s z (k, j)) :=
    hdouble.prod
  exact houter.mul_left (Real.exp (-2 * s) : ℂ) |>.congr
    (fun k => (oneDimHeatKernel_mul_zpow_eq_tsum_complex s z k).symm)

/-- Exact complex Laurent characteristic of the actual series-defined walk.
The summability assertion does not replace `z` by a positive real number. -/
theorem summable_and_tsum_oneDimHeatKernel_mul_zpow_complex
    {s : ℝ} {z : ℂ} (hz : z ≠ 0) :
    Summable (fun k : ℤ => (oneDimHeatKernel s k : ℂ) * z ^ k) ∧
    (∑' k : ℤ, (oneDimHeatKernel s k : ℂ) * z ^ k) =
      Complex.exp ((s : ℂ) * (z + z⁻¹ - 2)) := by
  refine ⟨summable_oneDimHeatKernel_mul_zpow_complex hz, ?_⟩
  have hdouble := summable_complexWeightedBesselDouble (s := s) hz
  calc
    (∑' k : ℤ, (oneDimHeatKernel s k : ℂ) * z ^ k) =
        ∑' k : ℤ, (Real.exp (-2 * s) : ℂ) *
          ∑' j : ℕ, complexWeightedBesselDouble s z (k, j) :=
      tsum_congr (oneDimHeatKernel_mul_zpow_eq_tsum_complex s z)
    _ = (Real.exp (-2 * s) : ℂ) *
        ∑' k : ℤ, ∑' j : ℕ, complexWeightedBesselDouble s z (k, j) := by
      rw [tsum_mul_left]
    _ = (Real.exp (-2 * s) : ℂ) *
        ∑' q : ℤ × ℕ, complexWeightedBesselDouble s z q := by
      rw [hdouble.tsum_prod]
    _ = (Real.exp (-2 * s) : ℂ) *
        Complex.exp ((s : ℂ) * z + (s : ℂ) / z) := by
      rw [tsum_complexWeightedBesselDouble hz]
    _ = Complex.exp ((s : ℂ) * (z + z⁻¹ - 2)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      field_simp [hz]
      push_cast
      ring

/-- Absolute convergence in the strong norm-series sense, for nonnegative
heat time and every nonzero complex frequency.  In particular this covers the
whole complex unit circle without any conditional-convergence loophole. -/
theorem summable_norm_oneDimHeatKernel_mul_zpow_complex
    {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ≠ 0) :
    Summable (fun k : ℤ => ‖(oneDimHeatKernel s k : ℂ) * z ^ k‖) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hreal := summable_oneDimHeatKernel_mul_zpow hs hr
  apply hreal.congr
  intro k
  change oneDimHeatKernel s k * ‖z‖ ^ k = ‖(oneDimHeatKernel s k : ℂ) * z ^ k‖
  rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (oneDimHeatKernel_nonneg hs k)]

open DiscreteMikhlin

/-- Powers of the positive unit character retain the Fourier sign convention. -/
lemma periodicPhase_neg_one_zpow (k : ℤ) (x : ℝ) :
    (periodicPhase (-1) x) ^ k = periodicPhase (-k) x := by
  unfold periodicPhase
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma periodicPhase_mul_periodicPhase_neg (n k : ℤ) (x : ℝ) :
    periodicPhase n x * periodicPhase (-k) x = periodicPhase (n - k) x := by
  unfold periodicPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma periodicPhase_neg_one_ne_zero (x : ℝ) : periodicPhase (-1) x ≠ 0 := by
  intro h
  have := norm_periodicPhase (-1) x
  rw [h, norm_zero] at this
  norm_num at this

/-- The one-period character orthogonality integral, with the exact sign used
by `periodicKernel2`. -/
lemma periodicKernel_eq_phase_integral (m : ℝ → ℂ) (n : ℤ) :
    periodicKernel m n = ∫ x in (0 : ℝ)..1, periodicPhase n x * m x := by
  rw [periodicKernel_eq_exp_integral]
  rfl

lemma integral_periodicPhase (n : ℤ) :
    (∫ x in (0 : ℝ)..1, periodicPhase n x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [periodicPhase]
  · rw [if_neg hn]
    let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero) (by exact_mod_cast hn)
    have hfun : (fun x : ℝ => periodicPhase n x) =
        fun x : ℝ => Complex.exp (c * (x : ℂ)) := by
      funext x
      unfold periodicPhase
      congr 1
    rw [hfun, integral_exp_mul_complex hc]
    have hc1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      rw [show c * (1 : ℝ) = (((-n : ℤ) : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp [c]
        push_cast
        ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-n)
    rw [hc1]
    simp

/-- Coefficient extraction for an absolutely summable nonnegative real
sequence.  This is elementary dominated convergence against the unit Fourier
characters, not an appeal to an unproved inversion theorem. -/
theorem periodicKernel_eq_of_tsum_periodicPhase
    {p : ℤ → ℝ} (hp : Summable p) (hp_nonneg : ∀ k, 0 ≤ p k)
    {m : ℝ → ℂ}
    (hm : ∀ x, m x = ∑' k : ℤ, (p k : ℂ) * (periodicPhase (-1) x) ^ k)
    (n : ℤ) : periodicKernel m n = (p n : ℂ) := by
  rw [periodicKernel_eq_exp_integral]
  change (∫ x in (0 : ℝ)..1, periodicPhase n x * m x) = (p n : ℂ)
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let F : ℤ → ℝ → ℂ := fun k x =>
    periodicPhase n x * ((p k : ℂ) * (periodicPhase (-1) x) ^ k)
  have hFcont (k : ℤ) : Continuous (F k) := by
    apply Continuous.mul (continuous_periodicPhase n)
    apply Continuous.mul continuous_const
    simp_rw [periodicPhase_neg_one_zpow]
    exact continuous_periodicPhase (-k)
  have hFint (k : ℤ) : Integrable (F k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      ((hFcont k).intervalIntegrable 0 1)
  have hFnorm (k : ℤ) : ∀ x : ℝ, ‖F k x‖ = p k := by
    intro x
    simp only [F, norm_mul, norm_periodicPhase, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hp_nonneg k), norm_zpow,
      norm_periodicPhase, one_zpow, mul_one]
  have hFintnorm (k : ℤ) :
      (∫ x in Set.Ioc (0 : ℝ) 1, ‖F k x‖) = p k := by
    simp_rw [hFnorm k]
    simp
  have hFsum : Summable (fun k => ∫ x in Set.Ioc (0 : ℝ) 1, ‖F k x‖) := by
    apply hp.congr
    exact fun k => (hFintnorm k).symm
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hFint hFsum
  have hFform (k : ℤ) : ∀ x : ℝ, F k x = (p k : ℂ) * periodicPhase (n - k) x := by
    intro x
    simp only [F, periodicPhase_neg_one_zpow]
    rw [show (p k : ℂ) * periodicPhase (n - k) x =
      (p k : ℂ) * (periodicPhase n x * periodicPhase (-k) x) by
      rw [periodicPhase_mul_periodicPhase_neg]]
    ring
  have hFintform (k : ℤ) :
      (∫ x in Set.Ioc (0 : ℝ) 1, F k x) =
        (p k : ℂ) * (if n - k = 0 then 1 else 0) := by
    calc
      (∫ x in Set.Ioc (0 : ℝ) 1, F k x) =
          ∫ x in Set.Ioc (0 : ℝ) 1, (p k : ℂ) * periodicPhase (n - k) x :=
        integral_congr_ae (Filter.Eventually.of_forall (hFform k))
      _ = (p k : ℂ) * ∫ x in Set.Ioc (0 : ℝ) 1, periodicPhase (n - k) x :=
        integral_const_mul (p k : ℂ) (periodicPhase (n - k))
      _ = (p k : ℂ) * (if n - k = 0 then 1 else 0) := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          integral_periodicPhase]
  calc
    (∫ x in Set.Ioc (0 : ℝ) 1, periodicPhase n x * m x) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ∑' k, F k x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hm, tsum_mul_left]
    _ = ∑' k, ∫ x in Set.Ioc (0 : ℝ) 1, F k x := hswap.symm
    _ = ∑' k, (p k : ℂ) * (if n - k = 0 then 1 else 0) :=
      tsum_congr hFintform
    _ = (p n : ℂ) := by
      rw [tsum_eq_single n]
      · simp
      · intro k hkn
        have hsub : n - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkn)
        simp [hsub]

/-- The exact complex characteristic, written with the positive unit Fourier
character. -/
def oneDimComplexHeatCharacteristic (s : ℝ) (x : ℝ) : ℂ :=
  ∑' k : ℤ, (oneDimHeatKernel s k : ℂ) * (periodicPhase (-1) x) ^ k

lemma oneDimComplexHeatCharacteristic_eq_exp (s : ℝ) (x : ℝ) :
    oneDimComplexHeatCharacteristic s x =
      Complex.exp ((s : ℂ) *
        (periodicPhase (-1) x + (periodicPhase (-1) x)⁻¹ - 2)) :=
  (summable_and_tsum_oneDimHeatKernel_mul_zpow_complex
    (periodicPhase_neg_one_ne_zero x)).2

lemma periodicKernel_oneDimComplexHeatCharacteristic {s : ℝ} (hs : 0 ≤ s)
    (n : ℤ) : periodicKernel (oneDimComplexHeatCharacteristic s) n =
      (oneDimHeatKernel s n : ℂ) := by
  apply periodicKernel_eq_of_tsum_periodicPhase
    (summable_oneDimHeatKernel hs) (oneDimHeatKernel_nonneg hs)
  intro x
  rfl

lemma periodicPhase_neg_one_add_inv (x : ℝ) :
    periodicPhase (-1) x + (periodicPhase (-1) x)⁻¹ =
      (2 * Real.cos (2 * Real.pi * x) : ℝ) := by
  have hinv : (periodicPhase (-1) x)⁻¹ = periodicPhase 1 x := by
    simpa using periodicPhase_neg_one_zpow (-1) x
  rw [hinv]
  rw [show periodicPhase (-1) x =
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) by
    unfold periodicPhase
    congr 1
    push_cast
    ring]
  rw [show periodicPhase 1 x =
      Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) by
    unfold periodicPhase
    congr 1
    push_cast
    ring]
  change Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) +
    Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) =
      ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ)
  simp only [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat]
  unfold Complex.cos
  ring

/-- Jacobi--Anger in the cosine normalization of the walk denominator. -/
theorem oneDimComplexHeatCharacteristic_eq_cos (s : ℝ) (x : ℝ) :
    oneDimComplexHeatCharacteristic s x =
      Complex.exp ((s * (2 * Real.cos (2 * Real.pi * x) - 2) : ℝ) : ℂ) := by
  rw [oneDimComplexHeatCharacteristic_eq_exp,
    periodicPhase_neg_one_add_inv]
  congr 1
  push_cast
  ring

/-- The product form of the actual two-dimensional heat characteristic. -/
def twoDimComplexHeatCharacteristic (s : ℝ) (x y : ℝ) : ℂ :=
  oneDimComplexHeatCharacteristic s x * oneDimComplexHeatCharacteristic s y

lemma twoDimComplexHeatCharacteristic_eq_cos (s : ℝ) (x y : ℝ) :
    twoDimComplexHeatCharacteristic s x y =
      Complex.exp ((s * (2 * Real.cos (2 * Real.pi * x) +
        2 * Real.cos (2 * Real.pi * y) - 4) : ℝ) : ℂ) := by
  unfold twoDimComplexHeatCharacteristic
  rw [oneDimComplexHeatCharacteristic_eq_cos,
    oneDimComplexHeatCharacteristic_eq_cos, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma periodicKernel2_twoDimComplexHeatCharacteristic {s : ℝ} (hs : 0 ≤ s)
    (n : Fin 2 → ℤ) :
    periodicKernel2 (twoDimComplexHeatCharacteristic s) n =
      (productKernel (oneDimHeatKernel s)
        ((finTwoArrowEquiv ℤ) n) : ℂ) := by
  rw [periodicKernel2]
  simp_rw [show ∀ x : ℝ, periodicKernel (twoDimComplexHeatCharacteristic s x) (n 1) =
      oneDimComplexHeatCharacteristic s x * (oneDimHeatKernel s (n 1) : ℂ) from
    fun x => by
      unfold twoDimComplexHeatCharacteristic
      rw [periodicKernel_eq_exp_integral]
      change (∫ y in (0 : ℝ)..1, periodicPhase (n 1) y *
        (oneDimComplexHeatCharacteristic s x * oneDimComplexHeatCharacteristic s y)) = _
      rw [show (fun y : ℝ => periodicPhase (n 1) y *
          (oneDimComplexHeatCharacteristic s x * oneDimComplexHeatCharacteristic s y)) =
        (fun y : ℝ => oneDimComplexHeatCharacteristic s x *
          (periodicPhase (n 1) y * oneDimComplexHeatCharacteristic s y)) by
        funext y
        ring]
      rw [intervalIntegral.integral_const_mul]
      rw [← periodicKernel_eq_phase_integral,
        periodicKernel_oneDimComplexHeatCharacteristic hs]]
  rw [show (fun x : ℝ => periodicPhase (n 0) x *
      (oneDimComplexHeatCharacteristic s x * (oneDimHeatKernel s (n 1) : ℂ))) =
    (fun x : ℝ => (periodicPhase (n 0) x * oneDimComplexHeatCharacteristic s x) *
      (oneDimHeatKernel s (n 1) : ℂ)) by
      funext x
      ring]
  rw [intervalIntegral.integral_mul_const]
  rw [← periodicKernel_eq_phase_integral,
    periodicKernel_oneDimComplexHeatCharacteristic hs]
  simp [productKernel, finTwoArrowEquiv_apply]

end
end ComplexJacobiAnger
end SquareIce.MassiveHeat
