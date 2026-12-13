import SquareIce.Analysis.Multipliers.FirstFamilyLpBridge

/-!
# The literal adjoint of the massive `b₁A₂` multiplier

For the existing `massiveMultiplierOperator`, this file identifies its Hilbert
adjoint without replacing the symbol by a real surrogate.  If `m` is the
literal symbol and `K` its Fourier kernel, then the adjoint symbol is `conj m`
and the adjoint kernel is `fun k => conj (K (-k))`.  We also identify the raw
counting-measure convolution of that kernel on `ℓ²` and prove the same
mass-uniform strong `(2,2)` estimate, with constant `2`, as for the original.

This is the exact dual-side algebra needed before a `p > 2` duality argument.
It does **not** prove a weak `(1,1)` estimate, a `p > 2` estimate, or `eq:mul1`.
The only interpolation input used from `FirstFamilyLpBridge` is its `ℓ²`
identification and counting-measure norm conversion, not its conditional
Marcinkiewicz theorem.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal lp
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

open Transverse

/-- Complex conjugation of the exponential is frequency reversal. -/
lemma unitExp_neg_eq_conj (x : ℝ) :
    unitExp (-x) = conj (unitExp x) := by
  rw [unitExp_eq_cos_add_sin, unitExp_eq_cos_add_sin, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;> simp

/-- The conjugate of the literal `b₁A₂` symbol is the same literal symbol at
reversed frequencies.  The denominator is real and even; no `64 / μ` bound is
used in this identity. -/
theorem conj_firstFamilyB1A2 (μ x y : ℝ) :
    conj (firstFamilyB1A2 μ x y) = firstFamilyB1A2 μ (-x) (-y) := by
  unfold firstFamilyB1A2 Transverse.A2 massiveDenominator massiveLambda
  rw [unitExp_neg_eq_conj, unitExp_neg_eq_conj, Real.cos_neg, Real.cos_neg]
  simp only [map_div₀, map_mul, map_sub, map_add, map_neg, map_one,
    Complex.conj_ofReal]

/-- The torus symbol of the Hilbert adjoint. -/
def massiveAdjointSymbolTorus (μ : ℝ) (z : TwoTorus) : ℂ :=
  conj (massiveSymbolTorus μ z)

/-- The exact reversed-conjugate convolution kernel. -/
def massiveAdjointB1A2Kernel (μ : ℝ) (k : TwoIndex) : ℂ :=
  conj (massiveB1A2Kernel μ (-k))

/-- The reversed-conjugate kernel is precisely the Fourier coefficient
sequence of the conjugate literal symbol. -/
theorem massiveAdjointB1A2Kernel_eq_mFourierCoeff (μ : ℝ) (k : TwoIndex) :
    massiveAdjointB1A2Kernel μ k =
      UnitAddTorus.mFourierCoeff (massiveAdjointSymbolTorus μ) k := by
  unfold massiveAdjointB1A2Kernel massiveAdjointSymbolTorus massiveB1A2Kernel
    UnitAddTorus.mFourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [neg_neg, smul_eq_mul, map_mul, UnitAddTorus.mFourier_neg]

/-- Summability of the adjoint kernel follows by the two isometries `conj` and
frequency reversal, not by a mass-dependent `ℓ¹` estimate. -/
theorem summable_massiveAdjointB1A2Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (massiveAdjointB1A2Kernel μ) := by
  unfold massiveAdjointB1A2Kernel
  exact summable_star_iff.mpr
    ((summable_massiveB1A2Kernel hμ).comp_injective neg_injective)

/-- Matrix coefficients of the actual Hilbert adjoint.  Notice the reversal:
the source index is `m`, so the coefficient is `K*(n-m)`. -/
theorem massiveMultiplierOperator_adjoint_single {μ : ℝ} (hμ : 0 < μ)
    (n m : TwoIndex) :
    (massiveMultiplierOperator μ hμ).adjoint (lp.single 2 m (1 : ℂ)) n =
      massiveAdjointB1A2Kernel μ (n - m) := by
  calc
    (massiveMultiplierOperator μ hμ).adjoint (lp.single 2 m (1 : ℂ)) n =
        inner ℂ (lp.single 2 n (1 : ℂ))
          ((massiveMultiplierOperator μ hμ).adjoint (lp.single 2 m (1 : ℂ))) := by
      rw [lp.inner_single_left, RCLike.inner_apply]
      simp
    _ = inner ℂ (massiveMultiplierOperator μ hμ (lp.single 2 n (1 : ℂ)))
          (lp.single 2 m (1 : ℂ)) :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = conj (massiveMultiplierOperator μ hμ (lp.single 2 n (1 : ℂ)) m) := by
      rw [lp.inner_single_right, RCLike.inner_apply]
      simp
    _ = conj (massiveB1A2Kernel μ (m - n)) := by
      rw [massiveMultiplierOperator_single]
    _ = massiveAdjointB1A2Kernel μ (n - m) := by
      unfold massiveAdjointB1A2Kernel
      congr 2
      abel

/-- The actual adjoint has the same mass-uniform `ℓ²` operator-norm bound. -/
theorem norm_massiveMultiplierOperator_adjoint_le {μ : ℝ} (hμ : 0 < μ) :
    ‖(massiveMultiplierOperator μ hμ).adjoint‖ ≤ 2 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact norm_massiveMultiplierOperator_le hμ

/-- On all of `ℓ²`, the raw kernel convolution of the reversed-conjugate
kernel is exactly the Hilbert adjoint of the literal Fourier multiplier. -/
theorem kernelConvolution_massiveAdjointB1A2_eq {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    kernelConvolution (massiveAdjointB1A2Kernel μ) (fun m => a m) n =
      (massiveMultiplierOperator μ hμ).adjoint a n := by
  let T := (massiveMultiplierOperator μ hμ).adjoint
  let E := lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
  have ha := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) a
  have hT := ha.map T (ContinuousLinearMap.continuous T)
  have hEval := hT.map E (ContinuousLinearMap.continuous E)
  calc
    kernelConvolution (massiveAdjointB1A2Kernel μ) (fun m => a m) n =
        ∑' m, E (T (lp.single 2 m (a m))) := by
      apply tsum_congr
      intro m
      have hs : (lp.single 2 m (a m) : lp (fun _ : TwoIndex => ℂ) 2) =
          a m • (lp.single 2 m (1 : ℂ) : lp (fun _ : TwoIndex => ℂ) 2) := by
        simpa using (lp.single_smul (E := fun _ : TwoIndex => ℂ) 2 m (a m) (1 : ℂ))
      change massiveAdjointB1A2Kernel μ (n - m) * a m =
        E (T (lp.single 2 m (a m)))
      rw [hs, map_smul]
      change massiveAdjointB1A2Kernel μ (n - m) * a m =
        a m * T (lp.single 2 m (1 : ℂ)) n
      rw [show T (lp.single 2 m (1 : ℂ)) n = massiveAdjointB1A2Kernel μ (n - m) from
        massiveMultiplierOperator_adjoint_single hμ n m]
      ring
    _ = E (T a) := hEval.tsum_eq
    _ = (massiveMultiplierOperator μ hμ).adjoint a n := rfl

/-- The literal reversed-conjugate kernel is strong `(2,2)` with constant `2`,
uniformly in `μ > 0`, on counting measure. -/
theorem hasStrongType_two_kernelConvolution_massiveAdjointB1A2 {μ : ℝ}
    (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveAdjointB1A2Kernel μ)) 2 2
      Measure.count Measure.count 2 := by
  intro f hf
  let v := memLpTwoToLp hf
  let T := (massiveMultiplierOperator μ hμ).adjoint
  have hconv : kernelConvolution (massiveAdjointB1A2Kernel μ) f =
      fun n => T v n := by
    funext n
    rw [show f = fun m => v m from (coe_memLpTwoToLp hf).symm]
    exact kernelConvolution_massiveAdjointB1A2_eq hμ v n
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hTC : ‖T v‖ ≤ 2 * ‖v‖ :=
    T.le_of_opNorm_le (norm_massiveMultiplierOperator_adjoint_le hμ) v
  have hnorm_out : eLpNorm (kernelConvolution (massiveAdjointB1A2Kernel μ) f)
      2 Measure.count ^ 2 = ENNReal.ofReal (‖T v‖ ^ 2) := by
    rw [hconv, eLpNorm_two_count_eq_ofReal_norm_sq]
  have hnorm_in : eLpNorm f 2 Measure.count ^ 2 =
      ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← coe_memLpTwoToLp hf, eLpNorm_two_count_eq_ofReal_norm_sq]
  apply ENNReal.le_of_rpow_le (by norm_num : (0 : ℝ) < 2)
  rw [ENNReal.rpow_ofNat, ENNReal.rpow_ofNat]
  calc
    eLpNorm (kernelConvolution (massiveAdjointB1A2Kernel μ) f) 2 Measure.count ^ 2 =
        ENNReal.ofReal (‖T v‖ ^ 2) := hnorm_out
    _ ≤ ENNReal.ofReal ((2 * ‖v‖) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [norm_nonneg (T v), norm_nonneg v]
    _ = ENNReal.ofReal (2 ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [mul_pow, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
    _ = (2 * eLpNorm f 2 Measure.count) ^ 2 := by
      rw [mul_pow, ← hnorm_in]
      norm_num

/-- Weak `(2,2)` form for the existing Marcinkiewicz API. -/
theorem hasWeakType_two_kernelConvolution_massiveAdjointB1A2 {μ : ℝ}
    (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveAdjointB1A2Kernel μ)) 2 2
      Measure.count Measure.count 2 :=
  (hasStrongType_two_kernelConvolution_massiveAdjointB1A2 hμ).hasWeakType (by norm_num)

end

end SquareIce.MassiveMultiplier
