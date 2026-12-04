import SquareIce.Components.O3FiniteSetMaximum
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

set_option warningAsError true

/-!
# Real-order moments of finite-set maxima

This module extends the even-integer finite-set maximum estimates to real
`L^p` exponents.  The next even exponent and monotonicity of `L^p` norms on a
probability space are used; no independence assumption is introduced.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace SquareIce.ComponentBandBridge.O3FiniteSetRealMoments

open SquareIce Components InfiniteVolume Environment
open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.O3FiniteSetMaximum
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedArbitraryBandMoments
open ActualNormalizedSourceEnergy ActualNormalizedHigherBandMoments
open CompatibleO1
open SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- The absolute finite-set maximum underlying `finiteSetMaxSq`. -/
def finiteSetMaxAbs {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) : ℝ :=
  V.sup' hV (fun x => |X x ω|)

lemma finiteSetMaxAbs_nonneg {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) :
    0 ≤ finiteSetMaxAbs V hV X ω := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' hV (fun x => |X x ω|)
  unfold finiteSetMaxAbs
  rw [hx]
  exact abs_nonneg _

lemma finiteSetMaxAbs_sq {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) :
    finiteSetMaxAbs V hV X ω ^ 2 = finiteSetMaxSq V hV X ω := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' hV (fun x => |X x ω|)
    unfold finiteSetMaxAbs finiteSetMaxSq
    rw [he, sq_abs]
    exact Finset.le_sup' (fun x => X x ω ^ 2) hx
  · apply Finset.sup'_le
    intro x hx
    rw [← sq_abs (X x ω)]
    have hle : |X x ω| ≤ finiteSetMaxAbs V hV X ω :=
      Finset.le_sup' (fun y => |X y ω|) hx
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2

lemma measurable_finiteSetMaxAbs {α ι : Type*} [MeasurableSpace α]
    (V : Finset ι) (hV : V.Nonempty) (X : ι → α → ℝ)
    (hmeas : ∀ x ∈ V, Measurable (X x)) :
    Measurable (finiteSetMaxAbs V hV X) := by
  have h : Measurable (V.sup' hV (fun x => fun ω => |X x ω|)) := by
    apply Finset.measurable_sup'
    intro x hx
    exact (hmeas x hx).abs
  convert h using 1
  ext ω
  simp only [finiteSetMaxAbs, Finset.sup'_apply]

lemma integrable_finiteSetMaxSq_pow {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (V : Finset ι) (hV : V.Nonempty) (X : ι → α → ℝ)
    (hmeas : ∀ x ∈ V, Measurable (X x)) (k : ℕ)
    (hint : ∀ x ∈ V, Integrable (fun ω => X x ω ^ (2 * k)) μ) :
    Integrable (fun ω => finiteSetMaxSq V hV X ω ^ k) μ := by
  let H := finiteSetMaxSq V hV X
  have hmeasH : Measurable H := by
    have h : Measurable (V.sup' hV (fun x => fun ω => X x ω ^ 2)) := by
      apply Finset.measurable_sup'
      intro x hx
      exact (hmeas x hx).pow_const _
    convert h using 1
    ext ω
    simp only [H, finiteSetMaxSq, Finset.sup'_apply]
  have hsum : Integrable (fun ω => ∑ x ∈ V, X x ω ^ (2 * k)) μ :=
    integrable_finsetSum V (fun x hx => hint x hx)
  apply hsum.mono' (hmeasH.pow_const _).aestronglyMeasurable
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (pow_nonneg (finiteSetMaxSq_nonneg V hV X ω) _)]
    exact finiteSetMaxSq_pow_le_sum V hV X ω k)

lemma memLp_finiteSetMaxAbs_two_mul {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (V : Finset ι) (hV : V.Nonempty) (X : ι → α → ℝ)
    (hmeas : ∀ x ∈ V, Measurable (X x)) {k : ℕ}
    (hint : Integrable (fun ω => finiteSetMaxSq V hV X ω ^ k) μ)
    (hk : 0 < k) :
    MemLp (finiteSetMaxAbs V hV X) (2 * (k : ℝ≥0∞)) μ := by
  rw [← integrable_norm_rpow_iff
    (measurable_finiteSetMaxAbs V hV X hmeas).aestronglyMeasurable
    (by positivity) (by exact ENNReal.mul_ne_top (by norm_num) (by simp))]
  convert hint using 1
  ext ω
  have hc : (2 * (k : ℝ≥0∞)).toReal = (2 * k : ℕ) := by simp
  rw [hc, Real.norm_eq_abs,
    abs_of_nonneg (finiteSetMaxAbs_nonneg V hV X ω),
    Real.rpow_natCast, pow_mul, finiteSetMaxAbs_sq]

lemma lpNorm_finiteSetMaxAbs_two_mul {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (V : Finset ι) (hV : V.Nonempty) (X : ι → α → ℝ)
    (hmeas : ∀ x ∈ V, Measurable (X x)) {k : ℕ} (hk : 0 < k) :
    lpNorm (finiteSetMaxAbs V hV X) (2 * (k : ℝ≥0∞)) μ =
      (∫ ω, finiteSetMaxSq V hV X ω ^ k ∂μ) ^
        (2 * (k : ℝ≥0∞)).toReal⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity)
    (by exact ENNReal.mul_ne_top (by norm_num) (by simp))
    (measurable_finiteSetMaxAbs V hV X hmeas).aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  have hc : (2 * (k : ℝ≥0∞)).toReal = (2 * k : ℕ) := by simp
  rw [hc, Real.norm_eq_abs,
    abs_of_nonneg (finiteSetMaxAbs_nonneg V hV X ω),
    Real.rpow_natCast, pow_mul, finiteSetMaxAbs_sq]


/-- The root of an even-moment envelope, with only elementary power
monotonicity used for the multiplicative constant. -/
lemma rpow_inv_two_mul_le_of_moment_bound {I A B L : ℝ} {k : ℕ}
    (hI : 0 ≤ I) (hA : 0 < A) (hB : 0 < B) (hL : 0 ≤ L) (hk : 0 < k)
    (hmom : I ≤ A * B ^ k * L ^ (2 * k)) :
    I ^ (2 * (k : ℝ))⁻¹ ≤ (1 + A) * Real.sqrt B * L := by
  have hkpos : 0 < 2 * (k : ℝ) := by
    exact_mod_cast (show 0 < 2 * k by omega)
  have hQ : 0 ≤ (1 + A) * Real.sqrt B * L := by positivity
  rw [Real.rpow_inv_le_iff_of_pos hI hQ hkpos]
  have hbase : 1 ≤ 1 + A := by linarith
  have hAPow : A ≤ (1 + A) ^ (2 * k) := by
    calc
      A ≤ (1 + A) ^ 1 := by simp
      _ ≤ (1 + A) ^ (2 * k) := pow_le_pow_right₀ hbase (by omega)
  have hsqrt : (Real.sqrt B) ^ (2 * k) = B ^ k := by
    rw [pow_mul, Real.sq_sqrt hB.le]
  have hnat : I ≤ ((1 + A) * Real.sqrt B * L) ^ (2 * k) := by
    calc
      I ≤ A * B ^ k * L ^ (2 * k) := hmom
      _ ≤ (1 + A) ^ (2 * k) * B ^ k * L ^ (2 * k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hAPow (by positivity)) (by positivity)
      _ = ((1 + A) * Real.sqrt B * L) ^ (2 * k) := by
        rw [mul_pow, mul_pow, hsqrt]
  have hr : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by norm_num
  rw [hr, Real.rpow_natCast]
  exact hnat

/-- Interpolate an even-integer finite-set maximum bound to a real exponent. -/
theorem lpNorm_finiteSetMaxAbs_le_of_even_bound {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (V : Finset ι) (hV : V.Nonempty) (X : ι → α → ℝ)
    (hmeas : ∀ x ∈ V, Measurable (X x))
    (p : ℝ) (_hp : 0 < p) (k : ℕ) (hk : 0 < k) (hpk : p ≤ 2 * (k : ℝ))
    {A B L : ℝ} (hA : 0 < A) (hB : 0 < B) (hL : 0 ≤ L)
    (hint : Integrable (fun ω => finiteSetMaxSq V hV X ω ^ k) μ)
    (hmom : (∫ ω, finiteSetMaxSq V hV X ω ^ k ∂μ) ≤ A * B ^ k * L ^ (2 * k)) :
    lpNorm (finiteSetMaxAbs V hV X) (ENNReal.ofReal p) μ ≤
      (1 + A) * Real.sqrt B * L := by
  let M := finiteSetMaxAbs V hV X
  have hm : Measurable M := measurable_finiteSetMaxAbs V hV X hmeas
  have hmem : MemLp M (2 * (k : ℝ≥0∞)) μ :=
    memLp_finiteSetMaxAbs_two_mul μ V hV X hmeas hint hk
  have hpq : ENNReal.ofReal p ≤ 2 * (k : ℝ≥0∞) := by
    have h := ENNReal.ofReal_le_ofReal hpk
    simpa using h
  have he := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) hpq hm.aestronglyMeasurable
  have hle := ENNReal.toReal_mono hmem.eLpNorm_ne_top he
  rw [toReal_eLpNorm hm.aestronglyMeasurable,
    toReal_eLpNorm hm.aestronglyMeasurable] at hle
  change lpNorm M (ENNReal.ofReal p) μ ≤ _ at hle
  rw [lpNorm_finiteSetMaxAbs_two_mul μ V hV X hmeas hk] at hle
  have hc : (2 * (k : ℝ≥0∞)).toReal = 2 * (k : ℝ) := by simp
  rw [hc] at hle
  apply hle.trans
  exact rpow_inv_two_mul_le_of_moment_bound
    (integral_nonneg (fun ω => pow_nonneg (finiteSetMaxSq_nonneg V hV X ω) _))
    hA hB hL hk hmom

/-- Real-order `L^p` moments of the absolute maximum on the literal native
arbitrary-radius interval.  The constants and hypotheses are exactly those of
`exists_intervalFiniteSetMaxSq_pow_bound`. -/
theorem exists_intervalFiniteSetMaxAbs_real_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℝ), 2 ≤ p →
      ∀ (R L : ℝ), 1 ≤ R → ∀ (V : Finset Lattice) (hV : V.Nonempty),
      lpNorm (finiteSetMaxAbs V hV
        (fun x => normalizedBandBetween R L
          (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x))
        (ENNReal.ofReal p) D.π ≤
        (1 + A) * Real.sqrt (B * (BandMoments.bandJ R L : ℝ)) *
          (p + 2 + Real.logb 2 (2 + (V.card : ℝ))) := by
  obtain ⟨A, B, hA, hB, hbound⟩ := exists_intervalFiniteSetMaxSq_pow_bound
    D E hradius hcross S
  refine ⟨A, B, hA, hB, ?_⟩
  intro p hp R L hR V hV
  let X := fun x => normalizedBandBetween R L
    (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x
  let J : ℝ := BandMoments.bandJ R L
  let k : ℕ := ⌈p / 2⌉₊
  let ell : ℝ := Real.logb 2 (2 + (V.card : ℝ))
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p / 2 := by positivity
  have hk : 0 < k := Nat.ceil_pos.mpr (by linarith)
  have hpk : p ≤ 2 * (k : ℝ) := by
    have h := Nat.le_ceil (p / 2)
    dsimp only [k] at *
    linarith
  have hJ : 0 < J := by dsimp [J, BandMoments.bandJ]; positivity
  have hell : 0 ≤ ell := by
    dsimp [ell]
    apply Real.logb_nonneg (by norm_num)
    have hc : 0 ≤ (V.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hL : 0 ≤ (k : ℝ) + 1 + ell := by positivity
  have hmeas : ∀ x ∈ V, Measurable (X x) := by
    intro x _
    exact measurable_normalizedBandBetween R L _ x
  have hint : Integrable (fun ω => finiteSetMaxSq V hV X ω ^ k) D.π :=
    integrable_finiteSetMaxSq_pow D.π V hV X hmeas k
      (fun x _ => integrable_normalizedBandBetween_pow_two_mul D R L _ x k)
  have hmom : (∫ ω, finiteSetMaxSq V hV X ω ^ k ∂D.π) ≤
      A * (B * J) ^ k * ((k : ℝ) + 1 + ell) ^ (2 * k) := by
    exact hbound k (by omega) R L hR V hV
  have hmain : lpNorm (finiteSetMaxAbs V hV X) (ENNReal.ofReal p) D.π ≤
      (1 + A) * Real.sqrt (B * J) * ((k : ℝ) + 1 + ell) :=
    lpNorm_finiteSetMaxAbs_le_of_even_bound D.π V hV X hmeas
      p hp0 k hk hpk (by positivity) (by positivity) hL hint
      (by simpa only [mul_pow] using hmom)
  have hkell : (k : ℝ) + 1 + ell ≤ p + 2 + ell := by
    have h := Nat.ceil_lt_add_one hp2
    dsimp only [k] at *
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_left hkell (by positivity))

end
end SquareIce.ComponentBandBridge.O3FiniteSetRealMoments
