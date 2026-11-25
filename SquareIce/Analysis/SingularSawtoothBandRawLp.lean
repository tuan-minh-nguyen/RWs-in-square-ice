import SquareIce.Analysis.SingularSawtoothBand
import Carleson.ToMathlib.WeakType
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.NumberTheory.ZetaValues

set_option maxHeartbeats 800000

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The raw convolution operator of the endpoint-flat sawtooth band

The Fourier coefficients of `smoothSawtoothBand` form an absolutely summable
kernel on `ℤ`. This module computes its zero mode, estimates its total mass
by `9π/2`, and realizes the literal convolution as a bounded operator on
counting-measure `Lᵖ(ℤ)` for every `1 ≤ p ≤ ∞`.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

noncomputable section

private lemma smoothSawtoothBand_algebraic (x : ℝ) :
    smoothSawtoothBand x =
      (((Real.pi * x ^ 3 * (1 - x) ^ 3 * (1 - 2 * x) : ℝ) : ℂ) * Complex.I) := by
  with_unfolding_all
  change (x : ℂ) ^ 3 * (1 - (x : ℂ)) ^ 3 *
    (((Real.pi * (1 - 2 * x) : ℝ) : ℂ) * Complex.I) = _
  push_cast
  ring

/-- The mean of the endpoint-flat band vanishes exactly by its half-period
antisymmetry. Thus the zero frequency needs no exceptional mass bound. -/
theorem periodicKernel_smoothSawtoothBand_zero :
    periodicKernel smoothSawtoothBand 0 = 0 := by
  rw [periodicKernel_eq_exp_integral]
  norm_num only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  let F : ℝ → ℂ := fun x =>
    ((Real.pi * (x ^ 8 / 4 - x ^ 7 + 3 * x ^ 6 / 2 - x ^ 5 + x ^ 4 / 4) : ℝ) : ℂ) *
      Complex.I
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (smoothSawtoothBand x) x := by
    intro x _
    have h := ((((((hasDerivAt_id x).pow 8).div_const 4).sub
      ((hasDerivAt_id x).pow 7)).add
      (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id x).pow 6)).div_const 2)).sub
      ((hasDerivAt_id x).pow 5)).add (((hasDerivAt_id x).pow 4).div_const 4)
    have hp : HasDerivAt
        (fun y : ℝ => y ^ 8 / 4 - y ^ 7 + 3 * y ^ 6 / 2 - y ^ 5 + y ^ 4 / 4)
        (2 * x ^ 7 - 7 * x ^ 6 + 9 * x ^ 5 - 5 * x ^ 4 + x ^ 3) x := by
      convert h using 1
      all_goals try { with_unfolding_all rfl }
      case e'_9 =>
        simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, zero_mul,
          zero_add, mul_one]
        ring
    have hpi := hp.const_mul Real.pi
    have hc := hpi.ofReal_comp.mul_const Complex.I
    rw [smoothSawtoothBand_algebraic]
    convert hc using 1
    all_goals try { with_unfolding_all rfl }
    case e'_9 =>
      push_cast
      ring
  have hcont : Continuous smoothSawtoothBand :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothSawtoothBand x).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hcont.intervalIntegrable 0 1)
  change (∫ x in (0 : ℝ)..1, smoothSawtoothBand x) = 0
  rw [hi]
  norm_num [F]

private lemma hasSum_one_div_int_sq :
    HasSum (fun n : ℤ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
  have hp : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℤ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hn : HasSum (fun n : ℕ => (1 : ℝ) / ((-(n : ℤ) : ℤ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6) := by
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hasSum_zeta_two
  have h := HasSum.of_nat_of_neg (f := fun n : ℤ => (1 : ℝ) / (n : ℝ) ^ 2) hp hn
  have heq : Real.pi ^ 2 / 6 + Real.pi ^ 2 / 6 -
      (1 : ℝ) / ((0 : ℤ) : ℝ) ^ 2 = Real.pi ^ 2 / 3 := by
    norm_num
    ring
  rw [← heq]
  exact h

/-- The exact mass bound obtained by summing the quadratic coefficient bound
over both nonzero sides of `ℤ`. -/
theorem tsum_norm_periodicKernel_smoothSawtoothBand_le :
    (∑' n : ℤ, ‖periodicKernel smoothSawtoothBand n‖) ≤ 9 * Real.pi / 2 := by
  let g : ℤ → ℝ := fun n => (27 / (2 * Real.pi)) * (1 / (n : ℝ) ^ 2)
  have hg : Summable g :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
  have hpoint : ∀ n : ℤ, ‖periodicKernel smoothSawtoothBand n‖ ≤ g n := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [g, periodicKernel_smoothSawtoothBand_zero]
    · have h := norm_periodicKernel_smoothSawtoothBand_le hn
      change ‖periodicKernel smoothSawtoothBand n‖ ≤ g n
      rw [show g n = (54 * Real.pi) / (2 * Real.pi * |(n : ℝ)|) ^ 2 by
        dsimp [g]
        rw [mul_pow, mul_pow, sq_abs]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
        field_simp
        ring]
      exact h
  calc
    (∑' n : ℤ, ‖periodicKernel smoothSawtoothBand n‖) ≤ ∑' n : ℤ, g n :=
      summable_periodicKernel_smoothSawtoothBand.norm.tsum_le_tsum hpoint hg
    _ = (27 / (2 * Real.pi)) * (Real.pi ^ 2 / 3) := by
      rw [show (∑' n : ℤ, g n) =
        (27 / (2 * Real.pi)) * ∑' n : ℤ, (1 : ℝ) / (n : ℝ) ^ 2 by
          dsimp [g]
          rw [tsum_mul_left]]
      rw [hasSum_one_div_int_sq.tsum_eq]
    _ = 9 * Real.pi / 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring

end

end DiscreteMikhlin

namespace DiscreteMikhlin

noncomputable section

/-- The literal convolution by the Fourier coefficients of the endpoint-flat
band. The summation index `n - m` is the same one appearing in the Fourier
matrix formula; no principal-value convention is needed for this kernel. -/
def smoothSawtoothBandConvolution (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' m : ℤ, periodicKernel smoothSawtoothBand (n - m) * f m

private lemma measurePreserving_count_of_bijective_band
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [Countable α] {f : α → β} (hf : Function.Bijective f) :
    MeasurePreserving f Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  calc
    Measure.count (f ⁻¹' s) = Measure.count (f '' (f ⁻¹' s)) :=
      (Measure.count_injective_image hf.injective _).symm
    _ = Measure.count s := by rw [Set.image_preimage_eq s hf.surjective]

private lemma measurePreserving_int_sub_band (z : ℤ) :
    MeasurePreserving (fun n : ℤ => n - z) Measure.count Measure.count := by
  exact measurePreserving_count_of_bijective_band (Equiv.subRight z).bijective

/-- Translation by `z`, acting on counting-measure `Lᵖ(ℤ)`. -/
private noncomputable def bandTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℤ) :
    Lp ℂ p (Measure.count : Measure ℤ) →ₗᵢ[ℂ]
      Lp ℂ p (Measure.count : Measure ℤ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun n : ℤ => n - z) (measurePreserving_int_sub_band z)

private lemma coeFn_bandTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℤ)
    (v : Lp ℂ p (Measure.count : Measure ℤ)) :
    bandTranslateLp p z v =ᵐ[Measure.count] fun n => v (n - z) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_int_sub_band z)

@[simp] private lemma norm_bandTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : ℤ)
    (v : Lp ℂ p (Measure.count : Measure ℤ)) :
    ‖bandTranslateLp p z v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v (measurePreserving_int_sub_band z)

/-- The raw Fourier-kernel convolution operator. Its defining translated-vector
series converges absolutely in operator norm by the Wave 79 summability proof. -/
noncomputable def smoothSawtoothBandOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (Measure.count : Measure ℤ) →L[ℂ]
      Lp ℂ p (Measure.count : Measure ℤ) :=
  ∑' z : ℤ, periodicKernel smoothSawtoothBand z • (bandTranslateLp p z).toContinuousLinearMap

private lemma summable_smoothSawtoothBandOperator_terms (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Summable (fun z : ℤ => periodicKernel smoothSawtoothBand z •
      (bandTranslateLp p z).toContinuousLinearMap) := by
  apply Summable.of_norm_bounded summable_periodicKernel_smoothSawtoothBand.norm
  intro z
  calc
    ‖periodicKernel smoothSawtoothBand z • (bandTranslateLp p z).toContinuousLinearMap‖ =
        ‖periodicKernel smoothSawtoothBand z‖ * ‖(bandTranslateLp p z).toContinuousLinearMap‖ :=
      norm_smul _ _
    _ ≤ ‖periodicKernel smoothSawtoothBand z‖ * 1 :=
      mul_le_mul_of_nonneg_left (LinearIsometry.norm_toContinuousLinearMap_le _)
        (norm_nonneg _)
    _ = ‖periodicKernel smoothSawtoothBand z‖ := mul_one _

private lemma smoothSawtoothBandOperator_apply_series (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp ℂ p (Measure.count : Measure ℤ)) :
    smoothSawtoothBandOperator p v = ∑' z : ℤ, periodicKernel smoothSawtoothBand z •
      bandTranslateLp p z v := by
  exact (ContinuousLinearMap.apply ℂ (Lp ℂ p (Measure.count : Measure ℤ)) v).map_tsum
    (summable_smoothSawtoothBandOperator_terms p)

private lemma coeFn_smoothSawtoothBandOperator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp ℂ p (Measure.count : Measure ℤ)) :
    (smoothSawtoothBandOperator p v : ℤ → ℂ) =ᵐ[Measure.count]
      smoothSawtoothBandConvolution v := by
  rw [smoothSawtoothBandOperator_apply_series]
  have hnorm : Summable (fun z : ℤ => ‖periodicKernel smoothSawtoothBand z •
      bandTranslateLp p z v‖) := by
    apply Summable.of_norm_bounded
      (summable_periodicKernel_smoothSawtoothBand.norm.mul_right ‖v‖)
    intro z
    simp [norm_smul]
  have he : (∑' z : ℤ, ‖periodicKernel smoothSawtoothBand z •
      bandTranslateLp p z v‖ₑ) ≠ (⊤ : ℝ≥0∞) :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hnorm
  have htranslate : ∀ z : ℤ, ∀ᵐ n ∂(Measure.count : Measure ℤ),
      (bandTranslateLp p z v) n = v (n - z) := fun z => coeFn_bandTranslateLp p z v
  have hsmul : ∀ z : ℤ, ∀ᵐ n ∂(Measure.count : Measure ℤ),
      (periodicKernel smoothSawtoothBand z • bandTranslateLp p z v) n =
        periodicKernel smoothSawtoothBand z * (bandTranslateLp p z v) n := fun z => by
    filter_upwards [Lp.coeFn_smul (periodicKernel smoothSawtoothBand z)
      (bandTranslateLp p z v)] with n hn
    simpa only [Pi.smul_apply, smul_eq_mul] using hn
  filter_upwards [Lp.coeFn_tsum he, ae_all_iff.mpr htranslate, ae_all_iff.mpr hsmul]
    with n hsum htrans hmul
  rw [hsum]
  unfold smoothSawtoothBandConvolution
  rw [← (Equiv.subLeft n).tsum_eq
    (fun m => periodicKernel smoothSawtoothBand (n - m) * v m)]
  apply tsum_congr
  intro z
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [hmul z, htrans z]

/-- At every output site the translated-vector series is exactly the literal
integer convolution, not merely an almost-everywhere or weak identification. -/
theorem smoothSawtoothBandOperator_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp ℂ p (Measure.count : Measure ℤ)) (n : ℤ) :
    smoothSawtoothBandOperator p v n = smoothSawtoothBandConvolution v n := by
  exact Measure.ae_count_iff.mp (coeFn_smoothSawtoothBandOperator p v) n

/-- Young's inequality for the actual band operator, with the explicit full
kernel-mass bound `9π/2`, uniformly for every `1 ≤ p ≤ ∞`. -/
theorem norm_smoothSawtoothBandOperator_le (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖smoothSawtoothBandOperator p‖ ≤ 9 * Real.pi / 2 := by
  calc
    ‖smoothSawtoothBandOperator p‖ ≤ ∑' z : ℤ, ‖periodicKernel smoothSawtoothBand z‖ := by
      apply tsum_of_norm_bounded summable_periodicKernel_smoothSawtoothBand.norm.hasSum
      intro z
      calc
        ‖periodicKernel smoothSawtoothBand z • (bandTranslateLp p z).toContinuousLinearMap‖ =
            ‖periodicKernel smoothSawtoothBand z‖ * ‖(bandTranslateLp p z).toContinuousLinearMap‖ :=
          norm_smul _ _
        _ ≤ ‖periodicKernel smoothSawtoothBand z‖ * 1 :=
          mul_le_mul_of_nonneg_left (LinearIsometry.norm_toContinuousLinearMap_le _)
            (norm_nonneg _)
        _ = ‖periodicKernel smoothSawtoothBand z‖ := mul_one _
    _ ≤ 9 * Real.pi / 2 := tsum_norm_periodicKernel_smoothSawtoothBand_le

/-- The same explicit constant at the level of each input vector. -/
theorem norm_smoothSawtoothBandOperator_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp ℂ p (Measure.count : Measure ℤ)) :
    ‖smoothSawtoothBandOperator p v‖ ≤ (9 * Real.pi / 2) * ‖v‖ := by
  exact (smoothSawtoothBandOperator p).le_of_opNorm_le
    (norm_smoothSawtoothBandOperator_le p) v

end

end DiscreteMikhlin

namespace DiscreteMikhlin

noncomputable section

/-- Strong-type formulation of the same raw Young estimate. This applies to
ordinary functions satisfying `MemLp`, including the endpoint `p = ∞`. -/
theorem hasStrongType_smoothSawtoothBandConvolution (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    HasStrongType smoothSawtoothBandConvolution p p Measure.count Measure.count
      (ENNReal.ofReal (9 * Real.pi / 2)) := by
  intro f hf
  let v : Lp ℂ p (Measure.count : Measure ℤ) := hf.toLp f
  have hfn : (v : ℤ → ℂ) =ᵐ[Measure.count] f := MemLp.coeFn_toLp hf
  have hfn' : ∀ n, v n = f n := Measure.ae_count_iff.mp hfn
  have hconv : smoothSawtoothBandConvolution (v : ℤ → ℂ) =
      smoothSawtoothBandConvolution f := by
    funext n
    unfold smoothSawtoothBandConvolution
    apply tsum_congr
    intro m
    rw [hfn' m]
  have hout : (smoothSawtoothBandOperator p v : ℤ → ℂ) =ᵐ[Measure.count]
      smoothSawtoothBandConvolution f := by
    rw [← hconv]
    exact coeFn_smoothSawtoothBandOperator p v
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnorm : ‖smoothSawtoothBandOperator p v‖ ≤ (9 * Real.pi / 2) * ‖v‖ :=
    norm_smoothSawtoothBandOperator_apply_le p v
  have hM : 0 ≤ 9 * Real.pi / 2 := by positivity
  have henorm : ‖smoothSawtoothBandOperator p v‖ₑ ≤
      ENNReal.ofReal (9 * Real.pi / 2) * ‖v‖ₑ := by
    calc
      ‖smoothSawtoothBandOperator p v‖ₑ =
          ENNReal.ofReal ‖smoothSawtoothBandOperator p v‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((9 * Real.pi / 2) * ‖v‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal (9 * Real.pi / 2) * ‖v‖ₑ := by
        rw [ENNReal.ofReal_mul hM, ofReal_norm]
  calc
    eLpNorm (smoothSawtoothBandConvolution f) p Measure.count =
        ‖smoothSawtoothBandOperator p v‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae hout.symm
    _ ≤ ENNReal.ofReal (9 * Real.pi / 2) * ‖v‖ₑ := henorm
    _ = ENNReal.ofReal (9 * Real.pi / 2) * eLpNorm f p Measure.count := by
      rw [Lp.enorm_def, eLpNorm_congr_ae hfn]

end

end DiscreteMikhlin

#check @DiscreteMikhlin.periodicKernel_smoothSawtoothBand_zero
#print axioms DiscreteMikhlin.periodicKernel_smoothSawtoothBand_zero
#check @DiscreteMikhlin.tsum_norm_periodicKernel_smoothSawtoothBand_le
#print axioms DiscreteMikhlin.tsum_norm_periodicKernel_smoothSawtoothBand_le
#check @DiscreteMikhlin.smoothSawtoothBandConvolution
#print axioms DiscreteMikhlin.smoothSawtoothBandConvolution
#check @DiscreteMikhlin.smoothSawtoothBandOperator
#print axioms DiscreteMikhlin.smoothSawtoothBandOperator
#check @DiscreteMikhlin.smoothSawtoothBandOperator_apply
#print axioms DiscreteMikhlin.smoothSawtoothBandOperator_apply
#check @DiscreteMikhlin.norm_smoothSawtoothBandOperator_le
#print axioms DiscreteMikhlin.norm_smoothSawtoothBandOperator_le
#check @DiscreteMikhlin.norm_smoothSawtoothBandOperator_apply_le
#print axioms DiscreteMikhlin.norm_smoothSawtoothBandOperator_apply_le
#check @DiscreteMikhlin.hasStrongType_smoothSawtoothBandConvolution
#print axioms DiscreteMikhlin.hasStrongType_smoothSawtoothBandConvolution
