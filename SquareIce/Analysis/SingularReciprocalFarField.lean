import SquareIce.Analysis.SingularMikhlinL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Far-field `ℓ¹` estimate for centered reciprocal-kernel blocks

This file proves the genuine Hörmander/cancellation step needed in a
Calderón--Zygmund decomposition for the discrete reciprocal kernel.  A finite
block supported within radius `R` of `c` and having zero total coefficient is
first written using the differences `K(n-m)-K(n-c)`.  On the counting-measure
exterior `|n-c| ≥ 2R`, the sum of the norm of its convolution is at most four
times the sum of the norms of its coefficients.  The same estimate is stated
for the actual Fourier realisation `reciprocalOperator`.

A restricted exterior weak-`(1,1)` estimate follows by Markov's inequality.
No Calderón--Zygmund decomposition, global weak-`(1,1)` inequality,
interpolation, or transference theorem is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace DiscreteMikhlin

noncomputable section

/-- The exterior on which every displacement from a block of radius `R`
satisfies the Hörmander restriction.  This is a subtype of `ℤ`, not a real
metric ball and not a finite-support truncation. -/
def reciprocalFarField (c : ℤ) (R : ℕ) : Set ℤ :=
  {n | 2 * R ≤ (n - c).natAbs}

/-- The centered finite convolution.  Its defining sum is finite even when the
coefficient function `a` has no global summability hypothesis. -/
def centeredReciprocalConvolution (s : Finset ℤ) (a : ℤ → ℂ) (c n : ℤ) : ℂ :=
  ∑ m ∈ s, ((reciprocalKernel ((n - c) - (m - c)) : ℂ) -
    (reciprocalKernel (n - c) : ℂ)) * a m

/-- The real nonnegative kernel difference used in the far-field sum. -/
def centeredReciprocalDifference (c n m : ℤ) : ℝ :=
  |reciprocalKernel ((n - c) - (m - c)) - reciprocalKernel (n - c)|

lemma centeredReciprocalDifference_nonneg (c n m : ℤ) :
    0 ≤ centeredReciprocalDifference c n m := abs_nonneg _

lemma centeredReciprocalDifference_eq_hoermanderTail {c n m : ℤ}
    (h : 2 * (m - c).natAbs ≤ (n - c).natAbs) :
    centeredReciprocalDifference c n m = hoermanderTail (m - c) (n - c) := by
  simp [centeredReciprocalDifference, hoermanderTail, h]

lemma reciprocalFarField_hoermander {c n m : ℤ} {R : ℕ}
    (hn : n ∈ reciprocalFarField c R) (hm : (m - c).natAbs ≤ R) :
    2 * (m - c).natAbs ≤ (n - c).natAbs := by
  change 2 * R ≤ (n - c).natAbs at hn
  omega

/-- Zero total coefficient turns the literal convolution into the centered
kernel-difference convolution.  This is the only cancellation identity used;
there is no absolute summability claim about `1/n`. -/
theorem finiteReciprocalConvolution_eq_centered (s : Finset ℤ) (a : ℤ → ℂ)
    (c n : ℤ) (ha : ∑ m ∈ s, a m = 0) :
    finiteReciprocalConvolution s a n = centeredReciprocalConvolution s a c n := by
  classical
  unfold finiteReciprocalConvolution centeredReciprocalConvolution
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have hzero : ∑ m ∈ s, (reciprocalKernel (n - c) : ℂ) * a m = 0 := by
    rw [← Finset.mul_sum, ha, mul_zero]
  rw [hzero, sub_zero]
  apply Finset.sum_congr rfl
  intro m hm
  rw [show n - m = (n - c) - (m - c) by abel]

lemma norm_centeredReciprocalConvolution_le (s : Finset ℤ) (a : ℤ → ℂ)
    (c n : ℤ) :
    ‖centeredReciprocalConvolution s a c n‖ ≤
      ∑ m ∈ s, centeredReciprocalDifference c n m * ‖a m‖ := by
  classical
  calc
    ‖centeredReciprocalConvolution s a c n‖ ≤
        ∑ m ∈ s, ‖((reciprocalKernel ((n - c) - (m - c)) : ℂ) -
          (reciprocalKernel (n - c) : ℂ)) * a m‖ := by
      exact norm_sum_le _ _
    _ = ∑ m ∈ s, centeredReciprocalDifference c n m * ‖a m‖ := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, centeredReciprocalDifference]

/-- Every finite part of the centered far-field `ℓ¹` sum is bounded uniformly.
The subtype makes every output site satisfy the exterior restriction. -/
theorem finset_sum_norm_centeredReciprocalConvolution_farField_le
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ) (R : ℕ)
    (hs : ∀ m ∈ s, (m - c).natAbs ≤ R) (t : Finset (reciprocalFarField c R)) :
    ∑ n ∈ t, ‖centeredReciprocalConvolution s a c (n : ℤ)‖ ≤
      4 * ∑ m ∈ s, ‖a m‖ := by
  classical
  calc
    ∑ n ∈ t, ‖centeredReciprocalConvolution s a c (n : ℤ)‖ ≤
        ∑ n ∈ t, ∑ m ∈ s,
          centeredReciprocalDifference c (n : ℤ) m * ‖a m‖ := by
      exact Finset.sum_le_sum (fun n hn => norm_centeredReciprocalConvolution_le s a c n)
    _ = ∑ m ∈ s, ∑ n ∈ t,
          centeredReciprocalDifference c (n : ℤ) m * ‖a m‖ := Finset.sum_comm
    _ ≤ ∑ m ∈ s, (4 * ‖a m‖) := by
      apply Finset.sum_le_sum
      intro m hm
      let e : reciprocalFarField c R → ℤ := fun n => (n : ℤ) - c
      have he : Function.Injective e := by
        intro x y hxy
        apply Subtype.ext
        dsimp [e] at hxy
        omega
      have hfinite : ∑ n ∈ t, centeredReciprocalDifference c (n : ℤ) m ≤ 4 := by
        calc
          ∑ n ∈ t, centeredReciprocalDifference c (n : ℤ) m =
              ∑ n ∈ t, hoermanderTail (m - c) ((n : ℤ) - c) := by
            apply Finset.sum_congr rfl
            intro n hn
            exact centeredReciprocalDifference_eq_hoermanderTail
              (reciprocalFarField_hoermander n.property (hs m hm))
          _ = ∑ r ∈ t.image e, hoermanderTail (m - c) r := by
            symm
            apply Finset.sum_image
            intro x hx y hy hxy
            exact he hxy
          _ ≤ ∑' r : ℤ, hoermanderTail (m - c) r := by
            exact (summable_hoermanderTail (m - c)).sum_le_tsum _
              (fun r hr => hoermanderTail_nonneg (m - c) r)
          _ ≤ 4 := tsum_hoermanderTail_le (m - c)
      calc
        ∑ n ∈ t, centeredReciprocalDifference c (n : ℤ) m * ‖a m‖ =
            (∑ n ∈ t, centeredReciprocalDifference c (n : ℤ) m) * ‖a m‖ := by
          rw [Finset.sum_mul]
        _ ≤ 4 * ‖a m‖ := mul_le_mul_of_nonneg_right hfinite (norm_nonneg _)
    _ = 4 * ∑ m ∈ s, ‖a m‖ := by rw [Finset.mul_sum]

/-- In particular the complete nonnegative far-field sequence is summable. -/
theorem summable_norm_centeredReciprocalConvolution_farField
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ) (R : ℕ)
    (hs : ∀ m ∈ s, (m - c).natAbs ≤ R) :
    Summable (fun n : reciprocalFarField c R =>
      ‖centeredReciprocalConvolution s a c (n : ℤ)‖) := by
  apply summable_of_sum_le (fun n => norm_nonneg _)
  exact finset_sum_norm_centeredReciprocalConvolution_farField_le s a c R hs

/-- **Centered-block Hörmander far-field estimate, with constant `4`.** -/
theorem tsum_norm_centeredReciprocalConvolution_farField_le
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ) (R : ℕ)
    (hs : ∀ m ∈ s, (m - c).natAbs ≤ R) :
    (∑' n : reciprocalFarField c R,
      ‖centeredReciprocalConvolution s a c (n : ℤ)‖) ≤
      4 * ∑ m ∈ s, ‖a m‖ := by
  apply tsum_le_of_sum_le' (by positivity)
  exact finset_sum_norm_centeredReciprocalConvolution_farField_le s a c R hs

/-- The literal, uncentered reciprocal convolution has the same exterior
estimate whenever the finite block has total coefficient zero. -/
theorem tsum_norm_finiteReciprocalConvolution_farField_le
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ) (R : ℕ)
    (hs : ∀ m ∈ s, (m - c).natAbs ≤ R) (ha : ∑ m ∈ s, a m = 0) :
    (∑' n : reciprocalFarField c R,
      ‖finiteReciprocalConvolution s a (n : ℤ)‖) ≤
      4 * ∑ m ∈ s, ‖a m‖ := by
  simp_rw [finiteReciprocalConvolution_eq_centered s a c _ ha]
  exact tsum_norm_centeredReciprocalConvolution_farField_le s a c R hs

/-- Summability for the literal (uncentered) finite convolution on the
exterior. -/
theorem summable_norm_finiteReciprocalConvolution_farField
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ) (R : ℕ)
    (hs : ∀ m ∈ s, (m - c).natAbs ≤ R) (ha : ∑ m ∈ s, a m = 0) :
    Summable (fun n : reciprocalFarField c R =>
      ‖finiteReciprocalConvolution s a (n : ℤ)‖) := by
  apply Summable.congr
    (summable_norm_centeredReciprocalConvolution_farField s a c R hs)
  intro n
  rw [finiteReciprocalConvolution_eq_centered s a c (n : ℤ) ha]

/-- The estimate applies to the actual Fourier-defined operator, not to a
stand-in convolution. -/
theorem tsum_norm_reciprocalOperator_farField_le
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ) (R : ℕ)
    (hs : ∀ m ∈ s, (m - c).natAbs ≤ R) (ha : ∑ m ∈ s, a m = 0) :
    (∑' n : reciprocalFarField c R,
      ‖reciprocalOperator (finiteSupportVector s a) (n : ℤ)‖) ≤
      4 * ∑ m ∈ s, ‖a m‖ := by
  simp_rw [reciprocalOperator_finiteSupportVector]
  exact tsum_norm_finiteReciprocalConvolution_farField_le s a c R hs ha

/-- Counting-measure formulation of the same genuine operator estimate on the
exterior.  `ofReal_tsum_of_nonneg` uses the summability proved above, so this
is not an assertion based on the default value of a divergent real `tsum`. -/
theorem lintegral_count_reciprocalOperator_farField_le
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ) (R : ℕ)
    (hs : ∀ m ∈ s, (m - c).natAbs ≤ R) (ha : ∑ m ∈ s, a m = 0) :
    (∫⁻ n : reciprocalFarField c R,
      ENNReal.ofReal ‖reciprocalOperator (finiteSupportVector s a) (n : ℤ)‖
        ∂Measure.count) ≤ ENNReal.ofReal (4 * ∑ m ∈ s, ‖a m‖) := by
  have hsum : Summable (fun n : reciprocalFarField c R =>
      ‖reciprocalOperator (finiteSupportVector s a) (n : ℤ)‖) := by
    apply Summable.congr (summable_norm_finiteReciprocalConvolution_farField s a c R hs ha)
    intro n
    rw [reciprocalOperator_finiteSupportVector]
  rw [MeasureTheory.lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _) hsum]
  exact ENNReal.ofReal_le_ofReal (tsum_norm_reciprocalOperator_farField_le s a c R hs ha)

/-- **Restricted weak-`(1,1)` exterior estimate for one centered block.**
Markov's inequality converts the counting-measure `ℓ¹` bound to a level-set
count.  This statement is deliberately restricted to the doubled-radius
exterior and to one zero-mean block; it is not the global CZ theorem. -/
theorem measure_count_reciprocalOperator_farField_levelSet_le
    (s : Finset ℤ) (a : ℤ → ℂ) (c : ℤ) (R : ℕ)
    (hs : ∀ m ∈ s, (m - c).natAbs ≤ R) (ha : ∑ m ∈ s, a m = 0)
    (lam : ℝ≥0∞) (hlam : lam ≠ 0) (hlamtop : lam ≠ ∞) :
    Measure.count {n : reciprocalFarField c R |
        lam ≤ ENNReal.ofReal
          ‖reciprocalOperator (finiteSupportVector s a) (n : ℤ)‖} ≤
      ENNReal.ofReal (4 * ∑ m ∈ s, ‖a m‖) / lam := by
  calc
    Measure.count {n : reciprocalFarField c R |
        lam ≤ ENNReal.ofReal
          ‖reciprocalOperator (finiteSupportVector s a) (n : ℤ)‖} ≤
        (∫⁻ n : reciprocalFarField c R,
          ENNReal.ofReal ‖reciprocalOperator (finiteSupportVector s a) (n : ℤ)‖
            ∂Measure.count) / lam := by
      exact MeasureTheory.meas_ge_le_lintegral_div
        (measurable_of_countable _).aemeasurable hlam hlamtop
    _ ≤ ENNReal.ofReal (4 * ∑ m ∈ s, ‖a m‖) / lam := by
      gcongr
      exact lintegral_count_reciprocalOperator_farField_le s a c R hs ha

#print axioms DiscreteMikhlin.finiteReciprocalConvolution_eq_centered
#print axioms DiscreteMikhlin.finset_sum_norm_centeredReciprocalConvolution_farField_le
#print axioms DiscreteMikhlin.summable_norm_finiteReciprocalConvolution_farField
#print axioms DiscreteMikhlin.tsum_norm_finiteReciprocalConvolution_farField_le
#print axioms DiscreteMikhlin.tsum_norm_reciprocalOperator_farField_le
#print axioms DiscreteMikhlin.lintegral_count_reciprocalOperator_farField_le
#print axioms DiscreteMikhlin.measure_count_reciprocalOperator_farField_levelSet_le

end

end DiscreteMikhlin
