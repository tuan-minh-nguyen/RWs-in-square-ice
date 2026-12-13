import SquareIce.Analysis.Multipliers.FirstFamilyFullRangeLp
import SquareIce.InfiniteVolume.MassiveStreamGradientCoefficients

/-!
# Full finite-exponent strong bounds for the raw `b₂A₁` convolution

The literal period-one symbol satisfies `b₂A₁(x,y) = -b₁A₂(y,x)`.  We prove
that the same negative coordinate swap relates the actual Fourier kernels,
then reindex the raw convolution on `TwoIndex`.  Coordinate exchange is an
involutive counting-measure isometry, so every strong `(p,p)` estimate for the
literal `b₁A₂` convolution transports to `b₂A₁` with exactly the same constant.

These are raw counting-measure theorems.  They do not assert transference to a
stationary action and do not complete the vector statement `eq:mul1`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

/-- Exchange the two integer Fourier/space coordinates. -/
def twoIndexSwap (n : TwoIndex) : TwoIndex := ![n 1, n 0]

@[simp] lemma twoIndexSwap_zero (n : TwoIndex) : twoIndexSwap n 0 = n 1 := rfl
@[simp] lemma twoIndexSwap_one (n : TwoIndex) : twoIndexSwap n 1 = n 0 := rfl

@[simp] lemma twoIndexSwap_twoIndexSwap (n : TwoIndex) :
    twoIndexSwap (twoIndexSwap n) = n := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma twoIndexSwap_sub (n m : TwoIndex) :
    twoIndexSwap (n - m) = twoIndexSwap n - twoIndexSwap m := by
  funext i
  fin_cases i <;> rfl

/-- Coordinate exchange as an involutive equivalence of `TwoIndex`. -/
def twoIndexSwapEquiv : TwoIndex ≃ TwoIndex where
  toFun := twoIndexSwap
  invFun := twoIndexSwap
  left_inv := twoIndexSwap_twoIndexSwap
  right_inv := twoIndexSwap_twoIndexSwap

@[simp] lemma twoIndexSwapEquiv_apply (n : TwoIndex) :
    twoIndexSwapEquiv n = twoIndexSwap n := rfl

/-- Coordinate exchange preserves counting measure on `TwoIndex`. -/
lemma measurePreserving_twoIndexSwap_count :
    MeasurePreserving twoIndexSwap Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  calc
    Measure.count (twoIndexSwap ⁻¹' s) =
        Measure.count (twoIndexSwap '' (twoIndexSwap ⁻¹' s)) :=
      (Measure.count_injective_image twoIndexSwapEquiv.injective _).symm
    _ = Measure.count s := by
      congr 1
      exact Set.image_preimage_eq s
        (fun n => ⟨twoIndexSwap n, twoIndexSwap_twoIndexSwap n⟩)

/-- Coordinate exchange preserves every counting-measure `eLpNorm`. -/
lemma eLpNorm_comp_twoIndexSwap (f : TwoIndex → ℂ) (p : ℝ≥0∞) :
    eLpNorm (f ∘ twoIndexSwap) p Measure.count = eLpNorm f p Measure.count :=
  eLpNorm_comp_measurePreserving (measurable_of_countable f).aestronglyMeasurable
    measurePreserving_twoIndexSwap_count

/-- The swapped input belongs to the same counting-measure `Lᵖ` class. -/
lemma memLp_comp_twoIndexSwap {f : TwoIndex → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p Measure.count) : MemLp (f ∘ twoIndexSwap) p Measure.count :=
  hf.comp_measurePreserving measurePreserving_twoIndexSwap_count

/-- Fubini, in the exact `periodicKernel2` sign convention, gives the Fourier
coefficient law under exchange of the two space and frequency coordinates. -/
lemma periodicKernel2_swap_coordinates {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    periodicKernel2 m n =
      periodicKernel2 (fun x y => m y x) (twoIndexSwap n) := by
  rw [periodicKernel2_eq_swapped hm n]
  unfold periodicKernel2
  apply intervalIntegral.integral_congr
  intro x _
  rfl

lemma periodicKernel2_swapped_eq {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    periodicKernel2 (fun x y => m y x) n =
      periodicKernel2 m (twoIndexSwap n) := by
  simpa only [twoIndexSwap_twoIndexSwap] using
    (periodicKernel2_swap_coordinates hm (twoIndexSwap n)).symm

/-- The literal raw `b₂A₁` Fourier kernel is the negative coordinate swap of
`massiveB1A2Kernel`; the denominator needs no symmetry hypothesis beyond the
already checked literal symbol identity. -/
theorem periodicB2A1Kernel_eq_neg_swap_b1A2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    periodicB2A1Kernel μ k = -massiveB1A2Kernel μ (twoIndexSwap k) := by
  rw [periodicB2A1Kernel_eq_periodicKernel2 hμ,
    massiveB1A2Kernel_eq_periodicKernel2 hμ]
  rw [show periodicB2A1 μ = (fun x y => -periodicB1A2 μ y x) from
    funext fun x => funext fun y => periodicB2A1_eq_neg_swap μ x y]
  rw [periodicKernel2_neg]
  exact congrArg Neg.neg
    (periodicKernel2_swapped_eq (contDiff_periodicB1A2 hμ).continuous k)

/-- The raw coefficient above is exactly the `reflectedB2A1` coefficient used
by `MassiveStreamGradientCoefficients`, reindexed on `TwoIndex` and with its
literal reflection. -/
theorem reflectedB2A1_eq_raw_reindexed {μ : ℝ} (hμ : 0 < μ)
    (z : InfiniteVolume.Lattice) :
    InfiniteVolume.PhaseAugmented.StreamResolvent.reflectedB2A1 μ z =
      periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm (-z)) := by
  change periodicKernel2 (periodicB2A1 μ) ((finTwoArrowEquiv ℤ).symm (-z)) = _
  exact (periodicB2A1Kernel_eq_periodicKernel2 hμ _).symm

/-- Exact raw-convolution transport.  The displacement remains `n-m`; the
infinite sum is reindexed by the coordinate equivalence, without a finite
support or summability assumption on `f`. -/
theorem kernelConvolution_periodicB2A1_eq_neg_swap {μ : ℝ} (hμ : 0 < μ)
    (f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (periodicB2A1Kernel μ) f n =
      -kernelConvolution (massiveB1A2Kernel μ) (f ∘ twoIndexSwap)
        (twoIndexSwap n) := by
  unfold kernelConvolution
  rw [← tsum_neg]
  simp_rw [periodicB2A1Kernel_eq_neg_swap_b1A2 hμ, neg_mul]
  simpa only [twoIndexSwapEquiv_apply, Function.comp_apply, twoIndexSwap_sub,
    twoIndexSwap_twoIndexSwap] using
    twoIndexSwapEquiv.tsum_eq (fun m =>
      -(massiveB1A2Kernel μ (twoIndexSwap n - m) * f (twoIndexSwap m)))

/-- Transport any raw strong `(p,p)` bound from literal `b₁A₂` to literal
`b₂A₁`, with the same exponent, measures, and constant. -/
theorem hasStrongType_kernelConvolution_periodicB2A1_of_b1A2
    {μ : ℝ} (hμ : 0 < μ) {p C : ℝ≥0∞}
    (hstrong : HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count C) :
    HasStrongType (kernelConvolution (periodicB2A1Kernel μ)) p p
      Measure.count Measure.count C := by
  intro f hf
  have hfSwap : MemLp (f ∘ twoIndexSwap) p Measure.count :=
    memLp_comp_twoIndexSwap hf
  have h := hstrong (f ∘ twoIndexSwap) hfSwap
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hconv : kernelConvolution (periodicB2A1Kernel μ) f =
      -(kernelConvolution (massiveB1A2Kernel μ) (f ∘ twoIndexSwap) ∘
        twoIndexSwap) := by
    funext n
    exact kernelConvolution_periodicB2A1_eq_neg_swap hμ f n
  rw [hconv, eLpNorm_neg]
  calc
    eLpNorm (kernelConvolution (massiveB1A2Kernel μ) (f ∘ twoIndexSwap) ∘
        twoIndexSwap) p Measure.count =
        eLpNorm (kernelConvolution (massiveB1A2Kernel μ) (f ∘ twoIndexSwap)) p
          Measure.count :=
      eLpNorm_comp_measurePreserving h.1 measurePreserving_twoIndexSwap_count
    _ ≤ C * eLpNorm (f ∘ twoIndexSwap) p Measure.count := h.2
    _ = C * eLpNorm f p Measure.count := by rw [eLpNorm_comp_twoIndexSwap]

/-- Actual primal `b₂A₁` bound for every exponent strictly between one and
 two, with the unmodified `b₁A₂` interpolation constant. -/
theorem hasStrongType_kernelConvolution_periodicB2A1_actual_lt_two
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution (periodicB2A1Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p b1A2RawWeakConstantNN 2 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_periodicB2A1_of_b1A2 hμ
    (hasStrongType_kernelConvolution_massiveB1A2_actual_lt_two hμ hp)

/-- Actual mass-uniform strong `(2,2)` bound for literal `b₂A₁`. -/
theorem hasStrongType_two_kernelConvolution_periodicB2A1 {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicB2A1Kernel μ)) 2 2
      Measure.count Measure.count 2 :=
  hasStrongType_kernelConvolution_periodicB2A1_of_b1A2 hμ
    (hasStrongType_two_kernelConvolution_massiveB1A2 hμ)

/-- Actual `b₂A₁` bound for every finite exponent strictly above two, with the
unmodified adjoint interpolation constant at `ENNReal.conjExponent p`. -/
theorem hasStrongType_kernelConvolution_periodicB2A1_actual_two_lt
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (periodicB2A1Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
        b1A2RawWeakConstantNN 2 1
        (interpolationParameterOneTwo (ENNReal.conjExponent p)) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_periodicB2A1_of_b1A2 hμ
    (hasStrongType_kernelConvolution_massiveB1A2_actual_two_lt hμ hp hpTop)

/-- The full finite range for the literal raw `b₂A₁` convolution, using one
finite NNReal constant separately at each exponent. -/
theorem exists_hasStrongType_kernelConvolution_periodicB2A1_actual_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    ∃ C : ℝ≥0, HasStrongType (kernelConvolution (periodicB2A1Kernel μ)) p p
      Measure.count Measure.count (C : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ :=
    exists_hasStrongType_kernelConvolution_massiveB1A2_actual_all_finite hμ hp hpTop
  exact ⟨C, hasStrongType_kernelConvolution_periodicB2A1_of_b1A2 hμ hC⟩

end
end SquareIce.MassiveMultiplier
