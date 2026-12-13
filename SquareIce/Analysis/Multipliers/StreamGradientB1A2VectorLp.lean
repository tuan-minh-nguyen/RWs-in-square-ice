import SquareIce.InfiniteVolume.MassiveSourceFaceL2
import SquareIce.Analysis.Multipliers.FirstFamilyFullRangeLp

/-!
# Raw strong `Lᵖ` bounds for the two `b₁A₂` rows of `D u₂`

The gradient kernel uses reflected and translated coefficients, whereas the
first-family multiplier theorem is stated for the unreflected raw kernel on
`TwoIndex`.  This file transports the estimate through those literal changes
of variable and then through `finTwoArrowEquiv`.  The final estimates concern
raw convolution on `Lattice` with counting measure.  They do **not** assert
transference to `PhaseAugmented.StationaryModel` and say nothing about the
`b₂A₂` rows.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier.StreamGradientAssembly

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier

noncomputable section

/-- Counting measure is preserved by every measurable bijection of countable
spaces.  This includes negation, involutive translations and the canonical
`TwoIndex ≃ Lattice` equivalence. -/
lemma measurePreserving_count_of_bijective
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

/-- Plain spatial reflection (no conjugation) on `TwoIndex`. -/
def rawReflection (f : TwoIndex → ℂ) : TwoIndex → ℂ := fun n => f (-n)

lemma measurePreserving_rawReflection :
    MeasurePreserving (fun n : TwoIndex => -n) Measure.count Measure.count :=
  measurePreserving_count_of_bijective (Equiv.neg TwoIndex).bijective

lemma eLpNorm_rawReflection (f : TwoIndex → ℂ) (p : ℝ≥0∞) :
    eLpNorm (rawReflection f) p Measure.count = eLpNorm f p Measure.count := by
  exact eLpNorm_comp_measurePreserving
    (measurable_of_countable f).aestronglyMeasurable measurePreserving_rawReflection

lemma memLp_rawReflection {f : TwoIndex → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p Measure.count) : MemLp (rawReflection f) p Measure.count := by
  exact hf.comp_measurePreserving measurePreserving_rawReflection

/-- Reversing the kernel reflects the output and reflects the input.  The
raw orientation `K (n-m)` is preserved on the right. -/
lemma kernelConvolution_reflect (K f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (fun k => K (-k)) f n =
      kernelConvolution K (rawReflection f) (-n) := by
  unfold kernelConvolution rawReflection
  simpa only [Equiv.neg_apply, neg_neg, neg_add, sub_eq_add_neg] using
    ((Equiv.neg TwoIndex).tsum_eq
      (fun m => K (-(n - m)) * f m)).symm

/-- Translating an already reflected kernel translates the convolution output. -/
lemma kernelConvolution_translated_reflect (K f : TwoIndex → ℂ)
    (a n : TwoIndex) :
    kernelConvolution (fun k => K (-(k - a))) f n =
      kernelConvolution (fun k => K (-k)) f (n - a) := by
  unfold kernelConvolution
  apply tsum_congr
  intro m
  congr 2
  abel

/-- The scaled reflected/translated raw convolution with its orientation kept
literal in the statement. -/
def scaledReflectedConvolution (C : ℂ) (a : TwoIndex) (K : TwoIndex → ℂ)
    (f : TwoIndex → ℂ) : TwoIndex → ℂ := fun n =>
  C * kernelConvolution (fun k => K (-(k - a))) f n

/-- An arbitrary-input strong raw convolution estimate is inherited by every
scalar multiple, reflection and translated reflection, with the exact constant
`‖C‖ₑ * c`.  No summability bound or finite-support restriction is used. -/
theorem hasStrongType_scaledReflectedConvolution
    {p c : ℝ≥0∞} {K : TwoIndex → ℂ}
    (hK : HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count c)
    (C : ℂ) (a : TwoIndex) :
    HasStrongType (scaledReflectedConvolution C a K) p p
      Measure.count Measure.count (‖C‖ₑ * c) := by
  let τ : TwoIndex → TwoIndex := fun n => -(n - a)
  have hτinv : Function.Involutive τ := by
    intro n
    dsimp [τ]
    abel
  have hτ : MeasurePreserving τ Measure.count Measure.count :=
    measurePreserving_count_of_bijective hτinv.bijective
  intro f hf
  have hout := hK (rawReflection f) (memLp_rawReflection hf)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hfun : scaledReflectedConvolution C a K f =
      C • ((kernelConvolution K (rawReflection f)) ∘ τ) := by
    funext n
    rw [scaledReflectedConvolution, kernelConvolution_translated_reflect,
      kernelConvolution_reflect]
    rfl
  rw [hfun, eLpNorm_const_smul]
  calc
    ‖C‖ₑ * eLpNorm ((kernelConvolution K (rawReflection f)) ∘ τ) p Measure.count =
        ‖C‖ₑ * eLpNorm (kernelConvolution K (rawReflection f)) p Measure.count := by
      rw [eLpNorm_comp_measurePreserving
        (measurable_of_countable _).aestronglyMeasurable hτ]
    _ ≤ ‖C‖ₑ * (c * eLpNorm (rawReflection f) p Measure.count) :=
      mul_le_mul_of_nonneg_left hout.2 (by simp)
    _ = (‖C‖ₑ * c) * eLpNorm f p Measure.count := by
      rw [eLpNorm_rawReflection, mul_assoc]

/-- Raw convolution on the literal square lattice, with the same displacement
convention as `kernelConvolution`. -/
def latticeKernelConvolution (K f : Lattice → ℂ) (n : Lattice) : ℂ :=
  ∑' m, K (n - m) * f m

lemma measurePreserving_finTwoArrowEquiv :
    MeasurePreserving (finTwoArrowEquiv ℤ) Measure.count Measure.count :=
  measurePreserving_count_of_bijective (finTwoArrowEquiv ℤ).bijective

/-- Reindexing raw convolution by `finTwoArrowEquiv` changes neither its input
nor its `n-m` coefficient orientation. -/
lemma latticeKernelConvolution_reindex (K f : Lattice → ℂ) (n : TwoIndex) :
    latticeKernelConvolution K f (finTwoArrowEquiv ℤ n) =
      kernelConvolution (fun k => K (finTwoArrowEquiv ℤ k))
        (f ∘ finTwoArrowEquiv ℤ) n := by
  unfold latticeKernelConvolution kernelConvolution
  symm
  exact (finTwoArrowEquiv ℤ).tsum_eq
    (fun z => K (finTwoArrowEquiv ℤ n - z) * f z)

/-- Multiplying a raw kernel by a fixed scalar multiplies its convolution. -/
lemma kernelConvolution_const_mul (C : ℂ) (K f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (fun k => C * K k) f n = C * kernelConvolution K f n := by
  unfold kernelConvolution
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  ring

/-- Row zero of the literal second-corrector gradient is a negative scaled,
translated reflection of the actual raw `b₁A₂` lattice kernel. -/
lemma streamGradientKernelTwo_zero_eq_raw {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    streamGradientKernelTwo μ 0 z = -(SquareIce.Stream.faceScale : ℂ) *
      massiveB1A2LatticeKernel μ (-(z - step 0)) := by
  change -(SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0) (reflectedB1A2 μ) z = _
  rw [reflectedB1A2_eq_reflect_massiveB1A2LatticeKernel hμ]
  rfl

/-- Row two is the corresponding positive scaled translate by `step 0+step 1`. -/
lemma streamGradientKernelTwo_two_eq_raw {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    streamGradientKernelTwo μ 2 z = (SquareIce.Stream.faceScale : ℂ) *
      massiveB1A2LatticeKernel μ (-(z - (step 0 + step 1))) := by
  change (SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0 + step 1) (reflectedB1A2 μ) z = _
  rw [reflectedB1A2_eq_reflect_massiveB1A2LatticeKernel hμ]
  rfl

/-- Transfer a scaled reflected/translated `TwoIndex` estimate to literal raw
lattice convolution whenever the pointwise kernel identity is supplied. -/
theorem hasStrongType_latticeKernelConvolution_of_reindex
    {p c : ℝ≥0∞} {K₀ : TwoIndex → ℂ} (C : ℂ) (a : TwoIndex) (K : Lattice → ℂ)
    (hraw : HasStrongType (kernelConvolution K₀) p p
      Measure.count Measure.count c)
    (hrow : ∀ n, K (finTwoArrowEquiv ℤ n) = C * K₀ (-(n - a))) :
    HasStrongType (latticeKernelConvolution K) p p
      Measure.count Measure.count (‖C‖ₑ * c) := by
  have hconv (f : Lattice → ℂ) (n : TwoIndex) :
      latticeKernelConvolution K f (finTwoArrowEquiv ℤ n) =
        scaledReflectedConvolution C a K₀ (f ∘ finTwoArrowEquiv ℤ) n := by
    rw [latticeKernelConvolution_reindex]
    unfold scaledReflectedConvolution
    rw [← kernelConvolution_const_mul]
    unfold kernelConvolution
    apply tsum_congr
    intro m
    change K (finTwoArrowEquiv ℤ (n - m)) * f (finTwoArrowEquiv ℤ m) =
      (C * K₀ (-((n - m) - a))) * f (finTwoArrowEquiv ℤ m)
    rw [hrow]
  intro f hf
  have hg : MemLp (f ∘ finTwoArrowEquiv ℤ) p Measure.count :=
    hf.comp_measurePreserving measurePreserving_finTwoArrowEquiv
  have hout := (hasStrongType_scaledReflectedConvolution hraw C a)
    (f ∘ finTwoArrowEquiv ℤ) hg
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  calc
    eLpNorm (latticeKernelConvolution K f) p Measure.count =
        eLpNorm ((latticeKernelConvolution K f) ∘ finTwoArrowEquiv ℤ)
          p Measure.count := by
      symm
      exact eLpNorm_comp_measurePreserving
        (measurable_of_countable _).aestronglyMeasurable
        measurePreserving_finTwoArrowEquiv
    _ = eLpNorm (scaledReflectedConvolution C a K₀
          (f ∘ finTwoArrowEquiv ℤ)) p Measure.count := by
      congr 1
      funext n
      exact hconv f n
    _ ≤ (‖C‖ₑ * c) * eLpNorm (f ∘ finTwoArrowEquiv ℤ) p Measure.count := hout.2
    _ = (‖C‖ₑ * c) * eLpNorm f p Measure.count := by
      rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
        measurePreserving_finTwoArrowEquiv]

/-- The two `TwoIndex` displacement vectors used by the `b₁A₂` rows. -/
def rawStepZero : TwoIndex := ![1, 0]
def rawStepZeroOne : TwoIndex := ![1, 1]

lemma neg_sub_stepZero_reindex (n : TwoIndex) :
    -(finTwoArrowEquiv ℤ n - step 0) =
      finTwoArrowEquiv ℤ (-(n - rawStepZero)) := by
  apply Prod.ext <;>
    simp [step, rawStepZero, finTwoArrowEquiv, piFinTwoEquiv,
      Matrix.vecHead, Matrix.vecTail]

lemma neg_sub_stepZeroOne_reindex (n : TwoIndex) :
    -(finTwoArrowEquiv ℤ n - (step 0 + step 1)) =
      finTwoArrowEquiv ℤ (-(n - rawStepZeroOne)) := by
  apply Prod.ext <;>
    simp [step, rawStepZeroOne, finTwoArrowEquiv, piFinTwoEquiv,
      Matrix.vecHead, Matrix.vecTail]

lemma streamGradientKernelTwo_zero_reindex {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    streamGradientKernelTwo μ 0 (finTwoArrowEquiv ℤ n) =
      -(SquareIce.Stream.faceScale : ℂ) * massiveB1A2Kernel μ (-(n - rawStepZero)) := by
  rw [streamGradientKernelTwo_zero_eq_raw hμ, neg_sub_stepZero_reindex]
  unfold massiveB1A2LatticeKernel
  rw [Equiv.symm_apply_apply]

lemma streamGradientKernelTwo_two_reindex {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    streamGradientKernelTwo μ 2 (finTwoArrowEquiv ℤ n) =
      (SquareIce.Stream.faceScale : ℂ) * massiveB1A2Kernel μ (-(n - rawStepZeroOne)) := by
  rw [streamGradientKernelTwo_two_eq_raw hμ, neg_sub_stepZeroOne_reindex]
  unfold massiveB1A2LatticeKernel
  rw [Equiv.symm_apply_apply]

/-- For every finite `1 < p < ∞`, literal row zero of `D u₂` has a genuine
strong raw `(p,p)` bound.  Its constant is the raw first-family constant times
`faceScale`; it has no `μ` denominator. -/
theorem exists_hasStrongType_streamGradientKernelTwo_zero_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    ∃ C : ℝ≥0, HasStrongType
      (latticeKernelConvolution (streamGradientKernelTwo μ 0)) p p
      Measure.count Measure.count ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ * C : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ :=
    exists_hasStrongType_kernelConvolution_massiveB1A2_actual_all_finite hμ hp hpTop
  refine ⟨C, ?_⟩
  simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
    hasStrongType_latticeKernelConvolution_of_reindex
      (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero (streamGradientKernelTwo μ 0)
      hC (streamGradientKernelTwo_zero_reindex hμ)

/-- The same full finite range for literal row two, with the positive sign and
`(1,1)` displacement. -/
theorem exists_hasStrongType_streamGradientKernelTwo_two_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    ∃ C : ℝ≥0, HasStrongType
      (latticeKernelConvolution (streamGradientKernelTwo μ 2)) p p
      Measure.count Measure.count ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ * C : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ :=
    exists_hasStrongType_kernelConvolution_massiveB1A2_actual_all_finite hμ hp hpTop
  refine ⟨C, ?_⟩
  simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
    hasStrongType_latticeKernelConvolution_of_reindex
      (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne (streamGradientKernelTwo μ 2)
      hC (streamGradientKernelTwo_two_reindex hμ)

/-- A single finite raw `b₁A₂` constant controls both available gradient rows.
The sum of their counting-measure `Lᵖ` seminorms has the exact budget
`2 * faceScale * C`; this is the finite-sum step needed for a vector assembly. -/
theorem streamGradientKernelTwo_b1A2_rows_strong_budget
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lattice → ℂ, MemLp f p Measure.count →
      eLpNorm (latticeKernelConvolution (streamGradientKernelTwo μ 0) f)
          p Measure.count +
        eLpNorm (latticeKernelConvolution (streamGradientKernelTwo μ 2) f)
          p Measure.count ≤
        ((2 * ‖(SquareIce.Stream.faceScale : ℂ)‖₊ * C : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count := by
  obtain ⟨C, hC⟩ :=
    exists_hasStrongType_kernelConvolution_massiveB1A2_actual_all_finite hμ hp hpTop
  have hzero : HasStrongType
      (latticeKernelConvolution (streamGradientKernelTwo μ 0)) p p
      Measure.count Measure.count ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ * C : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
      hasStrongType_latticeKernelConvolution_of_reindex
        (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero (streamGradientKernelTwo μ 0)
        hC (streamGradientKernelTwo_zero_reindex hμ)
  have htwo : HasStrongType
      (latticeKernelConvolution (streamGradientKernelTwo μ 2)) p p
      Measure.count Measure.count ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ * C : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
      hasStrongType_latticeKernelConvolution_of_reindex
        (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne (streamGradientKernelTwo μ 2)
        hC (streamGradientKernelTwo_two_reindex hμ)
  refine ⟨C, fun f hf => ?_⟩
  calc
    eLpNorm (latticeKernelConvolution (streamGradientKernelTwo μ 0) f) p Measure.count +
        eLpNorm (latticeKernelConvolution (streamGradientKernelTwo μ 2) f) p Measure.count ≤
      ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ * C : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count +
        ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ * C : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count := add_le_add (hzero f hf).2 (htwo f hf).2
    _ = ((2 * ‖(SquareIce.Stream.faceScale : ℂ)‖₊ * C : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count := by
      simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, nnnorm_neg]
      ring

/-- The already proved raw `b₁A₂` strong constant, displayed as a function of
`p` alone.  This packages the three branches of `FirstFamilyFullRangeLp` without
using an existential witness that could conceal dependence on `μ`. -/
noncomputable def b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ≥0 :=
  if p < 2 then
    C_realInterpolation 1 2 1 2 p b1A2RawWeakConstantNN 2 1
      (interpolationParameterOneTwo p)
  else if p = 2 then 2
  else
    C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p) b1A2RawWeakConstantNN 2 1
      (interpolationParameterOneTwo (ENNReal.conjExponent p))

/-- The explicit constant above really is strong for every positive mass,
including the middle branch `p = 2`. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count (b1A2RawStrongConstant p : ℝ≥0∞) := by
  by_cases hp2 : p < 2
  · rw [b1A2RawStrongConstant, if_pos hp2]
    exact hasStrongType_kernelConvolution_massiveB1A2_actual_lt_two hμ ⟨hp, hp2⟩
  by_cases hpEq : p = 2
  · subst p
    simpa [b1A2RawStrongConstant] using hasStrongType_two_kernelConvolution_massiveB1A2 hμ
  · have hp2gt : 2 < p := lt_of_le_of_ne (le_of_not_gt hp2) (Ne.symm hpEq)
    rw [b1A2RawStrongConstant, if_neg hp2, if_neg hpEq]
    exact hasStrongType_kernelConvolution_massiveB1A2_actual_two_lt hμ hp2gt hpTop

/-- Explicit mass-independent strong bound for the literal row-zero kernel. -/
theorem hasStrongType_streamGradientKernelTwo_zero_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (latticeKernelConvolution (streamGradientKernelTwo μ 0)) p p
      Measure.count Measure.count
      ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
    hasStrongType_latticeKernelConvolution_of_reindex
      (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero (streamGradientKernelTwo μ 0)
      (hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant hμ hp hpTop)
      (streamGradientKernelTwo_zero_reindex hμ)

/-- Explicit mass-independent strong bound for the literal row-two kernel. -/
theorem hasStrongType_streamGradientKernelTwo_two_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (latticeKernelConvolution (streamGradientKernelTwo μ 2)) p p
      Measure.count Measure.count
      ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
    hasStrongType_latticeKernelConvolution_of_reindex
      (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne (streamGradientKernelTwo μ 2)
      (hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant hμ hp hpTop)
      (streamGradientKernelTwo_two_reindex hμ)

/-- The two-row strong budget with the constant fully explicit in `p`; all
positive masses use the same number at fixed `p`. -/
theorem streamGradientKernelTwo_b1A2_rows_strong_budget_explicit
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞)
    (f : Lattice → ℂ) (hf : MemLp f p Measure.count) :
    eLpNorm (latticeKernelConvolution (streamGradientKernelTwo μ 0) f)
        p Measure.count +
      eLpNorm (latticeKernelConvolution (streamGradientKernelTwo μ 2) f)
        p Measure.count ≤
      ((2 * ‖(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) *
        eLpNorm f p Measure.count := by
  have hzero := hasStrongType_streamGradientKernelTwo_zero_all_finite hμ hp hpTop f hf
  have htwo := hasStrongType_streamGradientKernelTwo_two_all_finite hμ hp hpTop f hf
  calc
    eLpNorm (latticeKernelConvolution (streamGradientKernelTwo μ 0) f) p Measure.count +
        eLpNorm (latticeKernelConvolution (streamGradientKernelTwo μ 2) f) p Measure.count ≤
      ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count +
        ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count := add_le_add hzero.2 htwo.2
    _ = ((2 * ‖(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count := by
      simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, nnnorm_neg]
      ring

end
end SquareIce.MassiveMultiplier.StreamGradientAssembly
