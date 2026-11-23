import SquareIce.InfiniteVolume.SingularReciprocalWeak11
import SquareIce.Analysis.B1A2LowReduction

/-!
# Calderón--Zygmund reduction for genuine convolution kernels on `ℤ²`

The Carleson CZ operator at radius `1/2` omits the diagonal.  This module
identifies it with the off-diagonal part of raw `kernelConvolution`, restores
the diagonal exactly, and obtains a bounded-finite-support weak-`(1,1)`
estimate from the CZ kernel class and the genuine `L²` input.  No weak-`(1,1)`
inequality is assumed.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Counting measure as the ambient volume for `TwoIndex`.  No previous
`MeasureSpace` instance exists on this type. -/
noncomputable instance twoIndexCountMeasureSpace : MeasureSpace TwoIndex :=
  ⟨Measure.count⟩

lemma twoIndex_volume_eq_count (s : Set TwoIndex) :
    (volume : Measure TwoIndex) s = Measure.count s := rfl

lemma twoIndex_volume_eq_count_measure :
    (volume : Measure TwoIndex) = Measure.count := rfl

instance twoIndexCountFiniteOnCompacts :
    IsFiniteMeasureOnCompacts (volume : Measure TwoIndex) :=
  ⟨fun _K hK => (Measure.count_apply_lt_top).2 hK.finite_of_discrete⟩

instance twoIndexCountLocallyFinite :
    IsLocallyFiniteMeasure (volume : Measure TwoIndex) := by
  infer_instance

instance twoIndexCountNeZero : NeZero (volume : Measure TwoIndex) :=
  inferInstanceAs (NeZero (Measure.count : Measure TwoIndex))

instance twoIndexCountSigmaFinite : SigmaFinite (volume : Measure TwoIndex) :=
  inferInstanceAs (SigmaFinite (Measure.count : Measure TwoIndex))

/-- A nonzero displacement on `TwoIndex` has distance at least one in the
supremum product metric. -/
lemma one_le_twoIndex_dist {x y : TwoIndex} (hxy : x ≠ y) :
    1 ≤ dist x y := by
  have hi : ∃ i, x i ≠ y i := by
    by_contra hn
    push_neg at hn
    exact hxy (funext hn)
  obtain ⟨i, hi⟩ := hi
  have h1 : 1 ≤ dist (x i) (y i) := by
    rw [Int.dist_eq]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  exact h1.trans (dist_le_pi_dist x y i)

lemma mem_compl_twoIndex_ball_half {x y : TwoIndex} :
    y ∈ (Metric.ball x (2⁻¹ : ℝ))ᶜ ↔ y ≠ x := by
  simp only [mem_compl_iff, mem_ball, not_lt]
  constructor
  · intro h hy
    subst y
    norm_num at h
  · intro hy
    exact (by norm_num : (2⁻¹ : ℝ) ≤ 1).trans (one_le_twoIndex_dist hy)

/-- The off-diagonal displacement kernel.  Its value at zero is immaterial for
Carleson's truncated integral, but choosing zero makes the following
convolution identity exact. -/
def offDiagonalKernel (K : TwoIndex → ℂ) (n : TwoIndex) : ℂ :=
  if n = 0 then 0 else K n

lemma offDiagonalKernel_of_ne_zero (K : TwoIndex → ℂ) {n : TwoIndex}
    (hn : n ≠ 0) : offDiagonalKernel K n = K n := by
  simp [offDiagonalKernel, hn]

lemma offDiagonalKernel_add_diagonal (K : TwoIndex → ℂ) (n : TwoIndex) :
    offDiagonalKernel K n + (if n = 0 then K 0 else 0) = K n := by
  by_cases hn : n = 0 <;> simp [offDiagonalKernel, hn]

/-- The translation-invariant kernel in Carleson's orientation. -/
def convolutionCZKernel (K : TwoIndex → ℂ) (x y : TwoIndex) : ℂ :=
  offDiagonalKernel K (x - y)

lemma convolutionCZKernel_eq_zero_of_eq (K : TwoIndex → ℂ) (x : TwoIndex) :
    convolutionCZKernel K x x = 0 := by
  simp [convolutionCZKernel, offDiagonalKernel]

lemma convolutionCZKernel_of_ne (K : TwoIndex → ℂ) {x y : TwoIndex}
    (hxy : x ≠ y) : convolutionCZKernel K x y = K (x - y) := by
  rw [convolutionCZKernel, offDiagonalKernel_of_ne_zero]
  exact sub_ne_zero.mpr hxy

/-- The finite input support recovered from `BoundedFiniteSupport`. -/
def boundedTwoIndexSupport (f : TwoIndex → ℂ)
    (hf : BoundedFiniteSupport f Measure.count) : Finset TwoIndex :=
  (Measure.count_apply_lt_top.mp hf.measure_support_lt).toFinset

lemma mem_boundedTwoIndexSupport {f : TwoIndex → ℂ}
    {hf : BoundedFiniteSupport f Measure.count} {y : TwoIndex} :
    y ∈ boundedTwoIndexSupport f hf ↔ f y ≠ 0 := by
  simp [boundedTwoIndexSupport, Function.support]

/-- **Exact finite-support CZ/convolution identification.**  The radius
`1/2` removes exactly `y=x`, so the CZ integral is raw convolution by the
off-diagonal kernel, with no diagonal term lost. -/
theorem czOperator_half_eq_offDiagonal_kernelConvolution
    (K : TwoIndex → ℂ)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel K)]
    (f : TwoIndex → ℂ) (hf : BoundedFiniteSupport f Measure.count) (x : TwoIndex) :
    czOperator (convolutionCZKernel K) 2⁻¹ f x =
      kernelConvolution (offDiagonalKernel K) f x := by
  let s := boundedTwoIndexSupport f hf
  have hsubset : (↑(s.erase x) : Set TwoIndex) ⊆
      (Metric.ball x (2⁻¹ : ℝ))ᶜ := by
    intro y hy
    simp only [Finset.coe_erase, Set.mem_sdiff, mem_singleton_iff] at hy
    exact mem_compl_twoIndex_ball_half.mpr hy.2
  letI : DoublingMeasure TwoIndex (defaultA 4) := {
    toCompleteSpace := inferInstance
    toLocallyCompactSpace := inferInstance
    toMeasureSpace := twoIndexCountMeasureSpace
    toBorelSpace := inferInstance
    toIsLocallyFiniteMeasure := twoIndexCountLocallyFinite
    toIsDoubling := by infer_instance
    toNeZero := twoIndexCountNeZero }
  have hfv : BoundedFiniteSupport f volume := by
    simpa only [twoIndex_volume_eq_count_measure] using hf
  have hint : IntegrableOn (fun y => convolutionCZKernel K x y * f y)
      (↑(s.erase x) : Set TwoIndex) volume :=
    (czOperator_welldefined (a := 4) (K := convolutionCZKernel K) (g := f)
      hfv (by norm_num : (0 : ℝ) < 2⁻¹) x).mono_set hsubset
  calc
    czOperator (convolutionCZKernel K) 2⁻¹ f x =
        ∫ y in (↑(s.erase x) : Set TwoIndex),
          convolutionCZKernel K x y * f y := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_ball.compl hsubset
      intro y hy
      by_cases hyx : y = x
      · subst y
        simp [convolutionCZKernel_eq_zero_of_eq]
      have hyS : y ∉ s := by
        intro hy'
        apply hy.2
        exact Finset.mem_erase.mpr ⟨hyx, hy'⟩
      have hfy : f y = 0 := by
        by_contra hfy
        exact hyS (mem_boundedTwoIndexSupport.mpr hfy)
      simp [hfy]
    _ = ∑ y ∈ s.erase x, convolutionCZKernel K x y * f y := by
      rw [MeasureTheory.integral_finset _ hint]
      simp [Measure.real, twoIndex_volume_eq_count, Measure.count_singleton]
    _ = ∑ y ∈ s.erase x, offDiagonalKernel K (x - y) * f y := by
      apply Finset.sum_congr rfl
      intro y hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      rw [convolutionCZKernel, offDiagonalKernel_of_ne_zero K (sub_ne_zero.mpr (Ne.symm hyx))]
    _ = ∑' y, offDiagonalKernel K (x - y) * f y := by
      symm
      apply tsum_eq_sum (s := s.erase x)
      intro y hy
      simp only [Finset.mem_erase, not_and, not_not] at hy
      by_cases hyx : y = x
      · subst y
        simp [offDiagonalKernel]
      have hyS : y ∉ s := hy hyx
      have hfy : f y = 0 := by
        by_contra hfy
        exact hyS (mem_boundedTwoIndexSupport.mpr hfy)
      simp [hfy]
    _ = kernelConvolution (offDiagonalKernel K) f x := rfl

/-- The diagonal part of raw convolution is a one-term sum. -/
theorem kernelConvolution_diagonal (K : TwoIndex → ℂ)
    (f : TwoIndex → ℂ) (x : TwoIndex) :
    (∑' y, (if x - y = 0 then K 0 else 0) * f y) = K 0 * f x := by
  calc
    (∑' y, (if x - y = 0 then K 0 else 0) * f y) =
        ∑' y, if y = x then K 0 * f y else 0 := by
      apply tsum_congr
      intro y
      by_cases hy : y = x
      · subst y; simp
      · have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        simp [hy, hxy]
    _ = K 0 * f x := tsum_ite_eq x (fun y => K 0 * f y)

/-- Exact off-diagonal-plus-diagonal raw convolution formula. -/
theorem kernelConvolution_eq_offDiagonal_add_diagonal
    (K : TwoIndex → ℂ) (f : TwoIndex → ℂ) (x : TwoIndex)
    (hoff : Summable (fun y => offDiagonalKernel K (x - y) * f y)) :
    kernelConvolution K f x =
      kernelConvolution (offDiagonalKernel K) f x + K 0 * f x := by
  have hdiag : Summable (fun y => (if x - y = 0 then K 0 else 0) * f y) := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton x)
    intro y hy
    simp only [mem_singleton_iff]
    by_contra hyx
    apply hy
    simp [sub_ne_zero.mpr (Ne.symm hyx)]
  rw [kernelConvolution]
  calc
    (∑' y, K (x - y) * f y) =
        ∑' y, (offDiagonalKernel K (x - y) * f y +
          (if x - y = 0 then K 0 else 0) * f y) := by
      apply tsum_congr
      intro y
      rw [← add_mul, offDiagonalKernel_add_diagonal]
    _ = kernelConvolution (offDiagonalKernel K) f x +
        ∑' y, (if x - y = 0 then K 0 else 0) * f y := hoff.tsum_add hdiag
    _ = kernelConvolution (offDiagonalKernel K) f x + K 0 * f x := by
      rw [kernelConvolution_diagonal]

/-- Weak type of the identity operator with constant one. -/
lemma hasWeakType_id_twoIndex :
    HasWeakType (fun f : TwoIndex → ℂ => f) 1 1
      Measure.count Measure.count 1 := by
  intro f hf
  refine ⟨hf.1, ?_⟩
  simpa only [one_mul] using wnorm_le_eLpNorm hf.1 (by norm_num : (0 : ℝ≥0∞) < 1)

/-- Diagonal multiplication is weak-`(1,1)` with constant `‖K 0‖ₑ`. -/
theorem hasWeakType_twoIndex_diagonal (K : TwoIndex → ℂ) :
    HasWeakType (fun f : TwoIndex → ℂ => fun n => K 0 * f n) 1 1
      Measure.count Measure.count ‖K 0‖ₑ := by
  have h := hasWeakType_id_twoIndex.const_smul' (by norm_num) (K 0)
  have heq : (K 0 • (fun f : TwoIndex → ℂ => f)) =
      (fun f : TwoIndex → ℂ => fun n => K 0 * f n) := by
    funext f n
    rfl
  rw [← heq]
  simpa only [mul_one] using h

/-- Bounded-finite-support version of threshold splitting at `t/2+t/2`. -/
theorem hasBoundedWeakType_one_one_add_twoIndex
    {T S : (TwoIndex → ℂ) → (TwoIndex → ℂ)} {c d : ℝ≥0∞}
    (hT : HasBoundedWeakType T 1 1 Measure.count Measure.count c)
    (hS : HasBoundedWeakType S 1 1 Measure.count Measure.count d) :
    HasBoundedWeakType (fun f n => T f n + S f n) 1 1 Measure.count Measure.count
      (2 * (c + d)) := by
  intro f hf
  have hTf := hT f hf
  have hSf := hS f hf
  refine ⟨hTf.1.add hSf.1, ?_⟩
  have weak_term (V : (TwoIndex → ℂ) → (TwoIndex → ℂ)) (e : ℝ≥0∞)
      (hV : wnorm (V f) 1 Measure.count ≤ e * eLpNorm f 1 Measure.count)
      (q : ℝ≥0) :
      (q : ℝ≥0∞) * distribution (V f) q Measure.count ≤
        e * eLpNorm f 1 Measure.count := by
    have hq := le_iSup (fun q : ℝ≥0 =>
      (q : ℝ≥0∞) * distribution (V f) q Measure.count) q
    apply hq.trans
    apply le_trans _ hV
    simp [wnorm, wnorm']
  rw [wnorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one]
  apply iSup_le
  intro q
  have hdist : distribution (fun n => T f n + S f n) (q : ℝ≥0∞) Measure.count ≤
      distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
        distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count := by
    have hadd := distribution_add_le_of_enorm
      (μ := Measure.count) (f := fun n => T f n + S f n)
      (g₁ := T f) (g₂ := S f) (A := 1)
      (t := (q : ℝ≥0∞) / 2) (s := (q : ℝ≥0∞) / 2) (by
        filter_upwards [] with n
        simpa only [one_mul, Pi.add_apply] using enorm_add_le (T f n) (S f n))
    simpa only [one_mul, ENNReal.add_halves] using hadd
  simp only [inv_one, ENNReal.rpow_one]
  calc
    (q : ℝ≥0∞) * distribution (fun n => T f n + S f n) q Measure.count
        ≤ (q : ℝ≥0∞) * (distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
          distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = 2 * (((q : ℝ≥0∞) / 2) * distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
          ((q : ℝ≥0∞) / 2) * distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count) := by
      have hq : 2 * ((q : ℝ≥0∞) / 2) = (q : ℝ≥0∞) :=
        ENNReal.mul_div_cancel (by norm_num) (by norm_num)
      rw [mul_add]
      calc
        (q : ℝ≥0∞) * distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
            (q : ℝ≥0∞) * distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count =
            (2 * ((q : ℝ≥0∞) / 2)) * distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
            (2 * ((q : ℝ≥0∞) / 2)) * distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count := by
          rw [hq]
        _ = _ := by ring
    _ ≤ 2 * (c * eLpNorm f 1 Measure.count + d * eLpNorm f 1 Measure.count) := by
      have htermT := weak_term T c hTf.2 (q / 2)
      have htermS := weak_term S d hSf.2 (q / 2)
      rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)] at htermT htermS
      exact mul_le_mul_of_nonneg_left (add_le_add htermT htermS) (by positivity)
    _ = (2 * (c + d)) * eLpNorm f 1 Measure.count := by ring

/-- **Faithful CZ reduction for the whole raw convolution on bounded finite
support.**  The hypotheses are the standard two-sided kernel estimates and an
actual `L²` bound for the truncated CZ operator.  The diagonal is supplied by
the compiled scalar estimate above, never omitted. -/
theorem hasBoundedWeakType_one_one_kernelConvolution_of_cz
    (K : TwoIndex → ℂ)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel K)]
    (hstrong : HasBoundedStrongType
      (czOperator (convolutionCZKernel K) 2⁻¹) 2 2 volume volume (C_Ts 4)) :
    HasBoundedWeakType (kernelConvolution K) 1 1 Measure.count Measure.count
      (2 * ((C10_0_3 4 : ℝ≥0∞) + ‖K 0‖ₑ)) := by
  letI : DoublingMeasure TwoIndex (defaultA 4) := {
    toCompleteSpace := inferInstance
    toLocallyCompactSpace := inferInstance
    toMeasureSpace := twoIndexCountMeasureSpace
    toBorelSpace := inferInstance
    toIsLocallyFiniteMeasure := twoIndexCountLocallyFinite
    toIsDoubling := by infer_instance
    toNeZero := twoIndexCountNeZero }
  have hcz : HasBoundedWeakType
      (czOperator (convolutionCZKernel K) 2⁻¹) 1 1 volume volume (C10_0_3 4) :=
    czOperator_weak_1_1 (by norm_num) (by norm_num) hstrong
  have hoff : HasBoundedWeakType (kernelConvolution (offDiagonalKernel K)) 1 1
      Measure.count Measure.count (C10_0_3 4) := by
    intro f hf
    have hfv : BoundedFiniteSupport f volume := by
      simpa only [twoIndex_volume_eq_count_measure] using hf
    have heq : kernelConvolution (offDiagonalKernel K) f =
        czOperator (convolutionCZKernel K) 2⁻¹ f := by
      funext n
      exact (czOperator_half_eq_offDiagonal_kernelConvolution K f hf n).symm
    rw [heq]
    exact hcz f hfv
  have hdiag : HasBoundedWeakType (fun f : TwoIndex → ℂ => fun n => K 0 * f n)
      1 1 Measure.count Measure.count ‖K 0‖ₑ :=
    (hasWeakType_twoIndex_diagonal K).hasBoundedWeakType
  have hadd := hasBoundedWeakType_one_one_add_twoIndex hoff hdiag
  intro f hf
  have hfs : (Function.support f).Finite :=
    (Measure.count_apply_lt_top).1 hf.measure_support_lt
  have hoffsum (n : TwoIndex) :
      Summable (fun y => offDiagonalKernel K (n - y) * f y) := by
    apply summable_of_hasFiniteSupport
    apply hfs.subset
    intro y hy
    exact fun hfy => hy (by simp [hfy])
  have heq : kernelConvolution K f = fun n =>
      kernelConvolution (offDiagonalKernel K) f n + K 0 * f n := by
    funext n
    exact kernelConvolution_eq_offDiagonal_add_diagonal K f n (hoffsum n)
  rw [heq]
  exact hadd f hf

/-- Truncate an arbitrary function to a finite set, without thresholding. -/
def finsetTruncate (s : Finset TwoIndex) (f : TwoIndex → ℂ) (n : TwoIndex) : ℂ :=
  if n ∈ s then f n else 0

lemma norm_finsetTruncate_le (s : Finset TwoIndex) (f : TwoIndex → ℂ)
    (n : TwoIndex) : ‖finsetTruncate s f n‖ ≤ ‖f n‖ := by
  simp only [finsetTruncate]
  split_ifs <;> simp

lemma eLpNorm_finsetTruncate_le (s : Finset TwoIndex) (f : TwoIndex → ℂ) :
    eLpNorm (finsetTruncate s f) 1 Measure.count ≤ eLpNorm f 1 Measure.count :=
  eLpNorm_mono (norm_finsetTruncate_le s f)

lemma boundedFiniteSupport_finsetTruncate (s : Finset TwoIndex)
    (f : TwoIndex → ℂ) {B : ℝ} (hB : ∀ n, ‖f n‖ ≤ B) :
    BoundedFiniteSupport (finsetTruncate s f) Measure.count := by
  constructor
  · apply memLp_top_of_bound (measurable_of_countable _).aestronglyMeasurable B
    filter_upwards [] with n
    exact (norm_finsetTruncate_le s f n).trans (hB n)
  · rw [Measure.count_apply_lt_top]
    apply s.finite_toSet.subset
    intro n hn
    simp only [Function.mem_support] at hn
    simp only [Finset.mem_coe]
    by_contra hns
    apply hn
    simp only [finsetTruncate, if_neg hns]

lemma tendsto_finsetTruncate (f : TwoIndex → ℂ) (n : TwoIndex) :
    Tendsto (fun s : Finset TwoIndex => finsetTruncate s f n) atTop (𝓝 (f n)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_finset_mem_atTop n] with s hs
  simp [finsetTruncate, hs]

/-- Raw convolution is pointwise continuous along finite-support truncations.
Only fixed-kernel summability enters here, never the output constant. -/
lemma tendsto_kernelConvolution_finsetTruncate {K : TwoIndex → ℂ}
    (hK : Summable K) (f : TwoIndex → ℂ) {B : ℝ}
    (hB : ∀ m, ‖f m‖ ≤ B) (n : TwoIndex) :
    Tendsto (fun s : Finset TwoIndex => kernelConvolution K (finsetTruncate s f) n)
      atTop (𝓝 (kernelConvolution K f n)) := by
  have hi : Function.Injective (fun m : TwoIndex => n - m) := by
    intro a b hab
    have h := congrArg (fun z : TwoIndex => n - z) hab
    simpa using h
  have hbound : Summable (fun m => ‖K (n - m)‖ * B) :=
    (hK.norm.comp_injective hi).mul_right B
  change Tendsto (fun s : Finset TwoIndex =>
    ∑' m, K (n - m) * finsetTruncate s f m) atTop
    (𝓝 (∑' m, K (n - m) * f m))
  apply tendsto_tsum_of_dominated_convergence hbound
  · intro m
    exact (tendsto_finsetTruncate f m).const_mul (K (n - m))
  · filter_upwards [] with s
    intro m
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_finsetTruncate_le s f m).trans (hB m)) (norm_nonneg _)

/-- **Finite-support weak bounds extend to all of `ℓ¹(ℤ²)` with exactly the
same constant.**  The proof tests an arbitrary finite subset of the output
level set and uses pointwise dominated convergence. -/
theorem hasWeakType_one_one_kernelConvolution_of_bounded
    {K : TwoIndex → ℂ} (hK : Summable K) {c : ℝ≥0∞}
    (h : HasBoundedWeakType (kernelConvolution K) 1 1
      Measure.count Measure.count c) :
    HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count c := by
  intro f hf
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hB : ∀ n, ‖f n‖ ≤ (eLpNorm f 1 Measure.count).toReal :=
    norm_le_toReal_eLpNorm_count (by norm_num) hf
  have weak_term (s : Finset TwoIndex) (q : ℝ≥0) :
      (q : ℝ≥0∞) * distribution (kernelConvolution K (finsetTruncate s f)) q
        Measure.count ≤ c * eLpNorm f 1 Measure.count := by
    have hs := h _ (boundedFiniteSupport_finsetTruncate s f hB)
    have hq := le_iSup (fun q : ℝ≥0 =>
      (q : ℝ≥0∞) * distribution (kernelConvolution K (finsetTruncate s f)) q
        Measure.count) q
    calc
      (q : ℝ≥0∞) * distribution (kernelConvolution K (finsetTruncate s f)) q
          Measure.count ≤ wnorm (kernelConvolution K (finsetTruncate s f)) 1
            Measure.count := by
        apply hq.trans
        simp [wnorm, wnorm']
      _ ≤ c * eLpNorm (finsetTruncate s f) 1 Measure.count := hs.2
      _ ≤ c * eLpNorm f 1 Measure.count := by
        exact mul_le_mul_of_nonneg_left (eLpNorm_finsetTruncate_le s f) (by positivity)
  rw [wnorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one]
  apply iSup_le
  intro q
  let U : Set TwoIndex := {n | (q : ℝ≥0∞) < ‖kernelConvolution K f n‖ₑ}
  have hfinite_part (t : Finset U) :
      (q : ℝ≥0∞) * ∑ _n ∈ t, (1 : ℝ≥0∞) ≤ c * eLpNorm f 1 Measure.count := by
    have hev : ∀ᶠ s : Finset TwoIndex in atTop, ∀ n ∈ t,
        (q : ℝ≥0∞) < ‖kernelConvolution K (finsetTruncate s f) n‖ₑ := by
      apply (t.eventually_all).2
      intro n hn
      have ht := (continuous_enorm.tendsto (kernelConvolution K f n)).comp
        (tendsto_kernelConvolution_finsetTruncate hK f hB n)
      exact (tendsto_order.1 ht).1 (q : ℝ≥0∞) n.property
    obtain ⟨s, hs⟩ := hev.exists
    let u : Finset TwoIndex := t.image (fun n : U => (n : TwoIndex))
    have hu : (↑u : Set TwoIndex) ⊆
        {n | (q : ℝ≥0∞) < ‖kernelConvolution K (finsetTruncate s f) n‖ₑ} := by
      intro n hn
      change n ∈ u at hn
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
      exact hs z hz
    have hterm := weak_term s q
    calc
      (q : ℝ≥0∞) * ∑ _n ∈ t, (1 : ℝ≥0∞) = (q : ℝ≥0∞) * (u.card : ℝ≥0∞) := by
        simp [u, Finset.card_image_of_injective _ Subtype.coe_injective]
      _ = (q : ℝ≥0∞) * Measure.count (↑u : Set TwoIndex) := by
        rw [Measure.count_apply_finset]
      _ ≤ (q : ℝ≥0∞) * distribution (kernelConvolution K (finsetTruncate s f)) q
          Measure.count := mul_le_mul_of_nonneg_left (measure_mono hu) (by positivity)
      _ ≤ c * eLpNorm f 1 Measure.count := hterm
  simp only [inv_one, ENNReal.rpow_one]
  change (q : ℝ≥0∞) * Measure.count U ≤ c * eLpNorm f 1 Measure.count
  rw [Measure.count_apply MeasurableSet.of_discrete, ← ENNReal.tsum_set_one,
    ENNReal.tsum_eq_iSup_sum, ENNReal.mul_iSup]
  exact iSup_le hfinite_part

/-- Full `ℓ¹` version of the CZ/diagonal reduction. -/
theorem hasWeakType_one_one_kernelConvolution_of_cz
    (K : TwoIndex → ℂ) (hK : Summable K)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel K)]
    (hstrong : HasBoundedStrongType
      (czOperator (convolutionCZKernel K) 2⁻¹) 2 2 volume volume (C_Ts 4)) :
    HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count
      (2 * ((C10_0_3 4 : ℝ≥0∞) + ‖K 0‖ₑ)) :=
  hasWeakType_one_one_kernelConvolution_of_bounded hK
    (hasBoundedWeakType_one_one_kernelConvolution_of_cz K hstrong)

#print axioms czOperator_half_eq_offDiagonal_kernelConvolution
#print axioms kernelConvolution_eq_offDiagonal_add_diagonal
#print axioms hasBoundedWeakType_one_one_kernelConvolution_of_cz
#print axioms hasWeakType_one_one_kernelConvolution_of_bounded
#print axioms hasWeakType_one_one_kernelConvolution_of_cz

end
end SquareIce.MassiveMultiplier
