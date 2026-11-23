import SquareIce.Analysis.ComplexJacobiAnger
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Counting-measure translation tails for summable lattice kernels

The lattice and continuous Fourier normalizations are deliberately separate in
this development.  Here `K` is a kernel on a discrete additive commutative
group.  Translation uses `x - h`, matching the discrete Hörmander convention.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set

namespace DiscreteMikhlin

noncomputable section

/-- The exterior occurring in the discrete Hörmander translation condition. -/
def latticeHoermanderExterior {ι : Type*} [NormedAddCommGroup ι]
    (h : ι) : Set ι := {x | 2 * ‖h‖ ≤ ‖x‖}

/-- The `ℓ¹` norm of `K (· - h) - K` restricted to an arbitrary set of output
sites, represented as a sum over the corresponding subtype. -/
def latticeTranslationTail {ι : Type*} [AddCommGroup ι]
    (K : ι → ℂ) (h : ι) (s : Set ι) : ℝ :=
  ∑' x : s, ‖K ((x : ι) - h) - K (x : ι)‖

lemma tsum_subtype_le_tsum_of_nonneg {ι : Type*} {f : ι → ℝ}
    (hf : Summable f) (hf0 : ∀ x, 0 ≤ f x) (s : Set ι) :
    (∑' x : s, f x) ≤ ∑' x, f x := by
  rw [tsum_subtype]
  apply (hf.indicator s).tsum_le_tsum _ hf
  intro x
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, hf0 x]

lemma summable_norm_translation {ι : Type*} [AddCommGroup ι]
    {K : ι → ℂ} (hK : Summable K) (h : ι) :
    Summable (fun x => ‖K (x - h)‖) := by
  change Summable ((fun x => ‖K x‖) ∘ (Equiv.subRight h))
  exact (Equiv.subRight h).summable_iff.mpr hK.norm

lemma tsum_norm_translation {ι : Type*} [AddCommGroup ι]
    (K : ι → ℂ) (h : ι) :
    (∑' x, ‖K (x - h)‖) = ∑' x, ‖K x‖ := by
  exact (Equiv.subRight h).tsum_eq (fun x => ‖K x‖)

lemma summable_norm_translationDifference {ι : Type*} [AddCommGroup ι]
    {K : ι → ℂ} (hK : Summable K) (h : ι) :
    Summable (fun x => ‖K (x - h) - K x‖) := by
  apply Summable.of_norm_bounded ((summable_norm_translation hK h).add hK.norm)
  intro x
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_sub_le _ _

lemma summable_latticeTranslationTail {ι : Type*} [AddCommGroup ι]
    {K : ι → ℂ} (hK : Summable K) (h : ι) (s : Set ι) :
    Summable (fun x : s => ‖K ((x : ι) - h) - K (x : ι)‖) := by
  simpa [Function.comp_def] using
    (summable_norm_translationDifference hK h).subtype (fun x => x ∈ s)

/-- Translation is a bounded operation on every counting-measure output set,
with the explicit uniform constant `2 * ‖K‖₁`. -/
theorem latticeTranslationTail_le {ι : Type*} [AddCommGroup ι]
    {K : ι → ℂ} (hK : Summable K) (h : ι) (s : Set ι) :
    latticeTranslationTail K h s ≤ 2 * ∑' x, ‖K x‖ := by
  calc
    latticeTranslationTail K h s ≤ ∑' x, ‖K (x - h) - K x‖ :=
      tsum_subtype_le_tsum_of_nonneg (summable_norm_translationDifference hK h)
        (fun _ => norm_nonneg _) s
    _ ≤ ∑' x, (‖K (x - h)‖ + ‖K x‖) :=
      (summable_norm_translationDifference hK h).tsum_le_tsum
        (fun _ => norm_sub_le _ _)
        ((summable_norm_translation hK h).add hK.norm)
    _ = (∑' x, ‖K (x - h)‖) + ∑' x, ‖K x‖ :=
      (summable_norm_translation hK h).tsum_add hK.norm
    _ = 2 * ∑' x, ‖K x‖ := by rw [tsum_norm_translation]; ring

/-- The standard Hörmander exterior is only a special output set; no truncation
of `K` or replacement by a fixed-cutoff operator occurs. -/
theorem latticeTranslationTail_hoermanderExterior_le
    {ι : Type*} [NormedAddCommGroup ι]
    {K : ι → ℂ} (hK : Summable K) (h : ι) :
    latticeTranslationTail K h (latticeHoermanderExterior h) ≤
      2 * ∑' x, ‖K x‖ :=
  latticeTranslationTail_le hK h _

/-- The real tail sum is exactly the Bochner integral for counting measure on
the output subtype. -/
theorem integral_count_latticeTranslationTail {ι : Type*} [AddCommGroup ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {K : ι → ℂ} (hK : Summable K) (h : ι) (s : Set ι) :
    (∫ x : s, ‖K ((x : ι) - h) - K (x : ι)‖ ∂Measure.count) =
      latticeTranslationTail K h s := by
  have hint : Integrable (fun x : s => ‖K ((x : ι) - h) - K (x : ι)‖)
      Measure.count := integrable_count_iff.mpr (by
        simpa using summable_latticeTranslationTail hK h s)
  rw [integral_countable hint]
  simp [latticeTranslationTail, Measure.real]

/-- Counting-measure form of the uniform lattice translation estimate. -/
theorem integral_count_latticeTranslationTail_le {ι : Type*} [AddCommGroup ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {K : ι → ℂ} (hK : Summable K) (h : ι) (s : Set ι) :
    (∫ x : s, ‖K ((x : ι) - h) - K (x : ι)‖ ∂Measure.count) ≤
      2 * ∑' x, ‖K x‖ := by
  rw [integral_count_latticeTranslationTail hK h s]
  exact latticeTranslationTail_le hK h s

end

end DiscreteMikhlin

namespace SquareIce.MassiveHeat

open DiscreteMikhlin
open ComplexJacobiAnger

noncomputable section

lemma summable_complexOneDimHeatKernel {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun n : ℤ => (oneDimHeatKernel s n : ℂ)) := by
  apply Summable.of_norm_bounded (summable_oneDimHeatKernel hs)
  intro n
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (oneDimHeatKernel_nonneg hs n)]

lemma tsum_norm_complexOneDimHeatKernel {s : ℝ} (hs : 0 ≤ s) :
    (∑' n : ℤ, ‖(oneDimHeatKernel s n : ℂ)‖) = 1 := by
  calc
    (∑' n : ℤ, ‖(oneDimHeatKernel s n : ℂ)‖) = ∑' n : ℤ, oneDimHeatKernel s n := by
      apply tsum_congr
      intro n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (oneDimHeatKernel_nonneg hs n)]
    _ = 1 := tsum_oneDimHeatKernel hs

/-- A nontrivial paper-relevant example: every translated Bessel/Skellam heat
kernel has Hörmander-exterior counting tail at most `2`, for every heat time. -/
theorem heatKernel_latticeTranslationTail_hoermanderExterior_le
    {s : ℝ} (hs : 0 ≤ s) (h : ℤ) :
    latticeTranslationTail (fun n : ℤ => (oneDimHeatKernel s n : ℂ)) h
      (latticeHoermanderExterior h) ≤ 2 := by
  have ht := latticeTranslationTail_hoermanderExterior_le
    (summable_complexOneDimHeatKernel hs) h
  rw [tsum_norm_complexOneDimHeatKernel hs] at ht
  simpa using ht

/-- The literal periodic Fourier-series kernel of the complex heat
characteristic has the same bound.  The rewrite uses the root's proved character
coefficient identity; it is not a Euclidean periodization assertion. -/
theorem heatCharacteristic_periodicKernel_latticeTranslationTail_le
    {s : ℝ} (hs : 0 ≤ s) (h : ℤ) :
    latticeTranslationTail (periodicKernel (oneDimComplexHeatCharacteristic s)) h
      (latticeHoermanderExterior h) ≤ 2 := by
  have hfun : periodicKernel (oneDimComplexHeatCharacteristic s) =
      (fun n : ℤ => (oneDimHeatKernel s n : ℂ)) := by
    funext n
    exact periodicKernel_oneDimComplexHeatCharacteristic hs n
  rw [hfun]
  exact heatKernel_latticeTranslationTail_hoermanderExterior_le hs h

/-- The same exact constant in counting-measure integral notation. -/
theorem heatKernel_integral_count_translationTail_le
    {s : ℝ} (hs : 0 ≤ s) (h : ℤ) (E : Set ℤ) :
    (∫ x : E, ‖((oneDimHeatKernel s ((x : ℤ) - h) : ℂ) -
      (oneDimHeatKernel s (x : ℤ) : ℂ))‖ ∂Measure.count) ≤ 2 := by
  have ht := integral_count_latticeTranslationTail_le
    (summable_complexOneDimHeatKernel hs) h E
  rw [tsum_norm_complexOneDimHeatKernel hs] at ht
  simpa using ht

end

end SquareIce.MassiveHeat
