import SquareIce.Analysis.SingularReciprocalStrongApproximation
import SquareIce.Analysis.SingularReciprocalDuality
import SquareIce.InfiniteVolume.PhaseNormClosureTransference
import Mathlib.Analysis.PSeries

/-!
# A two-dimensional reciprocal-sheet approximation

The kernel `reciprocalSheetKernel z` is `1 / z₀` on the sheet `z₁ = 0`
(and zero at `z₀ = 0`), and vanishes off that sheet.  Thus its untruncated
coefficients are not absolutely summable, although it genuinely acts on the
two-dimensional lattice.  Its sharp first-coordinate Fourier cutoffs are
finite-support raw kernels.

On any finite collection of finitely supported rows we identify the actual
rowwise singular operator, prove the literal two-dimensional convolution
formula, and obtain strong `ℓ² (TwoIndex)` approximation.  Quantitatively,
the squared errors add orthogonally across rows.  Each finite cutoff also has
an exact raw `ℓ¹` mass, a raw Young bound and a bound for the actual
phase-augmented operator.  No operator-norm Cauchy claim, transferred limit,
absolute summability of the untruncated sheet, or general Mikhlin theorem is
asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetApproximation

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference
open SquareIce.InfiniteVolume.PhaseAugmented.NormClosureTransference

noncomputable section

set_option maxHeartbeats 800000

abbrev RowLp := lp (fun _ : ℤ => ℂ) 2
abbrev SheetLp := lp (fun _ : TwoIndex => ℂ) 2

/-- A point of the two-dimensional lattice, with its first coordinate on a
vertical fibre and its second coordinate selecting the fibre. -/
def sheetPoint (x y : ℤ) : TwoIndex := ![x, y]

@[simp] private lemma sheetPoint_zero (x y : ℤ) : sheetPoint x y 0 = x := rfl
@[simp] private lemma sheetPoint_one (x y : ℤ) : sheetPoint x y 1 = y := rfl

private lemma sheetPoint_coordinates (n : TwoIndex) : sheetPoint (n 0) (n 1) = n := by
  funext i
  fin_cases i <;> rfl

private lemma sheetPoint_injective : Function.Injective (fun p : ℤ × ℤ => sheetPoint p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · have h0 := congrFun h 0
    simpa using h0
  · have h1 := congrFun h 1
    simpa using h1

private def rowInjection (y : ℤ) : ℤ ↪ TwoIndex where
  toFun x := sheetPoint x y
  inj' := by
    intro x₁ x₂ h
    have h0 := congrFun h 0
    simpa using h0

/-- The literal rectangular support in `TwoIndex`. -/
def rectangularSupport (s t : Finset ℤ) : Finset TwoIndex :=
  (s ×ˢ t).map ⟨fun p => sheetPoint p.1 p.2, sheetPoint_injective⟩

/-- The untruncated two-dimensional reciprocal-sheet kernel. -/
def reciprocalSheetKernel (n : TwoIndex) : ℂ :=
  if n 1 = 0 then (reciprocalKernel (n 0) : ℂ) else 0

/-- Its sharp first-coordinate finite Fourier cutoff. -/
def truncatedSheetKernel (N : ℕ) (n : TwoIndex) : ℂ :=
  if n 1 = 0 then truncatedReciprocalKernel N (n 0) else 0

private def sheetWindow (N : ℕ) : Finset TwoIndex :=
  rectangularSupport (frequencyWindow N) {0}

private lemma mem_sheetWindow {N : ℕ} {n : TwoIndex} :
    n ∈ sheetWindow N ↔ n 0 ∈ frequencyWindow N ∧ n 1 = 0 := by
  constructor
  · intro hn
    rcases Finset.mem_map.mp hn with ⟨p, hp, hpn⟩
    have hp' := Finset.mem_product.mp hp
    subst n
    exact ⟨by simpa using hp'.1, by simpa using hp'.2⟩
  · rintro ⟨h0, h1⟩
    apply Finset.mem_map.mpr
    refine ⟨(n 0, 0), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨h0, by simp⟩
    · simpa [h1] using sheetPoint_coordinates n

private lemma truncatedSheetKernel_eq_zero_of_not_mem {N : ℕ} {n : TwoIndex}
    (hn : n ∉ sheetWindow N) : truncatedSheetKernel N n = 0 := by
  by_cases h1 : n 1 = 0
  · have h0 : n 0 ∉ frequencyWindow N := by
      intro h0
      exact hn (mem_sheetWindow.mpr ⟨h0, h1⟩)
    simp [truncatedSheetKernel, truncatedReciprocalKernel, h0, h1]
  · simp [truncatedSheetKernel, h1]

/-- Every finite sheet cutoff is absolutely summable, with no requirement on
its untruncated counterpart. -/
theorem summable_truncatedSheetKernel (N : ℕ) :
    Summable (truncatedSheetKernel N) := by
  apply summable_of_ne_finset_zero (s := sheetWindow N)
  intro n hn
  exact truncatedSheetKernel_eq_zero_of_not_mem hn

/-- Exact finite raw `ℓ¹` mass of the two-dimensional cutoff. -/
theorem tsum_norm_truncatedSheetKernel (N : ℕ) :
    (∑' n : TwoIndex, ‖truncatedSheetKernel N n‖) =
      ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ := by
  calc
    (∑' n : TwoIndex, ‖truncatedSheetKernel N n‖) =
        ∑ n ∈ sheetWindow N, ‖truncatedSheetKernel N n‖ := by
      apply tsum_eq_sum
      intro n hn
      rw [truncatedSheetKernel_eq_zero_of_not_mem hn, norm_zero]
    _ = ∑ p ∈ frequencyWindow N ×ˢ ({0} : Finset ℤ),
        ‖truncatedSheetKernel N (sheetPoint p.1 p.2)‖ := by
      exact Finset.sum_map _ _ _
    _ = ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ := by
      rw [Finset.sum_product]
      simp only [Finset.sum_singleton]
      apply Finset.sum_congr rfl
      intro n hn
      simp [truncatedSheetKernel, truncatedReciprocalKernel, hn]

/-- The untruncated sheet is not absolutely summable.  The proof restricts a
putative summability proof to the zero sheet and then to positive integers,
recovering the harmonic series. -/
theorem not_summable_reciprocalSheetKernel :
    ¬ Summable reciprocalSheetKernel := by
  intro h
  have hz : Summable (fun n : ℤ => ‖(reciprocalKernel n : ℂ)‖) := by
    have hh := h.norm.comp_injective (rowInjection 0).injective
    change Summable (fun x : ℤ => ‖reciprocalSheetKernel (sheetPoint x 0)‖) at hh
    simpa [reciprocalSheetKernel, Complex.norm_real] using hh
  have hn := hz.comp_injective (Nat.cast_injective : Function.Injective ((↑) : ℕ → ℤ))
  apply Real.not_summable_natCast_inv
  apply hn.congr
  intro n
  by_cases hzero : n = 0
  · subst n
    simp [reciprocalKernel]
  · have hz : (n : ℤ) ≠ 0 := by exact_mod_cast hzero
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    change ‖(reciprocalKernel (n : ℤ) : ℂ)‖ = (n : ℝ)⁻¹
    rw [reciprocalKernel_of_ne_zero hz, Complex.norm_real, Real.norm_eq_abs,
      Int.cast_natCast, abs_of_pos (inv_pos.mpr hnpos)]

/-- Raw Young estimate at the exact finite sheet mass. -/
theorem norm_rawConvolutionOperator_truncatedSheetKernel_le
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    ‖rawConvolutionOperator p (truncatedSheetKernel N)‖ ≤
      ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ := by
  calc
    ‖rawConvolutionOperator p (truncatedSheetKernel N)‖ ≤
        ∑' n : TwoIndex, ‖truncatedSheetKernel N n‖ :=
      norm_rawConvolutionOperator_le p (summable_truncatedSheetKernel N)
    _ = ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ :=
      tsum_norm_truncatedSheetKernel N

/-- The actual augmented-action operator at a finite cutoff is bounded by the
same literal raw finite-window mass.  This is individual transference, not a
claim that these operators are Cauchy in operator norm. -/
theorem norm_phaseSeriesLpOperator_truncatedSheetKernel_le
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) (N : ℕ) :
    ‖phaseSeriesLpOperator D p (truncatedSheetKernel N)‖ ≤
      ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ := by
  calc
    ‖phaseSeriesLpOperator D p (truncatedSheetKernel N)‖ ≤
        ‖rawConvolutionOperator (p : ℝ≥0∞) (truncatedSheetKernel N)‖ :=
      norm_phaseSeriesLpOperator_le_rawConvolutionOperator D p hp
        (summable_truncatedSheetKernel N)
    _ ≤ ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ :=
      norm_rawConvolutionOperator_truncatedSheetKernel_le (p : ℝ≥0∞) N

/-- Embed one `ℓ²` row into the two-dimensional `ℓ²` space, extending by zero
on all other rows. -/
private def rowLp (y : ℤ) (v : RowLp) : SheetLp := by
  refine ⟨fun z => if z 1 = y then v (z 0) else 0, ?_⟩
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
  let i : ℤ → TwoIndex := fun x => sheetPoint x y
  have hi : Function.Injective i := (rowInjection y).injective
  have hzero : ∀ z ∉ Set.range i,
      (fun z => ‖(if z 1 = y then v (z 0) else 0)‖ ^ (2 : ℝ≥0∞).toReal) z = 0 := by
    intro z hz
    have hzy : z 1 ≠ y := by
      intro hzy
      apply hz
      refine ⟨z 0, ?_⟩
      dsimp [i]
      rw [← hzy]
      exact sheetPoint_coordinates z
    simp [hzy]
  apply (hi.summable_iff hzero).mp
  have hs := (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [Function.comp_def, i] using hs

@[simp] private lemma rowLp_apply (y : ℤ) (v : RowLp) (z : TwoIndex) :
    rowLp y v z = if z 1 = y then v (z 0) else 0 := rfl

private lemma rowLp_zero (y : ℤ) : rowLp y (0 : RowLp) = 0 := by
  apply lp.ext
  funext z
  simp

private lemma rowLp_add (y : ℤ) (u v : RowLp) :
    rowLp y (u + v) = rowLp y u + rowLp y v := by
  apply lp.ext
  funext z
  by_cases h : z 1 = y <;> simp [h]

private lemma rowLp_sub (y : ℤ) (u v : RowLp) :
    rowLp y (u - v) = rowLp y u - rowLp y v := by
  apply lp.ext
  funext z
  by_cases h : z 1 = y <;> simp [h]

private lemma rowLp_smul (y : ℤ) (c : ℂ) (v : RowLp) :
    rowLp y (c • v) = c • rowLp y v := by
  apply lp.ext
  funext z
  by_cases h : z 1 = y <;> simp [h]

private lemma norm_rowLp_sq (y : ℤ) (v : RowLp) :
    ‖rowLp y v‖ ^ 2 = ‖v‖ ^ 2 := by
  have htwo : ‖rowLp y v‖ ^ 2 =
      ∑' z : TwoIndex, ‖rowLp y v z‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (rowLp y v)
  have hone : ‖v‖ ^ 2 = ∑' x : ℤ, ‖v x‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v
  rw [htwo, hone]
  let i : ℤ → TwoIndex := fun x => sheetPoint x y
  have hi : Function.Injective i := (rowInjection y).injective
  have hsupport : Function.support (fun z => ‖rowLp y v z‖ ^ 2) ⊆ Set.range i := by
    intro z hz
    have hzy : z 1 = y := by
      by_contra hzy
      apply hz
      simp [hzy]
    refine ⟨z 0, ?_⟩
    dsimp [i]
    rw [← hzy]
    exact sheetPoint_coordinates z
  have ht := hi.tsum_eq hsupport
  simpa [Function.comp_def, i] using ht.symm

private lemma inner_rowLp_of_ne {y y' : ℤ} (hy : y ≠ y') (u v : RowLp) :
    inner ℂ (rowLp y u) (rowLp y' v) = 0 := by
  change (∑' z : TwoIndex, inner ℂ (rowLp y u z) (rowLp y' v z)) = 0
  have hzero : ∀ z : TwoIndex, inner ℂ (rowLp y u z) (rowLp y' v z) = 0 := by
    intro z
    by_cases h : z 1 = y
    · have h' : z 1 ≠ y' := by rw [h]; exact hy
      rw [rowLp_apply, rowLp_apply, if_pos h, if_neg h']
      simp
    · rw [rowLp_apply, if_neg h]
      simp
  simp_rw [hzero]
  exact tsum_zero

/-- The row embedding as a complex linear isometry. -/
private def rowEmbedding (y : ℤ) : RowLp →ₗᵢ[ℂ] SheetLp where
  toFun := rowLp y
  map_add' := rowLp_add y
  map_smul' := rowLp_smul y
  norm_map' := by
    intro v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact norm_rowLp_sq y v

private lemma norm_sum_rowLp_sq (t : Finset ℤ) (v : ℤ → RowLp) :
    ‖∑ y ∈ t, rowLp y (v y)‖ ^ 2 =
      ∑ y ∈ t, ‖rowLp y (v y)‖ ^ 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have horth : inner ℂ (rowLp a (v a)) (∑ y ∈ t, rowLp y (v y)) = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro b hb
        refine inner_rowLp_of_ne ?_ (v a) (v b)
        intro hab
        apply ha
        rwa [hab]
      have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (rowLp a (v a)) (∑ y ∈ t, rowLp y (v y)) horth
      have hadd' : ‖rowLp a (v a) + ∑ y ∈ t, rowLp y (v y)‖ ^ 2 =
          ‖rowLp a (v a)‖ ^ 2 + ‖∑ y ∈ t, rowLp y (v y)‖ ^ 2 := by
        simpa only [pow_two] using hadd
      rw [hadd', ih]

private lemma norm_sum_rowLp_eq_sum_sq (t : Finset ℤ) (v : ℤ → RowLp) :
    ‖∑ y ∈ t, rowLp y (v y)‖ ^ 2 = ∑ y ∈ t, ‖v y‖ ^ 2 := by
  rw [norm_sum_rowLp_sq]
  apply Finset.sum_congr rfl
  intro y hy
  exact norm_rowLp_sq y (v y)

/-- Action of the truncated sheet on finitely many arbitrary `ℓ²` rows. -/
def partialSheetOnFiniteRows (N : ℕ) (t : Finset ℤ) (v : ℤ → RowLp) : SheetLp :=
  ∑ y ∈ t, rowLp y (partialReciprocalOperator N (v y))

/-- Action of the actual untruncated sheet on the same finite collection of
rows.  No raw `ℓ¹` series is used in this definition. -/
def singularSheetOnFiniteRows (t : Finset ℤ) (v : ℤ → RowLp) : SheetLp :=
  ∑ y ∈ t, rowLp y (reciprocalOperator (v y))

private lemma sheet_sum_apply (t : Finset ℤ) (w : ℤ → SheetLp) (n : TwoIndex) :
    (∑ y ∈ t, w y) n = ∑ y ∈ t, w y n := by
  change lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (∑ y ∈ t, w y) = _
  simp [map_sum, lp.evalCLM]

private lemma sum_rowLp_apply (A : RowLp → RowLp) (t : Finset ℤ)
    (v : ℤ → RowLp) (n : TwoIndex) :
    (∑ y ∈ t, rowLp y (A (v y))) n =
      if n 1 ∈ t then A (v (n 1)) (n 0) else 0 := by
  classical
  rw [sheet_sum_apply]
  by_cases hn : n 1 ∈ t
  · rw [Finset.sum_eq_single (n 1)]
    · simp [hn]
    · intro b hb hb_ne
      simp [hb_ne.symm]
    · intro hnot
      exact (hnot hn).elim
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro y hy
    have hny : n 1 ≠ y := by
      intro h
      exact hn (h ▸ hy)
    simp [hny]

def rectangularRowInput (s : Finset ℤ) (a : TwoIndex → ℂ) (y : ℤ) : RowLp :=
  finiteSupportVector s (fun x => a (sheetPoint x y))

/-- Pointwise form of the rowwise finite-cutoff action. -/
theorem partialSheetOnFiniteRows_apply (N : ℕ) (s t : Finset ℤ)
    (a : TwoIndex → ℂ) (n : TwoIndex) :
    partialSheetOnFiniteRows N t (rectangularRowInput s a) n =
      if n 1 ∈ t then
        ∑ x ∈ s, truncatedReciprocalKernel N (n 0 - x) * a (sheetPoint x (n 1))
      else 0 := by
  rw [partialSheetOnFiniteRows, sum_rowLp_apply]
  split_ifs with hn
  · simpa only [rectangularRowInput] using
      (partialReciprocalOperator_finiteSupportVector N s
        (fun x => a (sheetPoint x (n 1))) (n 0))
  · rfl

/-- Pointwise form of the genuine untruncated rowwise singular action. -/
theorem singularSheetOnFiniteRows_apply (s t : Finset ℤ)
    (a : TwoIndex → ℂ) (n : TwoIndex) :
    singularSheetOnFiniteRows t (rectangularRowInput s a) n =
      if n 1 ∈ t then
        ∑ x ∈ s, (reciprocalKernel (n 0 - x) : ℂ) * a (sheetPoint x (n 1))
      else 0 := by
  rw [singularSheetOnFiniteRows, sum_rowLp_apply]
  split_ifs with hn
  · simpa only [rectangularRowInput, finiteReciprocalConvolution] using
      (reciprocalOperator_finiteSupportVector s
        (fun x => a (sheetPoint x (n 1))) (n 0))
  · rfl

private lemma sheetKernel_rectangular_sum (K : TwoIndex → ℂ) (k : ℤ → ℂ)
    (hK : ∀ z, K z = if z 1 = 0 then k (z 0) else 0)
    (s t : Finset ℤ) (a : TwoIndex → ℂ) (n : TwoIndex) :
    (∑ m ∈ rectangularSupport s t, K (n - m) * a m) =
      if n 1 ∈ t then ∑ x ∈ s, k (n 0 - x) * a (sheetPoint x (n 1)) else 0 := by
  classical
  change (∑ m ∈ (s ×ˢ t).map ⟨fun p => sheetPoint p.1 p.2, sheetPoint_injective⟩,
      K (n - m) * a m) = _
  rw [Finset.sum_map, Finset.sum_product, Finset.sum_comm]
  by_cases hn : n 1 ∈ t
  · rw [if_pos hn, Finset.sum_eq_single (n 1)]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [hK]
      simp
    · intro y hy hy_ne
      apply Finset.sum_eq_zero
      intro x hx
      have hne : n 1 - y ≠ 0 := sub_ne_zero.mpr hy_ne.symm
      rw [hK]
      simp [hne]
    · intro hnot
      exact (hnot hn).elim
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro y hy
    apply Finset.sum_eq_zero
    intro x hx
    have hny : n 1 ≠ y := by
      intro h
      exact hn (h ▸ hy)
    have hne : n 1 - y ≠ 0 := sub_ne_zero.mpr hny
    rw [hK]
    simp [hne]

/-- The finite-cutoff row action is exactly convolution by the literal
finite-support two-dimensional kernel on the rectangular input support. -/
theorem partialSheetOnFiniteRows_rectangularConvolution (N : ℕ)
    (s t : Finset ℤ) (a : TwoIndex → ℂ) (n : TwoIndex) :
    partialSheetOnFiniteRows N t (rectangularRowInput s a) n =
      ∑ m ∈ rectangularSupport s t, truncatedSheetKernel N (n - m) * a m := by
  rw [partialSheetOnFiniteRows_apply,
    sheetKernel_rectangular_sum (truncatedSheetKernel N)
      (truncatedReciprocalKernel N) (fun z => rfl)]

/-- The same literal two-dimensional identity for the untruncated singular
sheet.  This is a finite input sum, not a non-summable pointwise kernel series. -/
theorem singularSheetOnFiniteRows_rectangularConvolution
    (s t : Finset ℤ) (a : TwoIndex → ℂ) (n : TwoIndex) :
    singularSheetOnFiniteRows t (rectangularRowInput s a) n =
      ∑ m ∈ rectangularSupport s t, reciprocalSheetKernel (n - m) * a m := by
  rw [singularSheetOnFiniteRows_apply,
    sheetKernel_rectangular_sum reciprocalSheetKernel
      (fun x => (reciprocalKernel x : ℂ)) (fun z => rfl)]

private def sheetError (N : ℕ) (t : Finset ℤ) (v : ℤ → RowLp) : SheetLp :=
  ∑ y ∈ t, rowLp y (partialReciprocalOperator N (v y) - reciprocalOperator (v y))

private lemma partial_sub_singular (N : ℕ) (t : Finset ℤ) (v : ℤ → RowLp) :
    partialSheetOnFiniteRows N t v - singularSheetOnFiniteRows t v =
      sheetError N t v := by
  rw [partialSheetOnFiniteRows, singularSheetOnFiniteRows, sheetError,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  rw [rowLp_sub]

private lemma norm_sheetError_sq (N : ℕ) (t : Finset ℤ) (v : ℤ → RowLp) :
    ‖sheetError N t v‖ ^ 2 =
      ∑ y ∈ t, ‖partialReciprocalOperator N (v y) - reciprocalOperator (v y)‖ ^ 2 := by
  rw [sheetError, norm_sum_rowLp_eq_sum_sq]

/-- Sum of squared rowwise `ℓ¹` input masses, the explicit constant in the
strong sheet approximation. -/
def rectangularRowL1Energy (s t : Finset ℤ) (a : TwoIndex → ℂ) : ℝ :=
  ∑ y ∈ t, (∑ x ∈ s, ‖a (sheetPoint x y)‖) ^ 2

private lemma rectangularRowL1Energy_nonneg (s t : Finset ℤ) (a : TwoIndex → ℂ) :
    0 ≤ rectangularRowL1Energy s t a := by
  apply Finset.sum_nonneg
  intro y hy
  positivity

/-- **Quantitative raw two-dimensional strong approximation.**  The constant
is the sum of the squared `ℓ¹` masses of the actual input rows; the second
factor is exactly the one-dimensional Fourier-symbol error. -/
theorem norm_partialSheet_sub_singular_le (N : ℕ) (s t : Finset ℤ)
    (a : TwoIndex → ℂ) :
    ‖partialSheetOnFiniteRows N t (rectangularRowInput s a) - singularSheetOnFiniteRows t (rectangularRowInput s a)‖ ≤
      Real.sqrt (rectangularRowL1Energy s t a) *
        ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
  let e : ℝ := ‖truncatedSawtoothL2 N - singularSawtoothL2‖
  have he : 0 ≤ e := norm_nonneg _
  have hsquare : ‖sheetError N t (rectangularRowInput s a)‖ ^ 2 ≤
      rectangularRowL1Energy s t a * e ^ 2 := by
    rw [norm_sheetError_sq]
    calc
      (∑ y ∈ t, ‖partialReciprocalOperator N (rectangularRowInput s a y) -
          reciprocalOperator (rectangularRowInput s a y)‖ ^ 2) ≤
          ∑ y ∈ t, ((∑ x ∈ s, ‖a (sheetPoint x y)‖) * e) ^ 2 := by
        apply Finset.sum_le_sum
        intro y hy
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) he)).mpr
        exact norm_partialReciprocalOperator_sub_finiteSupportVector_le N s
          (fun x => a (sheetPoint x y))
      _ = rectangularRowL1Energy s t a * e ^ 2 := by
        simp_rw [mul_pow]
        rw [rectangularRowL1Energy, Finset.sum_mul]
  rw [partial_sub_singular]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) he)).mp
  calc
    ‖sheetError N t (rectangularRowInput s a)‖ ^ 2 ≤ rectangularRowL1Energy s t a * e ^ 2 := hsquare
    _ = (Real.sqrt (rectangularRowL1Energy s t a) * e) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (rectangularRowL1Energy_nonneg s t a)]

/-- **Strong two-dimensional sheet approximation on every rectangular
finite-support input.**  Convergence is in the genuine `ℓ² (TwoIndex)` norm,
not merely pointwise or in a one-dimensional fibre. -/
theorem tendsto_partialSheetOnFiniteRows (s t : Finset ℤ) (a : TwoIndex → ℂ) :
    Tendsto (fun N => partialSheetOnFiniteRows N t (rectangularRowInput s a)) atTop
      (𝓝 (singularSheetOnFiniteRows t (rectangularRowInput s a))) := by
  have hrows : ∀ y ∈ t, Tendsto
      (fun N => rowLp y (partialReciprocalOperator N (rectangularRowInput s a y))) atTop
      (𝓝 (rowLp y (reciprocalOperator (rectangularRowInput s a y)))) := by
    intro y hy
    have hrow := tendsto_partialReciprocalOperator_finiteSupportVector s
      (fun x => a (sheetPoint x y))
    have hcont := (rowEmbedding y).continuous.tendsto
      (reciprocalOperator (rectangularRowInput s a y))
    exact hcont.comp hrow
  simpa [partialSheetOnFiniteRows, singularSheetOnFiniteRows] using
    tendsto_finsetSum t hrows

end

end DiscreteMikhlin.SingularSheetApproximation
