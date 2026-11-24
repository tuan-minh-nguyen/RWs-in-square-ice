import SquareIce.Analysis.ReciprocalSheetStrongApproximation
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Global orthogonal-row extension of reciprocal-sheet approximation

The finite-row reciprocal-sheet action is extended to the full iterated
`ℓ²` space.  The partial and singular operators are continuous on every
infinite-row input.  Strong approximation is proved for inputs having one
common finite horizontal support and summable squared row `ℓ¹` masses.  The
raw `ℓ¹` masses of the finite cutoffs are separately proved to diverge.
No operator-norm approximation, general-`ℓ²` strong limit, or phase-side
limit is asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetGlobalApproximation

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open SquareIce SquareIce.MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

/-- The Hilbert space of square-summable families of `ℓ²` rows. -/
abbrev RowFamilyLp := lp (fun _ : ℤ => RowLp) 2

private lemma sheetPoint_coordinates' (n : TwoIndex) : sheetPoint (n 0) (n 1) = n := by
  funext i
  fin_cases i <;> rfl

/-- The product parametrization `(row,column) ↦ sheetPoint column row`. -/
private def sheetPairEquiv : (ℤ × ℤ) ≃ TwoIndex where
  toFun p := sheetPoint p.2 p.1
  invFun n := (n 1, n 0)
  left_inv _ := rfl
  right_inv n := sheetPoint_coordinates' n

private lemma summable_pairEntrySq (v : RowFamilyLp) :
    Summable (fun p : ℤ × ℤ => ‖v p.1 p.2‖ ^ 2) := by
  have hrows : ∀ y : ℤ, Summable (fun x : ℤ => ‖v y x‖ ^ 2) := by
    intro y
    simpa using (lp.memℓp (v y)).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hs : Summable (fun y : ℤ => ∑' x : ℤ, ‖v y x‖ ^ 2) := by
    have hv := (lp.memℓp v).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    apply hv.congr
    intro y
    simpa using lp.norm_rpow_eq_tsum
      (p := (2 : ℝ≥0∞)) (by norm_num) (v y)
  exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨hrows, hs⟩

private lemma summable_sheetEntrySq (v : RowFamilyLp) :
    Summable (fun z : TwoIndex => ‖v (z 1) (z 0)‖ ^ 2) := by
  apply sheetPairEquiv.summable_iff.mp
  change Summable (fun p : ℤ × ℤ => ‖v p.1 p.2‖ ^ 2)
  exact summable_pairEntrySq v

/-- Zero-currying is an exact identification of a row family with a sheet. -/
def sheetOfRowFamily (v : RowFamilyLp) : SheetLp := by
  refine ⟨fun z => v (z 1) (z 0), (memℓp_gen_iff
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_⟩
  convert summable_sheetEntrySq v using 1 ; norm_num

@[simp] theorem sheetOfRowFamily_apply (v : RowFamilyLp) (z : TwoIndex) :
    sheetOfRowFamily v z = v (z 1) (z 0) := rfl

private def sheetRow (a : SheetLp) (y : ℤ) : RowLp := by
  refine ⟨fun x => a (sheetPoint x y), ?_⟩
  apply (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
  have ha := (lp.memℓp a).summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hi : Function.Injective (fun x : ℤ => sheetPoint x y) := by
    intro x₁ x₂ h
    have h0 := congrFun h 0
    simpa using h0
  simpa [Function.comp_def] using ha.comp_injective hi

private lemma sheetRow_apply (a : SheetLp) (y x : ℤ) :
    sheetRow a y x = a (sheetPoint x y) := rfl

/-- The inverse row decomposition of an actual sheet vector. -/
def rowFamilyOfSheet (a : SheetLp) : RowFamilyLp := by
  refine ⟨sheetRow a, ?_⟩
  apply (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
  have ha := (lp.memℓp a).summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hp : Summable (fun p : ℤ × ℤ => ‖a (sheetPoint p.2 p.1)‖ ^ 2) := by
    have he := sheetPairEquiv.summable_iff.mpr ha
    change Summable (fun p : ℤ × ℤ => ‖a (sheetPoint p.2 p.1)‖ ^ (2 : ℝ)) at he
    convert he using 1 ; norm_num
  have hsum := ((summable_prod_of_nonneg
    (f := fun p : ℤ × ℤ => ‖a (sheetPoint p.2 p.1)‖ ^ 2)
    (fun _ => sq_nonneg _)).mp hp).2
  have hnat : Summable (fun y : ℤ => ‖sheetRow a y‖ ^ 2) := by
    apply hsum.congr
    intro y
    have hnorm : ‖sheetRow a y‖ ^ 2 = ∑' x : ℤ, ‖sheetRow a y x‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum
        (p := (2 : ℝ≥0∞)) (by norm_num) (sheetRow a y)
    simpa only [sheetRow_apply] using hnorm.symm
  convert hnat using 1 ; norm_num

@[simp] theorem rowFamilyOfSheet_apply (a : SheetLp) (y x : ℤ) :
    rowFamilyOfSheet a y x = a (sheetPoint x y) := rfl

private lemma rowFamilyOfSheet_sheetOfRowFamily (v : RowFamilyLp) :
    rowFamilyOfSheet (sheetOfRowFamily v) = v := by
  apply lp.ext
  funext y
  apply lp.ext
  funext x
  simp only [rowFamilyOfSheet_apply, sheetOfRowFamily_apply]
  rfl

private lemma sheetOfRowFamily_rowFamilyOfSheet (a : SheetLp) :
    sheetOfRowFamily (rowFamilyOfSheet a) = a := by
  apply lp.ext
  funext z
  rw [sheetOfRowFamily_apply, rowFamilyOfSheet_apply, sheetPoint_coordinates']

private lemma norm_sheetOfRowFamily_sq (v : RowFamilyLp) :
    ‖sheetOfRowFamily v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hnorm_sheet : ‖sheetOfRowFamily v‖ ^ 2 =
      ∑' z : TwoIndex, ‖v (z 1) (z 0)‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum
      (p := (2 : ℝ≥0∞)) (by norm_num) (sheetOfRowFamily v)
  have hnorm_rows : ‖v‖ ^ 2 = ∑' y : ℤ, ‖v y‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum
      (p := (2 : ℝ≥0∞)) (by norm_num) v
  rw [hnorm_sheet, hnorm_rows]
  calc
    (∑' z : TwoIndex, ‖v (z 1) (z 0)‖ ^ 2) =
        ∑' p : ℤ × ℤ, ‖v p.1 p.2‖ ^ 2 := by
      have he := sheetPairEquiv.tsum_eq (fun z : TwoIndex => ‖v (z 1) (z 0)‖ ^ 2)
      change (∑' p : ℤ × ℤ, ‖v p.1 p.2‖ ^ 2) =
        ∑' z : TwoIndex, ‖v (z 1) (z 0)‖ ^ 2 at he
      exact he.symm
    _ = ∑' y : ℤ, ∑' x : ℤ, ‖v y x‖ ^ 2 := (summable_pairEntrySq v).tsum_prod
    _ = ∑' y : ℤ, ‖v y‖ ^ 2 := by
      apply tsum_congr
      intro y
      symm
      simpa using lp.norm_rpow_eq_tsum
        (p := (2 : ℝ≥0∞)) (by norm_num) (v y)

/-- The exact complex linear isometry between the iterated-row and sheet models. -/
def sheetRowEquiv : RowFamilyLp ≃ₗᵢ[ℂ] SheetLp where
  toFun := sheetOfRowFamily
  invFun := rowFamilyOfSheet
  left_inv := rowFamilyOfSheet_sheetOfRowFamily
  right_inv := sheetOfRowFamily_rowFamilyOfSheet
  map_add' u v := by
    apply lp.ext
    funext z
    simp only [sheetOfRowFamily_apply, lp.coeFn_add, Pi.add_apply]
  map_smul' c v := by
    apply lp.ext
    funext z
    simp only [sheetOfRowFamily_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact norm_sheetOfRowFamily_sq v

@[simp] theorem sheetRowEquiv_apply (v : RowFamilyLp) :
    sheetRowEquiv v = sheetOfRowFamily v := rfl

@[simp] theorem sheetRowEquiv_symm_apply (a : SheetLp) :
    sheetRowEquiv.symm a = rowFamilyOfSheet a := rfl

/-- The one-dimensional Fourier-symbol error tends to zero in circle `L²`. -/
private lemma tendsto_symbolError :
    Tendsto (fun N => ‖truncatedSawtoothL2 N - singularSawtoothL2‖) atTop (𝓝 0) := by
  have hcoe : (singularSawtoothL2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      singularMultiplierCircle := by
    unfold singularSawtoothL2
    exact MemLp.coeFn_toLp _
  have hc : ∀ n : ℤ, fourierCoeff (⇑singularSawtoothL2) n =
      (reciprocalKernel n : ℂ) := by
    intro n
    calc
      fourierCoeff (⇑singularSawtoothL2) n = fourierCoeff singularMultiplierCircle n :=
        congrFun (fourierCoeff_congr_ae hcoe) n
      _ = (reciprocalKernel n : ℂ) := by
        change fourierCoeff (AddCircle.liftIoc 1 0 sawtoothBase) n = _
        rw [fourierCoeff_liftIoc_eq]
        have h := periodicKernel_singularSawtooth n
        rw [periodicKernel_singularSawtooth_eq_base] at h
        simpa only [periodicKernel, zero_add] using h
  have hsum : HasSum (fun n : ℤ => (reciprocalKernel n : ℂ) • fourierLp 2 n)
      singularSawtoothL2 := by
    have h := hasSum_fourier_series_L2 singularSawtoothL2
    simp_rw [hc] at h
    exact h
  have hwindow : Tendsto frequencyWindow atTop atTop := by
    exact Finset.tendsto_Icc_neg (R := ℤ)
  have htrunc : Tendsto truncatedSawtoothL2 atTop (𝓝 singularSawtoothL2) := by
    change Tendsto (fun N => ∑ n ∈ frequencyWindow N,
      (reciprocalKernel n : ℂ) • fourierLp 2 n) atTop (𝓝 singularSawtoothL2)
    simpa only [Function.comp_def] using hsum.comp hwindow
  have hdiff : Tendsto (fun N => truncatedSawtoothL2 N - singularSawtoothL2) atTop
      (𝓝 0) := by
    simpa using htrunc.sub_const singularSawtoothL2
  simpa using hdiff.norm

/-- The exact raw cutoff masses diverge, despite the strong row approximation. -/
theorem tendsto_truncatedSheetMass_atTop :
    Tendsto (fun N => ∑' n : TwoIndex, ‖truncatedSheetKernel N n‖) atTop atTop := by
  let e : ℕ ↪ ℤ :=
    ⟨fun n => (n : ℤ) + 1, by
      intro m n h
      have hmn : (m : ℤ) = (n : ℤ) := by dsimp at h; omega
      exact_mod_cast hmn⟩
  have hle : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1)) ≤
        ∑' z : TwoIndex, ‖truncatedSheetKernel N z‖ := by
    intro N
    rw [tsum_norm_truncatedSheetKernel]
    have hsubset : (Finset.range N).map e ⊆ frequencyWindow N := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨n, hn, rfl⟩
      have hnN : n < N := Finset.mem_range.mp hn
      simp only [frequencyWindow, Finset.mem_Icc]
      change -(N : ℤ) ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ (N : ℤ)
      omega
    calc
      (∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1)) =
          ∑ n ∈ Finset.range N, ‖(reciprocalKernel (e n) : ℂ)‖ := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnz : e n ≠ 0 := by
          change (n : ℤ) + 1 ≠ 0
          omega
        rw [reciprocalKernel_of_ne_zero hnz, Complex.norm_real, Real.norm_eq_abs]
        have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have he : ((e n : ℤ) : ℝ) = (n : ℝ) + 1 := by
          change (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1
          push_cast
          rfl
        rw [he, abs_of_pos (inv_pos.mpr hp), one_div]
      _ = ∑ z ∈ (Finset.range N).map e, ‖(reciprocalKernel z : ℂ)‖ := by
        symm
        exact Finset.sum_map _ _ _
      _ ≤ ∑ z ∈ frequencyWindow N, ‖(reciprocalKernel z : ℂ)‖ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun _ _ _ => norm_nonneg _)
  exact tendsto_atTop_mono hle Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Apply one continuous row operator uniformly to an arbitrary row family.
Its uniform bound is simply the bound of the supplied operator; no bound
uniform in a cutoff is asserted. -/
private def rowFamilyMap (T : RowLp →L[ℂ] RowLp) : RowFamilyLp →L[ℂ] RowFamilyLp :=
  lp.mapCLM 2 (fun _ : ℤ => T) (norm_nonneg _) (fun _ => le_rfl)

private lemma rowFamilyMap_apply (T : RowLp →L[ℂ] RowLp)
    (v : RowFamilyLp) (y : ℤ) : rowFamilyMap T v y = T (v y) := rfl

private def partialRowFamilyOperator (N : ℕ) : RowFamilyLp →L[ℂ] RowFamilyLp :=
  rowFamilyMap (partialReciprocalOperator N)

private def singularRowFamilyOperator : RowFamilyLp →L[ℂ] RowFamilyLp :=
  rowFamilyMap reciprocalOperator

/-- The sharp cutoff acting continuously on every sheet vector, with no
finite-row or finite-support restriction. -/
def partialGlobalSheetOperator (N : ℕ) : SheetLp →L[ℂ] SheetLp :=
  sheetRowEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((partialRowFamilyOperator N).comp
      sheetRowEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The actual untruncated reciprocal action on every sheet vector. -/
def singularGlobalSheetOperator : SheetLp →L[ℂ] SheetLp :=
  sheetRowEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (singularRowFamilyOperator.comp
      sheetRowEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma partialGlobalSheetOperator_sheetOfRowFamily (N : ℕ) (v : RowFamilyLp) :
    partialGlobalSheetOperator N (sheetOfRowFamily v) =
      sheetOfRowFamily (partialRowFamilyOperator N v) := by
  change sheetOfRowFamily (partialRowFamilyOperator N
    (rowFamilyOfSheet (sheetOfRowFamily v))) = _
  rw [rowFamilyOfSheet_sheetOfRowFamily]

private lemma singularGlobalSheetOperator_sheetOfRowFamily (v : RowFamilyLp) :
    singularGlobalSheetOperator (sheetOfRowFamily v) =
      sheetOfRowFamily (singularRowFamilyOperator v) := by
  change sheetOfRowFamily (singularRowFamilyOperator
    (rowFamilyOfSheet (sheetOfRowFamily v))) = _
  rw [rowFamilyOfSheet_sheetOfRowFamily]

/-- Pointwise formula for the global cutoff on an arbitrary sheet vector. -/
theorem partialGlobalSheetOperator_apply (N : ℕ) (a : SheetLp) (z : TwoIndex) :
    partialGlobalSheetOperator N a z =
      partialReciprocalOperator N (rowFamilyOfSheet a (z 1)) (z 0) := rfl

/-- Pointwise formula for the global untruncated action. -/
theorem singularGlobalSheetOperator_apply (a : SheetLp) (z : TwoIndex) :
    singularGlobalSheetOperator a z =
      reciprocalOperator (rowFamilyOfSheet a (z 1)) (z 0) := rfl

/-- The `ℓ¹` mass of one horizontal row of a rectangular input. -/
def rowL1Mass (s : Finset ℤ) (a : TwoIndex → ℂ) (y : ℤ) : ℝ :=
  ∑ x ∈ s, ‖a (sheetPoint x y)‖

/-- The square-summable row-`ℓ¹` energy used by the global error bound. -/
def globalRowL1Energy (s : Finset ℤ) (a : TwoIndex → ℂ) : ℝ :=
  ∑' y : ℤ, rowL1Mass s a y ^ 2

/-- An infinite-row rectangular input under the exact square-summability
premise on its row `ℓ¹` masses. -/
def rectangularRowFamily (s : Finset ℤ) (a : TwoIndex → ℂ)
    (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) : RowFamilyLp := by
  refine ⟨rectangularRowInput s a, (memℓp_gen_iff
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_⟩
  have hnat : Summable (fun y : ℤ => ‖rectangularRowInput s a y‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun y => ?_) h
    rw [show ‖rectangularRowInput s a y‖ ^ 2 =
      ∑ x ∈ s, ‖a (sheetPoint x y)‖ ^ 2 from norm_finiteSupportVector_sq _ _]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  convert hnat using 1 ; norm_num

@[simp] theorem rectangularRowFamily_apply (s : Finset ℤ) (a : TwoIndex → ℂ)
    (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) (y : ℤ) :
    rectangularRowFamily s a h y = rectangularRowInput s a y := rfl

private lemma norm_rowFamilyError_sq (N : ℕ) (v : RowFamilyLp) :
    ‖partialRowFamilyOperator N v - singularRowFamilyOperator v‖ ^ 2 =
      ∑' y : ℤ, ‖partialReciprocalOperator N (v y) - reciprocalOperator (v y)‖ ^ 2 := by
  calc
    ‖partialRowFamilyOperator N v - singularRowFamilyOperator v‖ ^ 2 =
        ∑' y : ℤ, ‖(partialRowFamilyOperator N v - singularRowFamilyOperator v) y‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum
        (p := (2 : ℝ≥0∞)) (by norm_num)
        (partialRowFamilyOperator N v - singularRowFamilyOperator v)
    _ = ∑' y : ℤ, ‖partialReciprocalOperator N (v y) - reciprocalOperator (v y)‖ ^ 2 := by
      apply tsum_congr
      intro y
      rfl

/-- Quantitative strong error on a rectangular infinite-row input. -/
theorem norm_partialGlobalSheet_sub_singular_le (N : ℕ) (s : Finset ℤ)
    (a : TwoIndex → ℂ) (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) :
    ‖partialGlobalSheetOperator N (sheetOfRowFamily (rectangularRowFamily s a h)) -
        singularGlobalSheetOperator (sheetOfRowFamily (rectangularRowFamily s a h))‖ ≤
      Real.sqrt (globalRowL1Energy s a) *
        ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
  let e : ℝ := ‖truncatedSawtoothL2 N - singularSawtoothL2‖
  have he : 0 ≤ e := norm_nonneg _
  have hmajor : Summable (fun y : ℤ => rowL1Mass s a y ^ 2 * e ^ 2) := h.mul_right _
  have herr : Summable (fun y : ℤ =>
      ‖partialReciprocalOperator N (rectangularRowInput s a y) -
        reciprocalOperator (rectangularRowInput s a y)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun y => ?_) hmajor
    rw [← mul_pow]
    have hm : 0 ≤ rowL1Mass s a y := by unfold rowL1Mass; positivity
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm he)).mpr
    exact norm_partialReciprocalOperator_sub_finiteSupportVector_le N s
      (fun x => a (sheetPoint x y))
  have hsquare : ‖partialRowFamilyOperator N (rectangularRowFamily s a h) -
      singularRowFamilyOperator (rectangularRowFamily s a h)‖ ^ 2 ≤
        globalRowL1Energy s a * e ^ 2 := by
    rw [norm_rowFamilyError_sq]
    calc
      (∑' y : ℤ, ‖partialReciprocalOperator N (rectangularRowFamily s a h y) -
          reciprocalOperator (rectangularRowFamily s a h y)‖ ^ 2) ≤
          ∑' y : ℤ, rowL1Mass s a y ^ 2 * e ^ 2 := by
        apply Summable.tsum_le_tsum (fun y => ?_) herr hmajor
        rw [← mul_pow]
        have hm : 0 ≤ rowL1Mass s a y := by unfold rowL1Mass; positivity
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm he)).mpr
        exact norm_partialReciprocalOperator_sub_finiteSupportVector_le N s
          (fun x => a (sheetPoint x y))
      _ = globalRowL1Energy s a * e ^ 2 := by
        rw [globalRowL1Energy, tsum_mul_right]
  have hrewrite :
      partialGlobalSheetOperator N (sheetOfRowFamily (rectangularRowFamily s a h)) -
          singularGlobalSheetOperator (sheetOfRowFamily (rectangularRowFamily s a h)) =
        sheetRowEquiv (partialRowFamilyOperator N (rectangularRowFamily s a h) -
          singularRowFamilyOperator (rectangularRowFamily s a h)) := by
    rw [partialGlobalSheetOperator_sheetOfRowFamily,
      singularGlobalSheetOperator_sheetOfRowFamily]
    exact (sheetRowEquiv.map_sub _ _).symm
  rw [hrewrite, sheetRowEquiv.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) he)).mp
  calc
    ‖partialRowFamilyOperator N (rectangularRowFamily s a h) -
        singularRowFamilyOperator (rectangularRowFamily s a h)‖ ^ 2 ≤
        globalRowL1Energy s a * e ^ 2 := hsquare
    _ = (Real.sqrt (globalRowL1Energy s a) * e) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt]
      exact tsum_nonneg (fun _ => sq_nonneg _)

/-- **Strong approximation on an arbitrary orthogonal-row family with
summable rectangular `ℓ¹` energy.**  The limit is in genuine sheet `ℓ²`. -/
theorem tendsto_partialGlobalSheet_rectangular (s : Finset ℤ) (a : TwoIndex → ℂ)
    (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) :
    Tendsto (fun N => partialGlobalSheetOperator N
      (sheetOfRowFamily (rectangularRowFamily s a h))) atTop
      (𝓝 (singularGlobalSheetOperator (sheetOfRowFamily (rectangularRowFamily s a h)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun N => norm_nonneg _)
    (fun N => norm_partialGlobalSheet_sub_singular_le N s a h)
  have hprod := (tendsto_const_nhds (x := Real.sqrt (globalRowL1Energy s a))).mul
    tendsto_symbolError
  simpa using hprod

end

end DiscreteMikhlin.SingularSheetGlobalApproximation
