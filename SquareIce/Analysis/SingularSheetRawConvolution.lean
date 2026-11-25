import SquareIce.Analysis.SingularSheetRawStrongApproximation

/-!
# The non-summable reciprocal sheet as a raw `L²` convolution

Although the reciprocal sheet kernel is not in `ℓ¹`, it is in `ℓ²`.  Hence
Cauchy--Schwarz makes its product with every raw `L²` vector absolutely
summable at each output site.  The resulting series is exactly the global
singular sheet operator transported to raw `L²`; no finite-support or
bounded-row-energy restriction is needed.

This is a raw pointwise representation only.  It does not assert augmented-
action transference, an operator-norm approximation, or a general Mikhlin
theorem.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawConvolution

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetGlobalApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawStrongApproximation
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated

noncomputable section

private lemma summable_reciprocalKernel_sq :
    Summable (fun n : ℤ => ‖(reciprocalKernel n : ℂ)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg ‖(reciprocalKernel n : ℂ)‖)
    (fun n => ?_) (summable_intQuadraticTail 0)
  rw [intQuadraticTail]
  simp only [Nat.zero_le, ↓reduceIte]
  by_cases hn : n = 0
  · simp [hn]
  · rw [reciprocalKernel_of_ne_zero hn]
    simp [inv_pow, sq_abs]

private lemma summable_reciprocalSheetKernel_sq :
    Summable (fun z : TwoIndex => ‖reciprocalSheetKernel z‖ ^ 2) := by
  let i : ℤ → TwoIndex := fun x => sheetPoint x 0
  have hi : Function.Injective i := by
    intro x y hxy
    have h := congrFun hxy 0
    simpa [i] using h
  have hzero : ∀ z ∉ Set.range i,
      (fun z : TwoIndex => ‖reciprocalSheetKernel z‖ ^ 2) z = 0 := by
    intro z hz
    by_cases hz1 : z 1 = 0
    · exfalso
      apply hz
      refine ⟨z 0, ?_⟩
      funext j
      fin_cases j <;> simp [i, sheetPoint, hz1]
    · simp [reciprocalSheetKernel, hz1]
  apply (hi.summable_iff hzero).mp
  simpa [Function.comp_def, i, reciprocalSheetKernel, sheetPoint] using
    summable_reciprocalKernel_sq

/-- The reciprocal sheet as a genuine two-dimensional `ℓ²` vector. -/
private def reciprocalSheetL2 : SheetLp := by
  refine ⟨reciprocalSheetKernel, (memℓp_gen_iff
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_⟩
  convert summable_reciprocalSheetKernel_sq using 1 ; norm_num

private lemma summable_shiftedReciprocalSheetKernel_sq (n : TwoIndex) :
    Summable (fun m : TwoIndex => ‖reciprocalSheetKernel (n - m)‖ ^ 2) := by
  have h := (Equiv.subLeft n).summable_iff
    (f := fun z : TwoIndex => ‖reciprocalSheetKernel z‖ ^ 2)
  exact h.mpr summable_reciprocalSheetKernel_sq

/-- Every translate of the reciprocal sheet is an `ℓ²` vector. -/
private def shiftedReciprocalSheetL2 (n : TwoIndex) : SheetLp := by
  refine ⟨fun m => reciprocalSheetKernel (n - m), (memℓp_gen_iff
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_⟩
  convert summable_shiftedReciprocalSheetKernel_sq n using 1 ; norm_num

/-- **Absolute convergence at every output site.**  The untruncated kernel is
not `ℓ¹`, but its shift and the raw input are both `ℓ²`, so Hölder applies. -/
theorem summable_norm_rawReciprocalSheetConvolution (v : RawLp 2) (n : TwoIndex) :
    Summable (fun m : TwoIndex => ‖reciprocalSheetKernel (n - m) * v m‖) := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := lp.summable_mul hpq (shiftedReciprocalSheetL2 n) (rawToSheet v)
  apply h.congr
  intro m
  rw [norm_mul]
  rfl

/-- The raw convolution products themselves converge, not merely their squared
quantities or finite rectangular truncations. -/
theorem summable_rawReciprocalSheetConvolution (v : RawLp 2) (n : TwoIndex) :
    Summable (fun m : TwoIndex => reciprocalSheetKernel (n - m) * v m) :=
  (summable_norm_rawReciprocalSheetConvolution v n).of_norm

private theorem singularGlobalSheetOperator_single (n m : TwoIndex) :
    singularGlobalSheetOperator (lp.single 2 m (1 : ℂ)) n =
      reciprocalSheetKernel (n - m) := by
  rw [singularGlobalSheetOperator_apply]
  have hrow : rowFamilyOfSheet (lp.single 2 m (1 : ℂ)) (n 1) =
      if n 1 = m 1 then lp.single 2 (m 0) (1 : ℂ) else 0 := by
    apply lp.ext
    funext x
    by_cases hn : n 1 = m 1
    · rw [if_pos hn]
      have heq : sheetPoint x (n 1) = m ↔ x = m 0 := by
        constructor
        · intro h
          have h0 := congrFun h 0
          simpa [sheetPoint] using h0
        · intro hx
          subst x
          funext i
          fin_cases i <;> simp [sheetPoint, hn]
      simp [rowFamilyOfSheet_apply, lp.single_apply, Pi.single_apply, heq]
    · rw [if_neg hn]
      have hne : sheetPoint x (n 1) ≠ m := by
        intro h
        have h1 := congrFun h 1
        exact hn (by simpa [sheetPoint] using h1)
      simp [rowFamilyOfSheet_apply, lp.single_apply, hne]
  rw [hrow]
  by_cases hn : n 1 = m 1
  · rw [if_pos hn, reciprocalOperator_single]
    simp [reciprocalSheetKernel, hn]
  · simp [reciprocalSheetKernel, hn, sub_ne_zero.mpr hn]

private theorem kernelConvolution_reciprocalSheetKernel_eq (a : SheetLp)
    (n : TwoIndex) :
    kernelConvolution reciprocalSheetKernel (fun m => a m) n =
      singularGlobalSheetOperator a n := by
  let T := singularGlobalSheetOperator
  have ha : HasSum (fun m : TwoIndex => lp.single 2 m (a m)) a :=
    lp.hasSum_single (by norm_num) a
  have hT : HasSum (fun m => T (lp.single 2 m (a m))) (T a) :=
    ha.map T T.continuous
  have hEval : HasSum
      (fun m => lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
        (T (lp.single 2 m (a m))))
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a)) :=
    hT.map (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n)
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n).continuous
  calc
    kernelConvolution reciprocalSheetKernel (fun m => a m) n =
        ∑' m : TwoIndex, lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
          (T (lp.single 2 m (a m))) := by
      apply tsum_congr
      intro m
      change reciprocalSheetKernel (n - m) * a m =
        lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T (lp.single 2 m (a m)))
      have hs : lp.single (E := fun _ : TwoIndex => ℂ) 2 m (a m) =
          a m • lp.single (E := fun _ : TwoIndex => ℂ) 2 m (1 : ℂ) := by
        simpa using lp.single_smul (E := fun _ : TwoIndex => ℂ) 2 m (a m) (1 : ℂ)
      rw [hs, map_smul]
      change reciprocalSheetKernel (n - m) * a m =
        a m * singularGlobalSheetOperator (lp.single 2 m (1 : ℂ)) n
      rw [singularGlobalSheetOperator_single, mul_comm]
    _ = T a n := hEval.tsum_eq

/-- **The non-summable reciprocal sheet is a pointwise raw `L²` convolution.**
The displayed `tsum` is the literal two-dimensional kernel convolution, and it
is available for every raw `L²` vector and every output site. -/
theorem rawSingularGlobalSheetOperator_eq_kernelConvolution (v : RawLp 2)
    (n : TwoIndex) :
    rawSingularGlobalSheetOperator v n =
      kernelConvolution reciprocalSheetKernel (fun m => v m) n := by
  calc
    rawSingularGlobalSheetOperator v n =
        rawSingularGlobalSheetOperator (sheetToRaw (rawToSheet v)) n := by
      rw [sheetToRaw_rawToSheet]
    _ = sheetToRaw (singularGlobalSheetOperator (rawToSheet v)) n := by
      rw [rawSingularGlobalSheetOperator_sheetToRaw]
    _ = singularGlobalSheetOperator (rawToSheet v) n := sheetToRaw_apply _ _
    _ = kernelConvolution reciprocalSheetKernel (fun m => v m) n := by
      simpa only [rawToSheet_apply] using
        (kernelConvolution_reciprocalSheetKernel_eq (rawToSheet v) n).symm

end

end DiscreteMikhlin.SingularSheetRawConvolution
