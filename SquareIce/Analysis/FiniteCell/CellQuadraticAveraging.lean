import SquareIce.Analysis.FiniteCell.CellCutoffMoment
import Mathlib.MeasureTheory.Function.L2Space

/-! # Expected quadratic energies with slowly varying cell data -/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory InnerProductSpace
open scoped BigOperators InnerProductSpace ENNReal

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The expected pairing with a random linear operator is controlled by its
second moment and the fourth moments of the two data. -/
theorem integral_inner_operator_bound
    {A : Ω → E →L[ℝ] E} {u v : Ω → E}
    (hA : MemLp A 2 μ) (hu : MemLp u 4 μ) (hv : MemLp v 4 μ) :
    Integrable (fun ω => inner ℝ (u ω) (A ω (v ω))) μ ∧
      |∫ ω, inner ℝ (u ω) (A ω (v ω)) ∂μ| ≤
        lpNorm A 2 μ * lpNorm u 4 μ * lpNorm v 4 μ := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderSame (p := 4) (q := 2) (by norm_num) (by norm_num)
  let _ : ENNReal.HolderTriple 2 2 1 := holderSame (p := 2) (q := 1) (by norm_num) (by norm_num)
  let f (ω : Ω) := inner ℝ (u ω) (A ω (v ω))
  let g (ω : Ω) := ‖u ω‖ * ‖v ω‖
  let h (ω : Ω) := ‖A ω‖
  have hg : MemLp g 2 μ := hv.norm.mul' hu.norm
  have hh : MemLp h 2 μ := hA.norm
  have hmul : MemLp (h * g) 1 μ := hg.mul hh
  have hgI := hmul.integrable (le_refl 1)
  let ev : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E).flip
  have hmeas : AEStronglyMeasurable f μ := hu.aestronglyMeasurable.inner
    (ev.aestronglyMeasurable_comp₂ hA.aestronglyMeasurable hv.aestronglyMeasurable)
  have hle (ω : Ω) : ‖f ω‖ ≤ (h * g) ω := by
    dsimp only [f, h, g, Pi.mul_apply]
    have hi := norm_inner_le_norm (𝕜 := ℝ) (u ω) (A ω (v ω))
    refine hi.trans ((mul_le_mul_of_nonneg_left ((A ω).le_opNorm (v ω)) (norm_nonneg _)).trans_eq ?_)
    ring
  have hf : Integrable f μ := hgI.mono' hmeas (ae_of_all μ hle)
  refine ⟨hf, ?_⟩
  change |∫ ω, f ω ∂μ| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω, ‖f ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (h * g) ω ∂μ := integral_mono hf.norm hgI hle
    _ = lpNorm (h * g) 1 μ := by
      rw [lpNorm_one_eq_integral_norm hmul.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with ω
      exact (Real.norm_of_nonneg (by dsimp only [h, g, Pi.mul_apply]; positivity)).symm
    _ ≤ lpNorm h 2 μ * lpNorm g 2 μ := lpNorm_mul_le hh hg
    _ ≤ _ := by
      have H : lpNorm g 2 μ ≤ lpNorm u 4 μ * lpNorm v 4 μ := by
        simpa only [g, Pi.mul_def, lpNorm_norm hu.aestronglyMeasurable,
          lpNorm_norm hv.aestronglyMeasurable] using lpNorm_mul_le hu.norm hv.norm (r := 2)
      have he : lpNorm h 2 μ = lpNorm A 2 μ := lpNorm_norm hA.aestronglyMeasurable _
      rw [he, mul_assoc]
      exact mul_le_mul_of_nonneg_left H lpNorm_nonneg

/-- In a block of cells, averaging the matrices controls the energy against
one common datum. The fourth moments of the datum differences control the
error of using the original data in each cell. -/
theorem abs_integral_averaged_quadratic_le
    {ι : Type*} (J : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hsum : ∑ i ∈ J, w i = 1) (A : ι → Ω → E →L[ℝ] E)
    (z : Ω → E) (Z : ι → Ω → E)
    {C M ε d : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hz : MemLp z 4 μ) (hzM : lpNorm z 4 μ ≤ M)
    (hZ : ∀ i ∈ J, MemLp (Z i) 4 μ)
    (hZM : ∀ i ∈ J, lpNorm (Z i) 4 μ ≤ M)
    (hclose : ∀ i ∈ J, lpNorm (Z i - z) 4 μ ≤ ε)
    (hA : ∀ i ∈ J, MemLp (A i) 2 μ)
    (hAC : ∀ i ∈ J, lpNorm (A i) 2 μ ≤ C)
    (hmean : lpNorm (fun ω => ∑ i ∈ J, w i • A i ω) 2 μ ≤ d) :
    |∫ ω, ∑ i ∈ J, w i * inner ℝ (Z i ω) (A i ω (Z i ω)) ∂μ| ≤
      d * M ^ 2 + 2 * C * M * ε := by
  let B (ω : Ω) := ∑ i ∈ J, w i • A i ω
  have hB : MemLp B 2 μ := by
    exact memLp_finsetSum J (f := fun i ω => w i • A i ω)
      (fun i hi => (hA i hi).const_smul (w i))
  have hBd : 0 ≤ d := lpNorm_nonneg.trans hmean
  have h₀ := integral_inner_operator_bound hB hz hz
  let P (i : ι) (ω : Ω) := inner ℝ ((Z i - z) ω) (A i ω (Z i ω))
  let Q (i : ι) (ω : Ω) := inner ℝ (z ω) (A i ω ((Z i - z) ω))
  have hP (i : ι) (hi : i ∈ J) := integral_inner_operator_bound (hA i hi) ((hZ i hi).sub hz) (hZ i hi)
  have hQ (i : ι) (hi : i ∈ J) := integral_inner_operator_bound (hA i hi) hz ((hZ i hi).sub hz)
  have he (ω : Ω) :
      (∑ i ∈ J, w i * inner ℝ (Z i ω) (A i ω (Z i ω))) =
        inner ℝ (z ω) (B ω (z ω)) + ∑ i ∈ J, w i * (P i ω + Q i ω) := by
    simp only [B, sum_apply, smul_apply, inner_sum,
      real_inner_smul_right, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [P, Q, Pi.sub_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  have hPQ : Integrable (fun ω => ∑ i ∈ J, w i * (P i ω + Q i ω)) μ :=
    integrable_finsetSum J fun i hi => ((hP i hi).1.add (hQ i hi).1).const_mul _
  simp_rw [he]
  rw [integral_add h₀.1 hPQ,
    integral_finsetSum J (f := fun i ω => w i * (P i ω + Q i ω))
      (fun i hi => ((hP i hi).1.add (hQ i hi).1).const_mul _)]
  refine (abs_add_le _ _).trans ?_
  apply add_le_add
  · refine h₀.2.trans ?_
    calc
      _ ≤ d * M * M := by gcongr <;> exact lpNorm_nonneg
      _ = _ := by ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ J, w i * (2 * C * M * ε) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [integral_const_mul, integral_add (hP i hi).1 (hQ i hi).1, abs_mul, abs_of_nonneg (hw i hi)]
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        refine (abs_add_le _ _).trans ((add_le_add (hP i hi).2 (hQ i hi).2).trans ?_)
        calc
          _ ≤ C * ε * M + C * M * ε := by
            gcongr <;> first
            | exact lpNorm_nonneg
            | exact hAC i hi
            | exact hclose i hi
            | exact hZM i hi
          _ = _ := by ring
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

end
end SquareIce.FiniteCell.ShortInterval
