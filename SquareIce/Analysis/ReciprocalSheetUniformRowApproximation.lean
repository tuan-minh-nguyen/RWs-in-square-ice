import SquareIce.Analysis.ReciprocalSheetGlobalRowApproximation

/-!
# Uniform reciprocal-sheet approximation at bounded global row energy

The global rectangular-sheet approximation is uniform over every indexed
family having one common bound on its square-summable horizontal-row `ℓ¹`
energy.  The supports and inputs may vary with the index.  We prove both an
explicit common error bound and an explicit common pairwise Cauchy bound,
then package their eventual forms.  No raw cutoff mass is used as an error
constant; those masses are independently known to diverge.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetUniformApproximation

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetGlobalApproximation
open SquareIce SquareIce.MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

/-- The actual sheet input associated with a finite-horizontal-support,
square-summable row family.  The summability proof is retained in the type. -/
def rectangularGlobalSheetInput (s : Finset ℤ) (a : TwoIndex → ℂ)
    (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) : SheetLp :=
  sheetOfRowFamily (rectangularRowFamily s a h)

@[simp] theorem rectangularGlobalSheetInput_apply (s : Finset ℤ)
    (a : TwoIndex → ℂ)
    (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) (z : TwoIndex) :
    rectangularGlobalSheetInput s a h z =
      if z 0 ∈ s then a z else 0 := by
  change rectangularRowInput s a (z 1) (z 0) = _
  rw [rectangularRowInput, finiteSupportVector_apply]
  have hz : sheetPoint (z 0) (z 1) = z := by
    funext j
    fin_cases j <;> rfl
  simp only [hz]

/-- A common energy bound upgrades the quantitative global error estimate to
an arbitrary indexed family.  Its finite supports need not be common. -/
theorem norm_partialGlobalSheet_sub_singular_le_of_energy_le
    {ι : Type*} (s : ι → Finset ℤ) (a : ι → TwoIndex → ℂ)
    (h : ∀ i, Summable (fun y : ℤ => rowL1Mass (s i) (a i) y ^ 2))
    (E : ℝ) (hE : ∀ i, globalRowL1Energy (s i) (a i) ≤ E) (N : ℕ) (i : ι) :
    ‖partialGlobalSheetOperator N (rectangularGlobalSheetInput (s i) (a i) (h i)) -
        singularGlobalSheetOperator (rectangularGlobalSheetInput (s i) (a i) (h i))‖ ≤
      Real.sqrt E * ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
  exact (norm_partialGlobalSheet_sub_singular_le N (s i) (a i) (h i)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hE i)) (norm_nonneg _))

/-- The same family has an explicit common pairwise Cauchy estimate. -/
theorem norm_partialGlobalSheet_sub_partialGlobalSheet_le_of_energy_le
    {ι : Type*} (s : ι → Finset ℤ) (a : ι → TwoIndex → ℂ)
    (h : ∀ i, Summable (fun y : ℤ => rowL1Mass (s i) (a i) y ^ 2))
    (E : ℝ) (hE : ∀ i, globalRowL1Energy (s i) (a i) ≤ E)
    (M N : ℕ) (i : ι) :
    ‖partialGlobalSheetOperator M (rectangularGlobalSheetInput (s i) (a i) (h i)) -
        partialGlobalSheetOperator N (rectangularGlobalSheetInput (s i) (a i) (h i))‖ ≤
      Real.sqrt E * (‖truncatedSawtoothL2 M - singularSawtoothL2‖ +
        ‖truncatedSawtoothL2 N - singularSawtoothL2‖) := by
  let x := rectangularGlobalSheetInput (s i) (a i) (h i)
  have hM := norm_partialGlobalSheet_sub_singular_le_of_energy_le s a h E hE M i
  have hN := norm_partialGlobalSheet_sub_singular_le_of_energy_le s a h E hE N i
  change ‖partialGlobalSheetOperator M x - partialGlobalSheetOperator N x‖ ≤ _
  calc
    ‖partialGlobalSheetOperator M x - partialGlobalSheetOperator N x‖ =
        ‖(partialGlobalSheetOperator M x - singularGlobalSheetOperator x) -
          (partialGlobalSheetOperator N x - singularGlobalSheetOperator x)‖ := by
            congr 1
            abel
    _ ≤ ‖partialGlobalSheetOperator M x - singularGlobalSheetOperator x‖ +
        ‖partialGlobalSheetOperator N x - singularGlobalSheetOperator x‖ :=
      norm_sub_le _ _
    _ ≤ Real.sqrt E * ‖truncatedSawtoothL2 M - singularSawtoothL2‖ +
        Real.sqrt E * ‖truncatedSawtoothL2 N - singularSawtoothL2‖ :=
      add_le_add hM hN
    _ = Real.sqrt E * (‖truncatedSawtoothL2 M - singularSawtoothL2‖ +
        ‖truncatedSawtoothL2 N - singularSawtoothL2‖) := by ring

/-- The one-dimensional circle-`L²` symbol errors tend to zero.  This proof
uses the Fourier series directly; it makes no `ℓ¹` summability assertion. -/
private lemma tendsto_symbolError_norm :
    Tendsto (fun N => ‖truncatedSawtoothL2 N - singularSawtoothL2‖)
      atTop (𝓝 0) := by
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
        have hk := periodicKernel_singularSawtooth n
        rw [periodicKernel_singularSawtooth_eq_base] at hk
        simpa only [periodicKernel, zero_add] using hk
  have hsum : HasSum (fun n : ℤ => (reciprocalKernel n : ℂ) • fourierLp 2 n)
      singularSawtoothL2 := by
    have hs := hasSum_fourier_series_L2 singularSawtoothL2
    simp_rw [hc] at hs
    exact hs
  have hwindow : Tendsto frequencyWindow atTop atTop :=
    Finset.tendsto_Icc_neg (R := ℤ)
  have htrunc : Tendsto truncatedSawtoothL2 atTop (𝓝 singularSawtoothL2) := by
    change Tendsto (fun N => ∑ n ∈ frequencyWindow N,
      (reciprocalKernel n : ℂ) • fourierLp 2 n) atTop (𝓝 singularSawtoothL2)
    simpa only [Function.comp_def] using hsum.comp hwindow
  have hdiff : Tendsto (fun N => truncatedSawtoothL2 N - singularSawtoothL2)
      atTop (𝓝 0) := by
    simpa using htrunc.sub_const singularSawtoothL2
  simpa using hdiff.norm

/-- Eventual common approximation error for the whole bounded-energy family. -/
theorem exists_uniform_partialGlobalSheet_approximation_of_energy_le
    {ι : Type*} (s : ι → Finset ℤ) (a : ι → TwoIndex → ℂ)
    (h : ∀ i, Summable (fun y : ℤ => rowL1Mass (s i) (a i) y ^ 2))
    (E : ℝ) (hE : ∀ i, globalRowL1Energy (s i) (a i) ≤ E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i,
      ‖partialGlobalSheetOperator N (rectangularGlobalSheetInput (s i) (a i) (h i)) -
        singularGlobalSheetOperator (rectangularGlobalSheetInput (s i) (a i) (h i))‖ ≤ ε := by
  have hprod : Tendsto (fun N => Real.sqrt E *
      ‖truncatedSawtoothL2 N - singularSawtoothL2‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_symbolError_norm :
      Tendsto (fun N => Real.sqrt E *
        ‖truncatedSawtoothL2 N - singularSawtoothL2‖) atTop
        (𝓝 (Real.sqrt E * 0)))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hprod ε hε
  refine ⟨N₀, fun N hN i => ?_⟩
  apply (norm_partialGlobalSheet_sub_singular_le_of_energy_le s a h E hE N i).trans
  have hdist := hN₀ N hN
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hdist
  exact hdist.le

/-- Eventual common pairwise Cauchy error for the whole bounded-energy
family.  This is uniform in the family index, not operator-norm convergence. -/
theorem exists_uniform_partialGlobalSheet_cauchy_of_energy_le
    {ι : Type*} (s : ι → Finset ℤ) (a : ι → TwoIndex → ℂ)
    (h : ∀ i, Summable (fun y : ℤ => rowL1Mass (s i) (a i) y ^ 2))
    (E : ℝ) (hE : ∀ i, globalRowL1Energy (s i) (a i) ≤ E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ M ≥ N₀, ∀ N ≥ N₀, ∀ i,
      ‖partialGlobalSheetOperator M (rectangularGlobalSheetInput (s i) (a i) (h i)) -
        partialGlobalSheetOperator N (rectangularGlobalSheetInput (s i) (a i) (h i))‖ ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_uniform_partialGlobalSheet_approximation_of_energy_le
    s a h E hE (ε / 2) (half_pos hε)
  refine ⟨N₀, fun M hM N hN i => ?_⟩
  let x := rectangularGlobalSheetInput (s i) (a i) (h i)
  change ‖partialGlobalSheetOperator M x - partialGlobalSheetOperator N x‖ ≤ ε
  calc
    ‖partialGlobalSheetOperator M x - partialGlobalSheetOperator N x‖ =
        ‖(partialGlobalSheetOperator M x - singularGlobalSheetOperator x) -
          (partialGlobalSheetOperator N x - singularGlobalSheetOperator x)‖ := by
            congr 1
            abel
    _ ≤ ‖partialGlobalSheetOperator M x - singularGlobalSheetOperator x‖ +
        ‖partialGlobalSheetOperator N x - singularGlobalSheetOperator x‖ :=
      norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN₀ M hM i) (hN₀ N hN i)
    _ = ε := by ring

end

end DiscreteMikhlin.SingularSheetUniformApproximation
