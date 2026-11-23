import SquareIce.Probability.RaySpinkaFinite
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Integration

/-!
# Finite covariance estimate from a two-region coupling

This file supplies the bounded-observable covariance step following the finite
Ray--Spinka common-region coupling. If `γ` has first marginal `μ`, if `F`
agrees on the two coordinates on a successful event `S`, and if the mixed
second-coordinate/first-coordinate expectation factors, then the covariance of
`F` and `H` is controlled by the failure probability of `S`.

The factorization hypothesis is the exterior-independence statement in
Ray--Spinka's exploration; it is not an assertion that arbitrary regional
observables are independent. The theorem is finite and conditional on an
explicit probability estimate. It supplies no loop estimate or spatial rate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Coupling

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a real observable under a PMF on a finite type. -/
noncomputable def expect (μ : PMF Ω) (F : Ω → ℝ) : ℝ :=
  ∑ ω, (μ ω).toReal * F ω

/-- Finite real probability of a set under a PMF. -/
noncomputable def probability (μ : PMF Ω) (S : Set Ω) : ℝ :=
  ∑ ω, S.indicator (fun ω => (μ ω).toReal) ω

/-- The covariance associated with two real finite observables. -/
noncomputable def covariance (μ : PMF Ω) (F H : Ω → ℝ) : ℝ :=
  expect μ (fun ω => F ω * H ω) - expect μ F * expect μ H

lemma expect_comp_of_map {Λ : Type*} [Fintype Λ] (γ : PMF Λ) (μ : PMF Ω)
    (g : Λ → Ω) (hmap : γ.map g = μ) (G : Ω → ℝ) :
    expect γ (fun x => G (g x)) = expect μ G := by
  classical
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSpace Λ := ⊤
  letI : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSet.of_discrete⟩
  letI : MeasurableSingletonClass Λ := ⟨fun _ => MeasurableSet.of_discrete⟩
  have hγ := PMF.integral_eq_sum γ (fun x => G (g x))
  have hμ := PMF.integral_eq_sum μ G
  simp only [smul_eq_mul] at hγ hμ
  rw [expect, expect, ← hγ, ← hμ, ← hmap]
  have hg : Measurable g := measurable_of_finite _
  exact (integral_map hg.aemeasurable
    (measurable_of_finite G).aestronglyMeasurable).symm.trans
      (congrArg (fun m : Measure Ω => ∫ x, G x ∂m)
        (γ.toMeasure_map g hg))

lemma expect_fst_of_map (γ : PMF (Ω × Ω)) (μ : PMF Ω)
    (hfirst : γ.map Prod.fst = μ) (G : Ω → ℝ) :
    expect γ (fun z => G z.1) = expect μ G :=
  expect_comp_of_map γ μ Prod.fst hfirst G

lemma expect_snd_of_map (γ : PMF (Ω × Ω)) (μ : PMF Ω)
    (hsecond : γ.map Prod.snd = μ) (G : Ω → ℝ) :
    expect γ (fun z => G z.2) = expect μ G :=
  expect_comp_of_map γ μ Prod.snd hsecond G

@[simp] lemma probability_univ (μ : PMF Ω) : probability μ Set.univ = 1 := by
  classical
  have hm : (∑ ω, μ ω) = 1 := by
    simpa using μ.tsum_coe
  rw [probability]
  simp only [Set.indicator_univ]
  calc
    (∑ ω, (μ ω).toReal) = (∑ ω, μ ω).toReal := by
      symm
      exact ENNReal.toReal_sum (fun _ _ => μ.apply_ne_top _)
    _ = 1 := by rw [hm]; simp

lemma probability_add_compl (μ : PMF Ω) (S : Set Ω) :
    probability μ S + probability μ Sᶜ = 1 := by
  classical
  rw [← probability_univ μ]
  simp only [probability, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : ω ∈ S <;> simp [Set.indicator_apply, hω]

lemma probability_nonneg (μ : PMF Ω) (S : Set Ω) : 0 ≤ probability μ S := by
  classical
  apply Finset.sum_nonneg
  intro ω _
  by_cases hω : ω ∈ S <;> simp [Set.indicator_apply, hω, ENNReal.toReal_nonneg]

lemma probability_mono {μ : PMF Ω} {S T : Set Ω} (hST : S ⊆ T) :
    probability μ S ≤ probability μ T := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases hS : ω ∈ S
  · have hT : ω ∈ T := hST hS
    simp [Set.indicator_apply, hS, hT]
  · by_cases hT : ω ∈ T <;>
      simp [Set.indicator_apply, hS, hT, ENNReal.toReal_nonneg]

lemma probability_le_one (μ : PMF Ω) (S : Set Ω) : probability μ S ≤ 1 := by
  have h := probability_add_compl μ S
  have hc := probability_nonneg μ Sᶜ
  linarith

/-- The real finite probability agrees with the `ENNReal` outer-measure
normalization used by the existing Ray--Spinka fiber module. -/
lemma probability_eq_toOuterMeasure_toReal (μ : PMF Ω) (S : Set Ω) :
    probability μ S = (μ.toOuterMeasure S).toReal := by
  classical
  rw [probability, μ.toOuterMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases hω : ω ∈ S <;> simp [hω]
  · intro ω _
    by_cases hω : ω ∈ S <;> simp [hω, μ.apply_ne_top]

lemma probability_le_of_toOuterMeasure_le_ofReal {μ : PMF Ω} {S : Set Ω}
    {ε : ℝ} (hε : 0 ≤ ε) (hS : μ.toOuterMeasure S ≤ ENNReal.ofReal ε) :
    probability μ S ≤ ε := by
  rw [probability_eq_toOuterMeasure_toReal]
  have h := (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS) ENNReal.ofReal_ne_top).2 hS
  simpa [ENNReal.toReal_ofReal hε] using h

/-- Independence of the coupled copy's inner restriction and the original's
outer restriction gives precisely the cross-factorization used below. This is
the finite probabilistic form of the exterior-independence property in the
Ray--Spinka coupling, not independence of the original inner and outer laws. -/
lemma cross_factorization_of_indepFun_regions
    {I O : Type*} [Fintype I] [Fintype O]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (γ : PMF (Ω × Ω)) (μ : PMF Ω)
    (inner : Ω → I) (outer : Ω → O) (f : I → ℝ) (h : O → ℝ)
    (hfirst : γ.map Prod.fst = μ)
    (hsecond : expect γ (fun z => f (inner z.2)) =
      expect μ (fun ω => f (inner ω)))
    (hindep : IndepFun (fun z : Ω × Ω => inner z.2) (fun z => outer z.1) γ.toMeasure) :
    expect γ (fun z => f (inner z.2) * h (outer z.1)) =
      expect μ (fun ω => f (inner ω)) * expect μ (fun ω => h (outer ω)) := by
  classical
  calc
    expect γ (fun z => f (inner z.2) * h (outer z.1)) =
        ∫ z, f (inner z.2) * h (outer z.1) ∂γ.toMeasure := by
      rw [PMF.integral_eq_sum]
      simp only [expect, smul_eq_mul]
    _ = (∫ z, f (inner z.2) ∂γ.toMeasure) * (∫ z, h (outer z.1) ∂γ.toMeasure) :=
      hindep.integral_fun_comp_mul_comp
        (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable
        (measurable_of_finite h).aestronglyMeasurable
    _ = expect γ (fun z => f (inner z.2)) * expect γ (fun z => h (outer z.1)) := by
      rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
      simp only [expect, smul_eq_mul]
    _ = expect μ (fun ω => f (inner ω)) * expect μ (fun ω => h (outer ω)) := by
      rw [hsecond, expect_fst_of_map γ μ hfirst (fun ω => h (outer ω))]

/-- The diagonal covariance minus its factored cross term is exactly the
coupled inner-region difference. Only the first marginal is used here. -/
lemma covariance_eq_coupled_innerDifference (γ : PMF (Ω × Ω)) (μ : PMF Ω)
    (F H : Ω → ℝ) (hfirst : γ.map Prod.fst = μ)
    (hcross : expect γ (fun z => F z.2 * H z.1) = expect μ F * expect μ H) :
    covariance μ F H = expect γ (fun z => (F z.1 - F z.2) * H z.1) := by
  classical
  unfold covariance
  rw [← expect_fst_of_map γ μ hfirst (fun ω => F ω * H ω), ← hcross]
  simp only [expect, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The coupling error on a successful inner-agreement event is at most
`2 * A * B` times its failure probability. -/
lemma coupled_innerDifference_abs_le (γ : PMF (Ω × Ω)) (F H : Ω → ℝ)
    (S : Set (Ω × Ω)) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ ω, |F ω| ≤ A) (hH : ∀ ω, |H ω| ≤ B)
    (hagree : ∀ z ∈ S, F z.1 = F z.2) :
    |expect γ (fun z => (F z.1 - F z.2) * H z.1)| ≤
      2 * A * B * probability γ Sᶜ := by
  classical
  let D : Ω × Ω → ℝ := fun z => (F z.1 - F z.2) * H z.1
  have hD (z : Ω × Ω) : |D z| ≤ 2 * A * B := by
    have hsub : |F z.1 - F z.2| ≤ 2 * A := by
      calc
        |F z.1 - F z.2| ≤ |F z.1| + |F z.2| := abs_sub _ _
        _ ≤ A + A := add_le_add (hF z.1) (hF z.2)
        _ = 2 * A := by ring
    calc
      |D z| = |F z.1 - F z.2| * |H z.1| := by rw [abs_mul]
      _ ≤ (2 * A) * B := mul_le_mul hsub (hH z.1) (abs_nonneg _) (by positivity)
      _ = 2 * A * B := by ring
  have hexpand : expect γ D = ∑ z, Sᶜ.indicator (fun z => (γ z).toReal * D z) z := by
    unfold expect
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z ∈ S
    · have hFz : F z.1 = F z.2 := hagree z hz
      simp [D, Set.indicator_apply, hz, hFz]
    · simp [Set.indicator_apply, hz]
  rw [hexpand]
  calc
    |∑ z, Sᶜ.indicator (fun z => (γ z).toReal * D z) z| ≤
        ∑ z, |Sᶜ.indicator (fun z => (γ z).toReal * D z) z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, (2 * A * B) * Sᶜ.indicator (fun z => (γ z).toReal) z := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z ∈ S
      · simp [Set.indicator_apply, hz]
      · have hzc : z ∈ Sᶜ := hz
        rw [Set.indicator_of_mem hzc, Set.indicator_of_mem hzc, abs_mul]
        calc
          |(γ z).toReal| * |D z| ≤ (γ z).toReal * (2 * A * B) := by
            rw [abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hD z) ENNReal.toReal_nonneg
          _ = (2 * A * B) * (γ z).toReal := by ring
    _ = 2 * A * B * probability γ Sᶜ := by
      rw [probability, Finset.mul_sum]

/-- Bounded two-region covariance from an exact first marginal, the explored
exterior cross-factorization, and an explicit agreement-failure bound. -/
theorem covariance_abs_le_of_failure_le (γ : PMF (Ω × Ω)) (μ : PMF Ω)
    (F H : Ω → ℝ) (S : Set (Ω × Ω)) (A B ε : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ ω, |F ω| ≤ A) (hH : ∀ ω, |H ω| ≤ B)
    (hfirst : γ.map Prod.fst = μ)
    (hcross : expect γ (fun z => F z.2 * H z.1) = expect μ F * expect μ H)
    (hagree : ∀ z ∈ S, F z.1 = F z.2)
    (hfailure : probability γ Sᶜ ≤ ε) :
    |covariance μ F H| ≤ 2 * A * B * ε := by
  rw [covariance_eq_coupled_innerDifference γ μ F H hfirst hcross]
  exact (coupled_innerDifference_abs_le γ F H S A B hA hB hF hH hagree).trans
    (mul_le_mul_of_nonneg_left hfailure (by positivity))

/-- Equivalently, a lower bound `δ` on the successful agreement probability
controls covariance by `2 * A * B * (1 - δ)`. No lower bound on `δ` is hidden
in the algebraic step; a positive `δ` makes the estimate nontrivial. -/
theorem covariance_abs_le_of_success_ge (γ : PMF (Ω × Ω)) (μ : PMF Ω)
    (F H : Ω → ℝ) (S : Set (Ω × Ω)) (A B δ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ ω, |F ω| ≤ A) (hH : ∀ ω, |H ω| ≤ B)
    (hfirst : γ.map Prod.fst = μ)
    (hcross : expect γ (fun z => F z.2 * H z.1) = expect μ F * expect μ H)
    (hagree : ∀ z ∈ S, F z.1 = F z.2)
    (hsuccess : δ ≤ probability γ S) :
    |covariance μ F H| ≤ 2 * A * B * (1 - δ) := by
  apply covariance_abs_le_of_failure_le γ μ F H S A B (1 - δ)
    hA hB hF hH hfirst hcross hagree
  have hprob := probability_add_compl γ S
  linarith

/-- Regional form of `covariance_abs_le_of_failure_le`. Here `inner` records
an entire finite inner region (for example, its proper-coloring restriction),
and `outer` records the complementary explored region. Independence is required
only between `inner` on the coupled second copy and `outer` on the first copy. -/
theorem covariance_abs_le_of_independentRegions_failure_le
    {I O : Type*} [Fintype I] [Fintype O]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (γ : PMF (Ω × Ω)) (μ : PMF Ω)
    (inner : Ω → I) (outer : Ω → O) (f : I → ℝ) (h : O → ℝ)
    (S : Set (Ω × Ω)) (A B ε : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ A) (hh : ∀ x, |h x| ≤ B)
    (hfirst : γ.map Prod.fst = μ) (hsecond : γ.map Prod.snd = μ)
    (hindep : IndepFun (fun z : Ω × Ω => inner z.2) (fun z => outer z.1) γ.toMeasure)
    (hagree : ∀ z ∈ S, inner z.1 = inner z.2)
    (hfailure : probability γ Sᶜ ≤ ε) :
    |covariance μ (fun ω => f (inner ω)) (fun ω => h (outer ω))| ≤
      2 * A * B * ε := by
  apply covariance_abs_le_of_failure_le γ μ
    (fun ω => f (inner ω)) (fun ω => h (outer ω)) S A B ε hA hB
    (fun ω => hf (inner ω)) (fun ω => hh (outer ω)) hfirst
    (cross_factorization_of_indepFun_regions γ μ inner outer f h hfirst
      (expect_snd_of_map γ μ hsecond (fun ω => f (inner ω))) hindep)
    (fun z hz => by rw [hagree z hz]) hfailure

/-- The same actual regional covariance estimate from a quantitative lower
bound on the common-pattern success probability. -/
theorem covariance_abs_le_of_independentRegions_success_ge
    {I O : Type*} [Fintype I] [Fintype O]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    (γ : PMF (Ω × Ω)) (μ : PMF Ω)
    (inner : Ω → I) (outer : Ω → O) (f : I → ℝ) (h : O → ℝ)
    (S : Set (Ω × Ω)) (A B δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ A) (hh : ∀ x, |h x| ≤ B)
    (hfirst : γ.map Prod.fst = μ) (hsecond : γ.map Prod.snd = μ)
    (hindep : IndepFun (fun z : Ω × Ω => inner z.2) (fun z => outer z.1) γ.toMeasure)
    (hagree : ∀ z ∈ S, inner z.1 = inner z.2)
    (hsuccess : δ ≤ probability γ S) :
    |covariance μ (fun ω => f (inner ω)) (fun ω => h (outer ω))| ≤
      2 * A * B * (1 - δ) := by
  apply covariance_abs_le_of_independentRegions_failure_le γ μ inner outer f h
    S A B (1 - δ) hA hB hf hh hfirst hsecond hindep hagree
  have hprob := probability_add_compl γ S
  linarith

end SquareIce.RaySpinka.Coupling
