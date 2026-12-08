import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Ring

set_option warningAsError true
set_option autoImplicit false

/-! # Conditional probability bounds for protected attempts -/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.RaySpinka.ProtectedIteration

noncomputable section

/-- Integrate a conditional failure estimate over the protected history event
on which it is asserted. -/
theorem measureReal_inter_le_of_condExpKernel_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A B : Set Ω} (hA : @MeasurableSet Ω mΩ A) (hB : @MeasurableSet Ω m B)
    {q : ℝ}
    (hcond : ∀ᵐ ω ∂(μ.restrict B),
      (condExpKernel (mΩ := mΩ) μ m ω).real A ≤ q) :
    μ.real (A ∩ B) ≤ q * μ.real B := by
  let f : Ω → ℝ := A.indicator (fun _ => 1)
  have hf : Integrable f μ := (integrable_const 1).indicator hA
  have hkeq : (fun ω => (condExpKernel (mΩ := mΩ) μ m ω).real A) =ᵐ[μ]
      μ[f | m] := condExpKernel_ae_eq_condExp (mΩ := mΩ) (μ := μ) (m := m) hm hA
  have hcongr : (∫ ω in B, (condExpKernel (mΩ := mΩ) μ m ω).real A ∂μ) =
      ∫ ω in B, (μ[f | m]) ω ∂μ := by
    apply setIntegral_congr_ae (hm B hB)
    filter_upwards [hkeq] with ω hω _
    exact hω
  have hmeas : MeasurableSet[mΩ] B := hm B hB
  calc
    μ.real (A ∩ B) = μ.real (B ∩ A) := by rw [Set.inter_comm]
    _ = ∫ ω in B, f ω ∂μ := by
      simp only [f]
      rw [integral_indicator hA, setIntegral_const, measureReal_restrict_apply hA,
        smul_eq_mul, mul_one]
      exact congrArg μ.real (Set.inter_comm B A)
    _ = ∫ ω in B, (μ[f | m]) ω ∂μ := (setIntegral_condExp hm hf hB).symm
    _ = ∫ ω in B, (condExpKernel (mΩ := mΩ) μ m ω).real A ∂μ := hcongr.symm
    _ ≤ ∫ _ω in B, q ∂μ := by
      apply setIntegral_mono_ae_restrict
        (integrable_toReal_condExpKernel (mΩ := mΩ) (μ := μ) (m := m) hA).integrableOn
        (integrable_const q).integrableOn
      exact hcond
    _ = q * μ.real B := by rw [setIntegral_const, smul_eq_mul]; ring

/-- Conditional two-attempt failure bounds telescope to a geometric tail.
`B j` is the actual protected unsuccessful history before attempt `j`. -/
theorem measureReal_le_pow_of_nested_condExpKernel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} (B : ℕ → Set Ω) {q : ℝ}
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)] (B j))
    (hnested : ∀ j, B (j + 1) ⊆ B j)
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict (B j)),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real (B (j + 1)) ≤ q)
    (hq : 0 ≤ q) (j : ℕ) : μ.real (B j) ≤ q ^ j * μ.real (B 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hnext : MeasurableSet (B (j + 1)) := (ℱ.le _) _ (hB (j + 1))
      have hstep : μ.real (B (j + 1) ∩ B j) ≤ q * μ.real (B j) :=
        measureReal_inter_le_of_condExpKernel_le (ℱ.le _) hnext (hB j) (hcond j)
      have hinter : B (j + 1) ∩ B j = B (j + 1) :=
        Set.inter_eq_left.mpr (hnested j)
      rw [hinter] at hstep
      calc
        μ.real (B (j + 1)) ≤ q * μ.real (B j) := hstep
        _ ≤ q * (q ^ j * μ.real (B 0)) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (j + 1) * μ.real (B 0) := by ring

/-- We start the two-step estimate after a fixed initial period and retain
the probability of the history event at the end of that period. -/
theorem measureReal_le_pow_of_antitone_condExpKernel_after
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} (B : ℕ → Set Ω) {initialSteps : ℕ} {q : ℝ}
    (hB : ∀ j, MeasurableSet[ℱ (initialSteps + 2 * j)] (B (initialSteps + 2 * j)))
    (hnested : Antitone B)
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict (B (initialSteps + 2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (initialSteps + 2 * j)) ω).real
        (B (initialSteps + 2 * (j + 1))) ≤ q)
    (hq : 0 ≤ q) (m : ℕ) :
    μ.real (B (initialSteps + m)) ≤ q ^ (m / 2) * μ.real (B initialSteps) := by
  let afterInitial : Filtration ℕ mΩ :=
    { seq := fun i => ℱ (initialSteps + i)
      mono' := fun _ _ hij => ℱ.mono (Nat.add_le_add_left hij initialSteps)
      le' := fun i => ℱ.le (initialSteps + i) }
  have hbound := measureReal_le_pow_of_nested_condExpKernel
    (ℱ := afterInitial) (fun j => B (initialSteps + 2 * j)) hB
    (fun j => hnested (show initialSteps + 2 * j ≤ initialSteps + 2 * (j + 1) by omega))
    hcond hq (m / 2)
  calc
    μ.real (B (initialSteps + m)) ≤ μ.real (B (initialSteps + 2 * (m / 2))) :=
      measureReal_mono (hnested (by omega)) (measure_ne_top _ _)
    _ ≤ q ^ (m / 2) * μ.real (B initialSteps) := by simpa only [Nat.mul_zero, Nat.add_zero] using hbound

end
end SquareIce.RaySpinka.ProtectedIteration
