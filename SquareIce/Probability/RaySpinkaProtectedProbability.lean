import SquareIce.Probability.RaySpinkaProtectedStop
import SquareIce.Probability.RaySpinkaEquation47StoppedM5

set_option warningAsError true

/-!
# Conditional protected-attempt recursion

This module proves the stochastic waiting-time part of the protected stop.
The inputs are precisely the historywise conditional failure bounds: there is
no independence, product-predecessor or universal-domination assumption.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.RaySpinka.ProtectedIteration

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka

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

section ProtectedEvents

variable {Ω : Type*}

lemma lt_firstWithin_of_no_witness {p : ℕ → Ω → Prop} {m : ℕ} {ω : Ω}
    (h : ∀ j ≤ m, ¬ p j ω) : m < firstWithin p m ω := by
  by_contra hn
  have hle : firstWithin p m ω ≤ m := by omega
  exact h _ hle (firstWithin_spec_of_le hle).2

/-- The event of no successful stop and no protected scale exit by `n`. -/
def protectedNonSuccessEvent (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r n : ℕ) : Set Ω :=
  {ω | n < protectedTau success n ω ∧ n < protectedZeta v prime C₀ r n ω}

/-- Failure events decrease when the horizon increases. This supplies the odd
horizon case as well as the nesting between successive two-attempt histories. -/
lemma protectedNonSuccessEvent_antitone (v : ℤ × ℤ)
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ} :
    Antitone (protectedNonSuccessEvent v prime success C₀ r) := by
  intro n m hnm ω hω
  have hnoSuccess : ∀ j ≤ m, ¬ success j ω := by
    intro j hjm hs
    have hm : m < protectedTau success m ω := hω.1
    have hlt : j < protectedTau success m ω := by omega
    exact (not_of_lt_firstWithin (p := success) (m := m) (j := j) (ω := ω) hlt) hs
  have hnoExit : ∀ j ≤ m, ¬ (¬ DyadicScaleGate v C₀ r (prime j ω)) := by
    intro j hjm hg
    have hm : m < protectedZeta v prime C₀ r m ω := hω.2
    have hlt : j < protectedZeta v prime C₀ r m ω := by omega
    exact (not_of_lt_firstWithin (p := fun j ω => ¬ DyadicScaleGate v C₀ r (prime j ω))
      (m := m) (j := j) (ω := ω) hlt) hg
  constructor
  · apply lt_firstWithin_of_no_witness
    intro j hjn
    exact hnoSuccess j (hjn.trans hnm)
  · apply lt_firstWithin_of_no_witness
    intro j hjn hg
    exact hnoExit j (hjn.trans hnm) hg

/-- Exact geometric tail for the protected two-attempt non-success event at
an even horizon. -/
theorem measureReal_protectedNonSuccess_two_mul_le_pow
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ} {q : ℝ}
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ r (2 * j)))
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ r (2 * (j + 1))) ≤ q)
    (hq : 0 ≤ q) (j : ℕ) :
    μ.real (protectedNonSuccessEvent v prime success C₀ r (2 * j)) ≤
      q ^ j * μ.real (protectedNonSuccessEvent v prime success C₀ r 0) := by
  apply measureReal_le_pow_of_nested_condExpKernel
    (ℱ := ℱ) (fun j => protectedNonSuccessEvent v prime success C₀ r (2 * j))
    hB _ hcond hq j
  intro j
  exact protectedNonSuccessEvent_antitone v (by omega : 2 * j ≤ 2 * (j + 1))

/-- The same estimate with the initial probability bounded by one. -/
theorem measureReal_protectedNonSuccess_two_mul_le_pow_of_prob
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ} {q : ℝ}
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ r (2 * j)))
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ r (2 * (j + 1))) ≤ q)
    (hq : 0 ≤ q) (j : ℕ) :
    μ.real (protectedNonSuccessEvent v prime success C₀ r (2 * j)) ≤ q ^ j := by
  calc
    _ ≤ q ^ j * μ.real (protectedNonSuccessEvent v prime success C₀ r 0) :=
      measureReal_protectedNonSuccess_two_mul_le_pow hB hcond hq j
    _ ≤ q ^ j * 1 := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq j)
      exact measureReal_le_one
    _ = q ^ j := mul_one _

/-- Arbitrary-horizon form with the exact exponent `floor (m / 2)`. -/
theorem measureReal_protectedNonSuccess_le_pow_floor_div_two
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ} {q : ℝ}
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ r (2 * j)))
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ r (2 * (j + 1))) ≤ q)
    (hq : 0 ≤ q) (m : ℕ) :
    μ.real (protectedNonSuccessEvent v prime success C₀ r m) ≤ q ^ (m / 2) := by
  have hle : protectedNonSuccessEvent v prime success C₀ r m ⊆
      protectedNonSuccessEvent v prime success C₀ r (2 * (m / 2)) :=
    protectedNonSuccessEvent_antitone v (by omega)
  calc
    _ ≤ μ.real (protectedNonSuccessEvent v prime success C₀ r (2 * (m / 2))) :=
      measureReal_mono hle (measure_ne_top _ _)
    _ ≤ q ^ (m / 2) :=
      measureReal_protectedNonSuccess_two_mul_le_pow_of_prob hB hcond hq (m / 2)

end ProtectedEvents
end
end SquareIce.RaySpinka.ProtectedIteration
