import SquareIce.Probability.RaySpinkaProtectedInitialTwoAttempt

set_option warningAsError true

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.LaterRecursion

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.ProtectedIteration.InitialTwoAttempt
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2

noncomputable section

local instance laterRecursionPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance laterRecursionMeasurableSpace (α : Type*) [Fintype α] :
    MeasurableSpace α := ⊤

local instance laterRecursionMeasurableSingletonClass (α : Type*) [Fintype α] :
    MeasurableSingletonClass α := ⟨fun _ => MeasurableSet.of_discrete⟩

variable {Ω : Type*}

/-- The domain process restarted after `n` retained attempts. -/
def shiftedPrime (prime : ℕ → Ω → Option (Finset (ℤ × ℤ))) (n : ℕ) :
    ℕ → Ω → Option (Finset (ℤ × ℤ)) :=
  fun i ω => prime (n + i) ω

/-- The success process restarted after `n` retained attempts. -/
def shiftedSuccess (success : ℕ → Ω → Prop) (n : ℕ) : ℕ → Ω → Prop :=
  fun i ω => success (n + i) ω

/-- The stop event of the process restarted after `n` attempts. -/
def shiftedStopEvent (success : ℕ → Ω → Prop) (n m : ℕ) : Set Ω :=
  {ω | protectedTau (shiftedSuccess success n) m ω ≤ m}

@[simp] theorem shiftedSuccess_apply (success : ℕ → Ω → Prop) (n i : ℕ) (ω : Ω) :
    shiftedSuccess success n i ω = success (n + i) ω := rfl

@[simp] theorem shiftedPrime_apply (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (n i : ℕ) (ω : Ω) : shiftedPrime prime n i ω = prime (n + i) ω := rfl

/-- Exact factorization of a failed protected prefix into its retained part
and the failed prefix of the restarted process. -/
theorem mem_protectedNonSuccessEvent_shift_iff {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r n m : ℕ} {ω : Ω} :
    ω ∈ protectedNonSuccessEvent v prime success C₀ r (n + m) ↔
      ω ∈ protectedNonSuccessEvent v prime success C₀ r n ∧
      ω ∈ protectedNonSuccessEvent v (shiftedPrime prime n)
        (shiftedSuccess success n) C₀ r m := by
  simp only [ProcessInputs.mem_protectedNonSuccessEvent_iff]
  constructor
  · rintro ⟨hns, hgate⟩
    refine ⟨⟨fun j hj => hns j (by omega), fun j hj => hgate j (by omega)⟩,
      fun j hj => ?_, fun j hj => ?_⟩
    · exact hns (n + j) (by omega)
    · exact hgate (n + j) (by omega)
  · rintro ⟨hold, hnew⟩
    rcases hold with ⟨hnsOld, hgateOld⟩
    rcases hnew with ⟨hnsNew, hgateNew⟩
    constructor
    · intro j hj
      by_cases hjn : j ≤ n
      · exact hnsOld j hjn
      · have hs := hnsNew (j - n) (by omega)
        have heq : n + (j - n) = j := by omega
        simpa only [shiftedSuccess_apply, heq] using hs
    · intro j hj
      by_cases hjn : j ≤ n
      · exact hgateOld j hjn
      · have hg := hgateNew (j - n) (by omega)
        have heq : n + (j - n) = j := by omega
        simpa only [shiftedPrime_apply, heq] using hg

/-- Set form of `mem_protectedNonSuccessEvent_shift_iff`. -/
theorem protectedNonSuccessEvent_shift (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r n m : ℕ) :
    protectedNonSuccessEvent v prime success C₀ r (n + m) =
      protectedNonSuccessEvent v prime success C₀ r n ∩
        protectedNonSuccessEvent v (shiftedPrime prime n)
          (shiftedSuccess success n) C₀ r m := by
  ext ω
  exact mem_protectedNonSuccessEvent_shift_iff

/-- The next two-attempt failed prefix is the current failed prefix
intersected with the restarted two-attempt failed prefix. -/
theorem protectedNonSuccessEvent_two_mul_shift (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r j : ℕ) :
    protectedNonSuccessEvent v prime success C₀ r (2 * (j + 1)) =
      protectedNonSuccessEvent v prime success C₀ r (2 * j) ∩
        protectedNonSuccessEvent v (shiftedPrime prime (2 * j))
          (shiftedSuccess success (2 * j)) C₀ r 2 := by
  simpa only [Nat.mul_add, Nat.mul_one] using
    (protectedNonSuccessEvent_shift v prime success C₀ r (2 * j) 2)

/-- On a retained failed prefix through `n`, stopping by `n + m` is exactly
stopping within `m` steps of the restarted success process. -/
theorem protectedTau_add_le_iff_shifted_of_nonSuccess {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r n m : ℕ} {ω : Ω}
    (hω : ω ∈ protectedNonSuccessEvent v prime success C₀ r n) :
    protectedTau success (n + m) ω ≤ n + m ↔
      protectedTau (shiftedSuccess success n) m ω ≤ m := by
  constructor
  · intro htau
    let k := protectedTau success (n + m) ω
    have hspec : k ≤ n + m ∧ success k ω := firstWithin_spec_of_le htau
    obtain ⟨hkm, hk⟩ := hspec
    have hnk : n < k := by
      by_contra hn
      have hkn : k ≤ n := by omega
      exact (ProcessInputs.mem_protectedNonSuccessEvent_iff.mp hω).1 k hkn hk
    have hle : k - n ≤ m := by omega
    have hs : shiftedSuccess success n (k - n) ω := by
      have heq : n + (k - n) = k := by omega
      simpa only [shiftedSuccess_apply, heq] using hk
    exact (firstWithin_le_of_witness (m := m) (j := k - n) hle hs).trans hle
  · intro htau
    let i := protectedTau (shiftedSuccess success n) m ω
    have hspec : i ≤ m ∧ shiftedSuccess success n i ω := firstWithin_spec_of_le htau
    obtain ⟨him, hi⟩ := hspec
    have hs : success (n + i) ω := hi
    have hle : n + i ≤ n + m := by omega
    exact (firstWithin_le_of_witness (m := n + m) (j := n + i) hle hs).trans hle

/-- The later stop restricted to the retained failed prefix is the restarted
stop restricted to that same prefix. -/
theorem laterStop_inter_nonSuccess_eq_shifted (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r n m : ℕ) :
    {ω | protectedTau success (n + m) ω ≤ n + m} ∩
        protectedNonSuccessEvent v prime success C₀ r n =
      shiftedStopEvent success n m ∩
        protectedNonSuccessEvent v prime success C₀ r n := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, shiftedStopEvent]
  exact and_congr_left fun hω => protectedTau_add_le_iff_shifted_of_nonSuccess hω

/-- Integrate a historywise conditional lower bound over its measurable history
set, the lower-bound counterpart of `measureReal_inter_le_of_condExpKernel_le`. -/
theorem measureReal_inter_ge_of_condExpKernel_ge
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A B : Set Ω} (hA : @MeasurableSet Ω mΩ A) (hB : @MeasurableSet Ω m B)
    {q : ℝ}
    (hcond : ∀ᵐ ω ∂(μ.restrict B), q ≤
      (condExpKernel (mΩ := mΩ) μ m ω).real A) :
    q * μ.real B ≤ μ.real (A ∩ B) := by
  rw [Set.inter_comm A B]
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
    q * μ.real B = ∫ _ω in B, q ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    _ ≤ ∫ ω in B, (condExpKernel (mΩ := mΩ) μ m ω).real A ∂μ := by
      apply setIntegral_mono_ae_restrict
        (integrable_const q).integrableOn
        (integrable_toReal_condExpKernel (mΩ := mΩ) (μ := μ) (m := m) hA).integrableOn
      exact hcond
    _ = ∫ ω in B, (μ[f | m]) ω ∂μ := hcongr
    _ = ∫ ω in B, f ω ∂μ := setIntegral_condExp hm hf hB
    _ = μ.real (B ∩ A) := by
      simp only [f]
      rw [integral_indicator hA, setIntegral_const, measureReal_restrict_apply hA,
        smul_eq_mul, mul_one]
      exact congrArg μ.real (Set.inter_comm A B)

end
end SquareIce.RaySpinka.ProtectedIteration.LaterRecursion
