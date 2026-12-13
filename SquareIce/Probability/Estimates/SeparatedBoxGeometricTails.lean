import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.MeasureSpace

set_option autoImplicit false
set_option warningAsError true

/-!
# Sums of counts on separated boxes

A conditional geometric tail for each count against the threshold events
in the other boxes gives a geometric bound for the sum. The argument
also handles a finite partition into separated classes, as in the
probability step of DKKLM, arXiv:2603.06268v1, (344).
-/

open scoped BigOperators ENNReal
open Set MeasureTheory

namespace SquareIce.SeparatedBoxGeometricTails

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private theorem tsum_fin_tuple_pow_sum (s : ℝ≥0∞) (n : ℕ) :
    (∑' a : Fin n → ℕ, s ^ (∑ i, a i)) = ((1 - s)⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    calc
      (∑' a : Fin (n + 1) → ℕ, s ^ (∑ i, a i)) =
          ∑' a : ℕ × (Fin n → ℕ), s ^ (∑ i, e a i) :=
        (e.tsum_eq (fun a : Fin (n + 1) → ℕ => s ^ (∑ i, a i))).symm
      _ = (∑' j : ℕ, s ^ j) * (∑' a : Fin n → ℕ, s ^ (∑ i, a i)) := by
        rw [ENNReal.tsum_prod']
        simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ, pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ = ((1 - s)⁻¹) ^ (n + 1) := by rw [ENNReal.tsum_geometric, ih, pow_succ']

private theorem tsum_tuple_pow_sum {ι : Type*} [Fintype ι] (s : ℝ≥0∞) :
    (∑' a : ι → ℕ, s ^ (∑ i, a i)) = ((1 - s)⁻¹) ^ Fintype.card ι := by
  let e := Fintype.equivFin ι
  let E : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) :=
    Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  calc
    _ = ∑' a : Fin (Fintype.card ι) → ℕ, s ^ (∑ i, E a i) :=
      (E.tsum_eq (fun a : ι → ℕ => s ^ (∑ i, a i))).symm
    _ = ∑' a : Fin (Fintype.card ι) → ℕ, s ^ (∑ i, a i) := by
      congr 1
      funext a
      exact congrArg (fun k : ℕ => s ^ k) (e.sum_comp a)
    _ = _ := tsum_fin_tuple_pow_sum s (Fintype.card ι)

/-- The tail of a sum of counts with conditional geometric tails. The hypotheses
compare intersection masses, so they include zero-mass conditioning events. -/
theorem measure_sum_ge_le {ι : Type*} [Fintype ι] {N : ℕ} (X : ι → Ω → ℕ) (E : Set Ω)
    {q s : ℝ≥0∞} (hqs : q ≤ s ^ 2) (hs : s ≤ 1)
    (hstep : ∀ (a : ι → ℕ) (I : Finset (ι)) (i : ι), i ∉ I →
      μ ((E ∩ {ω | ∀ j ∈ I, a j ≤ X j ω}) ∩ {ω | a i ≤ X i ω}) ≤
        q ^ a i * μ (E ∩ {ω | ∀ j ∈ I, a j ≤ X j ω})) :
    μ (E ∩ {ω | N ≤ ∑ i, X i ω}) ≤ s ^ N * ((1 - s)⁻¹) ^ Fintype.card ι * μ E := by
  classical
  have hmass (a : ι → ℕ) (I : Finset (ι)) :
      μ (E ∩ {ω | ∀ j ∈ I, a j ≤ X j ω}) ≤ q ^ (∑ i ∈ I, a i) * μ E := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      have hEq : E ∩ {ω | ∀ j ∈ insert i I, a j ≤ X j ω} =
          (E ∩ {ω | ∀ j ∈ I, a j ≤ X j ω}) ∩ {ω | a i ≤ X i ω} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.forall_mem_insert]
        tauto
      rw [hEq, Finset.sum_insert hi, pow_add, mul_assoc]
      exact (hstep a I i hi).trans (by gcongr)
  let A (a : ι → ℕ) : Set Ω :=
    if N ≤ ∑ i, a i then E ∩ {ω | ∀ i, a i ≤ X i ω} else ∅
  have hsub : E ∩ {ω | N ≤ ∑ i, X i ω} ⊆ ⋃ a, A a := by
    intro ω hω
    refine mem_iUnion.mpr ⟨fun i => X i ω, ?_⟩
    simp [A, hω.1, show N ≤ ∑ i, X i ω from hω.2]
  have hm (a : ι → ℕ) : μ (A a) ≤ (s ^ N * s ^ (∑ i, a i)) * μ E := by
    by_cases ha : N ≤ ∑ i, a i
    · simp only [A, if_pos ha]
      have hp : q ^ (∑ i, a i) ≤ s ^ N * s ^ (∑ i, a i) := calc
        _ ≤ (s ^ 2) ^ (∑ i, a i) := pow_le_pow_left' hqs _
        _ = s ^ (∑ i, a i) * s ^ (∑ i, a i) := by rw [pow_two s, mul_pow]
        _ ≤ s ^ N * s ^ (∑ i, a i) :=
          mul_le_mul_left (pow_le_pow_right_of_le_one' hs ha) _
      have hu := hmass a Finset.univ
      simp only [Finset.mem_univ, true_implies] at hu
      exact hu.trans (by gcongr)
    · simp [A, ha]
  calc
    μ (E ∩ {ω | N ≤ ∑ i, X i ω}) ≤ μ (⋃ a, A a) := measure_mono hsub
    _ ≤ ∑' a, μ (A a) := measure_iUnion_le A
    _ ≤ ∑' a : ι → ℕ, (s ^ N * s ^ (∑ i, a i)) * μ E :=
      ENNReal.tsum_le_tsum hm
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_tuple_pow_sum]

/-- A partition into finitely many separated classes gives the union bound
for a sum over all boxes. The conditional tails are only required within
one class at a time. -/
theorem measure_partition_sum_ge_le {p B N : ℕ} (hp : 0 < p) {ι : Fin p → Type*} [∀ j, Fintype (ι j)]
    (X : ∀ j, ι j → Ω → ℕ) (E : Set Ω)
    {q s : ℝ≥0∞} (hqs : q ≤ s ^ 2) (hs : s ≤ 1) (hn : ∀ j, Fintype.card (ι j) ≤ B)
    (hstep : ∀ (j : Fin p) (a : ι j → ℕ) (I : Finset (ι j))
      (i : ι j), i ∉ I →
      μ ((E ∩ {ω | ∀ h ∈ I, a h ≤ X j h ω}) ∩ {ω | a i ≤ X j i ω}) ≤
        q ^ a i * μ (E ∩ {ω | ∀ h ∈ I, a h ≤ X j h ω})) :
    μ (E ∩ {ω | p * N ≤ ∑ j, ∑ i, X j i ω}) ≤
      (p : ℝ≥0∞) * (s ^ N * ((1 - s)⁻¹) ^ B * μ E) := by
  let A (j : Fin p) : Set Ω := E ∩ {ω | N ≤ ∑ i, X j i ω}
  have hsub : E ∩ {ω | p * N ≤ ∑ j, ∑ i, X j i ω} ⊆ ⋃ j, A j := by
    intro ω hω
    suffices ∃ j, N ≤ ∑ i, X j i ω by
      obtain ⟨j, hj⟩ := this
      exact mem_iUnion.mpr ⟨j, hω.1, hj⟩
    by_contra! h
    have hsum :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩)
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) => h j)
    have hlt : (∑ j, ∑ i, X j i ω) < p * N := by simpa using hsum
    exact (not_lt_of_ge hω.2) hlt
  have hg : 1 ≤ (1 - s)⁻¹ :=
    ENNReal.one_le_inv.mpr tsub_le_self
  have hm (j : Fin p) : μ (A j) ≤ s ^ N * ((1 - s)⁻¹) ^ B * μ E :=
    (measure_sum_ge_le μ (X j) E hqs hs (hstep j)).trans
      (by gcongr; exact hn j)
  calc
    μ (E ∩ {ω | p * N ≤ ∑ j, ∑ i, X j i ω}) ≤ μ (⋃ j, A j) := measure_mono hsub
    _ ≤ ∑' j, μ (A j) := measure_iUnion_le A
    _ ≤ ∑' _ : Fin p, s ^ N * ((1 - s)⁻¹) ^ B * μ E := ENNReal.tsum_le_tsum hm
    _ = _ := by simp

/-- A linear threshold in the number of boxes can make the base of the
probability bound strictly less than one. -/
theorem exists_linear_threshold {s : ℝ≥0∞} (hs₀ : 0 < s) (hs₁ : s < 1) (C : ℕ) :
    ∃ K : ℕ, 0 < s ^ K * ((1 - s)⁻¹) ^ C ∧
      s ^ K * ((1 - s)⁻¹) ^ C < 1 := by
  have hfinite : ((1 - s)⁻¹) ^ C ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hs₁).ne')
  have hlim :
      Filter.Tendsto (fun K : ℕ => s ^ K * ((1 - s)⁻¹) ^ C)
        Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hs₁) (Or.inr hfinite)
  obtain ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  refine ⟨K, ?_, hK⟩
  have hinv : 0 < (1 - s)⁻¹ :=
    zero_lt_one.trans_le (ENNReal.one_le_inv.mpr tsub_le_self)
  exact ENNReal.mul_pos (ENNReal.pow_pos hs₀ _).ne' (ENNReal.pow_pos hinv _).ne'

/-- A linear threshold gives exponential decay in the size parameter for
a partition with at most `C * M` boxes in each class. In DKKLM (344), the
parameters can be taken as `p = 25`, `C = 20`, and `M = 2^(2*k)`. -/
theorem measure_partition_sum_ge_linear_threshold {p C K M : ℕ} (hp : 0 < p)
    {ι : Fin p → Type*} [∀ j, Fintype (ι j)] (X : ∀ j, ι j → Ω → ℕ) (E : Set Ω)
    {q s : ℝ≥0∞} (hqs : q ≤ s ^ 2) (hs : s ≤ 1) (hn : ∀ j, Fintype.card (ι j) ≤ C * M)
    (hstep : ∀ (j : Fin p) (a : ι j → ℕ) (I : Finset (ι j))
      (i : ι j), i ∉ I →
      μ ((E ∩ {ω | ∀ h ∈ I, a h ≤ X j h ω}) ∩ {ω | a i ≤ X j i ω}) ≤
        q ^ a i * μ (E ∩ {ω | ∀ h ∈ I, a h ≤ X j h ω})) :
    μ (E ∩ {ω | p * (K * M) ≤ ∑ j, ∑ i, X j i ω}) ≤
      (p : ℝ≥0∞) * ((s ^ K * ((1 - s)⁻¹) ^ C) ^ M * μ E) := by
  have h := measure_partition_sum_ge_le μ (N := K * M) hp X E hqs hs hn hstep
  simpa only [pow_mul s K M, pow_mul ((1 - s)⁻¹ : ℝ≥0∞) C M, ← mul_pow] using h

end SquareIce.SeparatedBoxGeometricTails
