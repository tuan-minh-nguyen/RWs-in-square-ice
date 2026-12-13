import Mathlib.Algebra.Order.Field.GeomSum
import SquareIce.RaySpinka.Estimates.AnnulusCount

set_option autoImplicit false
set_option warningAsError true

/-!
# Changes of boundary height and scale

For the lower bound in Ray–Spinka, Proposition 4.1, we restart the
exploration inside a selected domain. Subtracting its boundary height
preserves the successive domains and all loop counts. We also record
the finite probability estimates for summing over the possible scales.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteHeight FiniteColoringModel MaximalEvenDomain Coupling DiagonalLoop

variable {D E A F : Finset Lattice} {x : Height01 D} {y : Height01 E}
  {K L R : ℤ} {n q : ℕ}

/-- Adding a constant even integer changes the levels of the successive
boundaries by that integer. -/
theorem shift_next (h : ∀ v ∈ A, extendHeight D x v = K + extendHeight E y v)
    (hk : Even K) (s : Next y A L F R) : Next x A (K + L) F (K + R) := by
  have hs := s.level
  refine ⟨s.parent, hk.add s.even, by rw [add_sub_add_left_eq_sub, s.jump],
    ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩, ?_⟩
  · intro v hv
    exact ⟨(hs.2.2.2 v hv).1, (h v (hs.1 (bd_subset F hv))).trans
      (congrArg (K + ·) (hs.2.2.2 v hv).2)⟩
  · intro I hi
    apply s.largest
    refine ⟨hi.1, hi.2.1, hi.2.2.1, ?_⟩
    intro v hv
    obtain ⟨he, hu⟩ := hi.2.2.2 v hv
    rw [h v (hi.1 (bd_subset I hv)), add_sub_add_left_eq_sub] at hu
    exact ⟨he, hu⟩

theorem shift_steps (h : ∀ v ∈ A, extendHeight D x v = K + extendHeight E y v)
    (hk : Even K) (s : HasEssentialBoundaries q y n A L) :
    HasEssentialBoundaries q x n A (K + L) := by
  induction n generalizing A L with
  | zero => exact s
  | succ n ih =>
    obtain ⟨F, R, t, ht⟩ := s
    exact ⟨F, K + R, shift_next h hk t, ih (fun v hv => h _ (t.level.1 hv)) ht⟩

theorem shift_failure (h : ∀ v ∈ A, extendHeight D x v = K + extendHeight E y v)
    (hk : Even K) (s : ¬ HasEssentialBoundaries q x n A K) :
    ¬ HasEssentialBoundaries q y n A 0 :=
  fun ht => s (by simpa only [add_zero] using shift_steps h hk ht)

theorem shift_eligible {γ : DiagonalLoop}
    (h : ∀ v ∈ A, extendHeight D x v = K + extendHeight E y v) (hk : Even K)
    (s : Eligible y A L γ R) : Eligible x A (K + L) γ (K + R) := by
  refine ⟨s.sub, s.origin, s.strict, hk.add s.even, by rw [add_sub_add_left_eq_sub, s.jump], ?_⟩
  intro z hz
  rw [h _ (s.sub (bd_subset _ ((γ.support_iff z).mp hz))), s.level z hz]

private theorem shift_outermost {γ : DiagonalLoop}
    (h : ∀ v ∈ A, extendHeight D x v = K + extendHeight E y v) (hk : Even K)
    (s : Outermost y A L γ R) : Outermost x A (K + L) γ (K + R) := by
  refine ⟨shift_eligible h hk s.1, ?_⟩
  intro δ S hδ
  have hr (v) (hv : v ∈ A) : extendHeight E y v = -K + extendHeight D x v := by
    rw [h v hv, neg_add_cancel_left]
  apply s.2 δ (-K + S)
  simpa only [neg_add_cancel_left] using shift_eligible hr hk.neg hδ

theorem shift_count {P : DiagonalLoop → Prop}
    (h : ∀ v ∈ A, extendHeight D x v = K + extendHeight E y v)
    (hk : Even K) (s : CountAtLeast P y n A L) : CountAtLeast P x n A (K + L) := by
  induction s with
  | zero => exact .zero
  | take ho hp _ ih =>
    exact .take (shift_outermost h hk ho) hp (ih (fun v hv => h v (ho.1.sub hv)))
  | skip ho _ ih =>
    exact .skip (shift_outermost h hk ho) (ih (fun v hv => h v (ho.1.sub hv)))

variable {Ω : Type*} [Fintype Ω]

theorem probability_pair (p : PMF Ω) {S T U : Set Ω}
    (h : ∀ x ∈ S, x ∈ T ∨ x ∈ U) : probability p S ≤ probability p T + probability p U := by
  classical
  unfold probability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  have := h z
  by_cases hs : z ∈ S <;> by_cases ht : z ∈ T <;> by_cases hu : z ∈ U <;>
    simp_all only [Set.indicator_apply, if_true, if_false, not_true_eq_false,
      or_self, imp_false, zero_add, add_zero, le_refl, le_add_iff_nonneg_right,
      ENNReal.toReal_nonneg]
  positivity

/-- We may choose a different index for each outcome. No independence
or disjointness is required. -/
theorem probability_geometric_cover {p : PMF Ω} {S : Set Ω} (T : ℕ → Set Ω)
    (h : ∀ x ∈ S, ∃ i, x ∈ T i) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
    (ht : ∀ i, probability p (T i) ≤ b * Real.exp (-d * i)) :
    probability p S ≤ b * (1 - Real.exp (-d))⁻¹ := by
  classical
  have hh : ∀ x : Ω, ∃ i, x ∈ S → x ∈ T i := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := h x hx
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun hs => (hx hs).elim⟩
  choose i hi using hh
  let m := Finset.univ.sup i + 1
  have hsum : probability p S ≤ ∑ j ∈ Finset.range m, probability p (T j) := by
    unfold probability
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    have hnonneg (j : ℕ) (_ : j ∈ Finset.range m) :
        0 ≤ (T j).indicator (fun w => (p w).toReal) x := by
      simp only [Set.indicator_apply]
      split <;> positivity
    by_cases hx : x ∈ S
    · have him : i x ∈ Finset.range m :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := i) (Finset.mem_univ x)))
      apply le_trans _ (Finset.single_le_sum hnonneg him)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hi x hx)]
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg hnonneg
  refine hsum.trans ((Finset.sum_le_sum fun j _ => ht j).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hb
  simp_rw [mul_comm (-d), Real.exp_nat_mul]
  have hs := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) (Real.exp_pos (-d)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  simpa only [Nat.Ico_zero_eq_range, pow_zero, one_div] using hs

end SquareIce.RaySpinka.SelectedZero
