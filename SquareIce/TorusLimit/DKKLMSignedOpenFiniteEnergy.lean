import SquareIce.TorusLimit.DKKLMSignedEdgeLaws
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Finite energy for signed open dual edges

Opening a dual edge removes a constraint on the Ising colours.  Consequently,
conditioning any compatible family of the other dual edges cannot decrease the
odds of opening an edge against its closed alternative.  This module turns
that observation into a finite-cylinder lower bound for the normalized dual
Ising weights, with constant `∏ e ∈ K, a e` and no factor depending on the
vertex or edge cardinalities.

The result is a weighted finite-probability statement.  It is not the
high-height circuit theorem, and it does not by itself identify a full-plane
law or a centre-surrounding geometric circuit.
-/

set_option warningAsError true

open scoped BigOperators
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy

open InfiniteVolume OddSpinCompletion SignedEdgeLaws

variable {V E : Type*} [DecidableEq E]

/-- Closing one open dual edge cannot increase the number of compatible
Ising colourings. -/
theorem constantSpinCount_update_false_le [Fintype E] [Finite V]
    (u v : E → V) (b : E → Bool) (q : E) (hq : b q = true) :
    constantSpinCount u v (Function.update b q false) ≤ constantSpinCount u v b := by
  classical
  have hgraph : dualConstraintGraph u v b ≤
      dualConstraintGraph u v (Function.update b q false) := by
    intro x y hxy
    rcases hxy with ⟨hxy, (⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩)⟩
    · refine ⟨hxy, Or.inl ⟨e, ?_, rfl, rfl⟩⟩
      by_cases heq : e = q
      · subst e
        simp [hq] at he
      · simpa [Function.update_apply, heq] using he
    · refine ⟨hxy, Or.inr ⟨e, ?_, rfl, rfl⟩⟩
      by_cases heq : e = q
      · subst e
        simp [hq] at he
      · simpa [Function.update_apply, heq] using he
  rw [constantSpinCount_eq_two_pow_components,
    constantSpinCount_eq_two_pow_components]
  exact Nat.pow_le_pow_right (by omega)
    (SimpleGraph.ConnectedComponent.card_le_card_of_le hgraph)

/-- The closed alternative is controlled by the open alternative after
multiplying by the two complementary opening parameters. -/
theorem coupling_mul_weight_update_false_le [Fintype E] [Finite V]
    (u v : E → V) (a : E → ℝ) (ha₀ : ∀ e, 0 ≤ a e) (ha₁ : ∀ e, a e ≤ 1)
    (b : E → Bool) (q : E) (hq : b q = true) :
    a q * dualIsingWeight u v a (Function.update b q false) ≤
      (1 - a q) * dualIsingWeight u v a b := by
  classical
  let R : ℝ := ∏ e ∈ Finset.univ.erase q, isingEdgeFactor (a e) (b e)
  have hprod (d : E → Bool) :
      (∏ e, isingEdgeFactor (a e) (d e)) =
        isingEdgeFactor (a q) (d q) *
          ∏ e ∈ Finset.univ.erase q, isingEdgeFactor (a e) (d e) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)).symm
  have hrest : (∏ e ∈ Finset.univ.erase q,
      isingEdgeFactor (a e) (Function.update b q false e)) = R := by
    apply Finset.prod_congr rfl
    intro e he
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hp : (∏ e, isingEdgeFactor (a e) (b e)) = a q * R := by
    rw [hprod]
    simp [hq, isingEdgeFactor, R]
  have hc : (∏ e, isingEdgeFactor (a e) (Function.update b q false e)) =
      (1 - a q) * R := by
    rw [hprod, hrest]
    simp [isingEdgeFactor]
  have hC : (constantSpinCount u v (Function.update b q false) : ℝ) ≤
      constantSpinCount u v b := by
    exact_mod_cast constantSpinCount_update_false_le u v b q hq
  have hR0 : 0 ≤ R := by
    apply Finset.prod_nonneg
    intro e he
    cases b e <;>
      simp [isingEdgeFactor, ha₀ e, sub_nonneg.mpr (ha₁ e)]
  have hp0 : 0 ≤ a q * (1 - a q) * R :=
    mul_nonneg (mul_nonneg (ha₀ q) (sub_nonneg.mpr (ha₁ q))) hR0
  rw [dualIsingWeight, dualIsingWeight, hp, hc]
  calc
    a q * ((constantSpinCount u v (Function.update b q false) : ℝ) *
        ((1 - a q) * R)) =
        (constantSpinCount u v (Function.update b q false) : ℝ) *
          (a q * (1 - a q) * R) := by ring
    _ ≤ constantSpinCount u v b * (a q * (1 - a q) * R) :=
      mul_le_mul_of_nonneg_right hC hp0
    _ = (1 - a q) * (constantSpinCount u v b * (a q * R)) := by ring

/-- The finite set of dual-edge configurations which are open on all of `K`. -/
noncomputable def allOpen [Fintype E] (K : Finset E) : Finset (E → Bool) := by
  classical
  exact Finset.univ.filter fun b => ∀ e ∈ K, b e = true

@[simp] theorem mem_allOpen [Fintype E] (K : Finset E) (b : E → Bool) :
    b ∈ allOpen K ↔ ∀ e ∈ K, b e = true := by
  classical
  simp [allOpen]

/-- Weight of the configurations which are open on all of `K`. -/
noncomputable def openWeight [Fintype E] (u v : E → V) (a : E → ℝ)
    (K : Finset E) : ℝ := by
  classical
  exact ∑ b ∈ allOpen K, dualIsingWeight u v a b

@[simp] theorem allOpen_empty [Fintype E] :
    (allOpen (∅ : Finset E) : Finset (E → Bool)) = Finset.univ := by
  classical
  ext b
  simp

@[simp] theorem openWeight_empty [Fintype E] [DecidableEq V] [Fintype V]
    (u v : E → V) (a : E → ℝ) :
    openWeight u v a ∅ = isingPartition u v a := by
  classical
  rw [openWeight, allOpen_empty]
  exact (isingPartition_eq_sum_dualIsingWeight u v a).symm

theorem allOpen_insert [Fintype E] (K : Finset E) (q : E) (hq : q ∉ K) :
    allOpen (insert q K) = (allOpen K).filter fun b => b q = true := by
  classical
  ext b
  simp only [mem_allOpen, Finset.mem_filter, Finset.mem_insert]
  constructor
  · intro h
    exact ⟨fun e he => h e (Or.inr he), h q (Or.inl rfl)⟩
  · rintro ⟨hK, hq'⟩ e (rfl | he)
    · exact hq'
    · exact hK e he

/-- One reveal-compatible conditioning step: restricting every other dual
edge arbitrarily leaves at least the stated opening parameter. -/
theorem coupling_mul_openWeight_le_openWeight_insert [Fintype E] [Finite V]
    (u v : E → V) (a : E → ℝ) (ha₀ : ∀ e, 0 ≤ a e) (ha₁ : ∀ e, a e ≤ 1)
    (K : Finset E) (q : E) (hq : q ∉ K) :
    a q * openWeight u v a K ≤ openWeight u v a (insert q K) := by
  classical
  let T := allOpen K
  let O := allOpen (insert q K)
  let C := T.filter fun b => b q = false
  have hO : O = T.filter fun b => b q = true := allOpen_insert K q hq
  have hpartition : openWeight u v a K =
      openWeight u v a (insert q K) + ∑ b ∈ C, dualIsingWeight u v a b := by
    rw [openWeight, openWeight]
    change (∑ b ∈ T, dualIsingWeight u v a b) =
      (∑ b ∈ O, dualIsingWeight u v a b) + _
    rw [hO]
    simpa only [C, Bool.not_eq_true] using
      (Finset.sum_filter_add_sum_filter_not T (fun b => b q = true)
        (fun b => dualIsingWeight u v a b)).symm
  have hC : C = O.image (fun b => Function.update b q false) := by
    ext b
    simp only [C, O, T, Finset.mem_filter, Finset.mem_image, mem_allOpen,
      Finset.mem_insert]
    constructor
    · rintro ⟨hK, hbq⟩
      refine ⟨Function.update b q true, ⟨?_, ?_⟩⟩
      · rintro e (rfl | he)
        · simp
        · rw [Function.update_of_ne]
          exact hK e he
          exact fun heq => hq (heq ▸ he)
      · ext e
        by_cases heq : e = q
        · subst e
          simp [hbq]
        · simp [heq]
    · rintro ⟨d, hd, rfl⟩
      constructor
      · intro e he
        rw [Function.update_of_ne]
        exact hd e (Or.inr he)
        exact fun heq => hq (heq ▸ he)
      · simp
  have hCsum : (∑ b ∈ C, dualIsingWeight u v a b) =
      ∑ b ∈ O, dualIsingWeight u v a (Function.update b q false) := by
    rw [hC, Finset.sum_image]
    intro x hx y hy hxy
    have hxq : x q = true := by
      have hx' := (Finset.mem_filter.mp (hO ▸ hx)).2
      exact hx'
    have hyq : y q = true := by
      have hy' := (Finset.mem_filter.mp (hO ▸ hy)).2
      exact hy'
    ext e
    by_cases heq : e = q
    · subst e
      exact hxq.trans hyq.symm
    · have h := congrFun hxy e
      simpa [Function.update_apply, heq] using h
  have hstep : a q * (∑ b ∈ C, dualIsingWeight u v a b) ≤
      (1 - a q) * openWeight u v a (insert q K) := by
    rw [hCsum, openWeight, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    have hbO : b ∈ allOpen (insert q K) := hb
    have hbq : b q = true :=
      (mem_allOpen (insert q K) b).mp hbO q (Finset.mem_insert_self q K)
    exact coupling_mul_weight_update_false_le u v a ha₀ ha₁ b q hbq
  rw [hpartition, mul_add]
  nlinarith [hstep]

/-- Uniform finite-cylinder opening bound for the normalized dual Ising
weights.  The constant is exactly the product of the local opening parameters;
no graph-cardinality factor is lost. -/
theorem prod_coupling_mul_partition_le_openWeight [Fintype E] [DecidableEq V] [Fintype V]
    (u v : E → V) (a : E → ℝ) (ha₀ : ∀ e, 0 ≤ a e) (ha₁ : ∀ e, a e ≤ 1)
    (K : Finset E) :
    (∏ e ∈ K, a e) * isingPartition u v a ≤ openWeight u v a K := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simp [openWeight_empty]
  | @insert q K hq ih =>
      rw [Finset.prod_insert hq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (ha₀ q)).trans
        (coupling_mul_openWeight_le_openWeight_insert u v a ha₀ ha₁ K q hq)

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy
