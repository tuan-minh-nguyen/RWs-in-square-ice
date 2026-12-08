import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Averages over disjoint sets of signs

We group the sign assignments by the disjoint sets on which the functions
depend and take the finite product average.
-/

open scoped BigOperators
open Classical

namespace SquareIce.ComponentSigns

noncomputable section

private lemma expect_prod_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → ℝ) :
    (𝔼 a : (i : ι) → α i, ∏ i, f i (a i)) = ∏ i, 𝔼 a : α i, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]
  rw [Fintype.prod_sum]

private lemma expect_apply_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (i : ι) (f : α i → ℝ) :
    (𝔼 a : (j : ι) → α j, f (a i)) = 𝔼 a : α i, f a := by
  let e := Equiv.piSplitAt i α
  calc
    _ = 𝔼 b : α i × ((j : {j : ι // j ≠ i}) → α j.1), f b.1 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Finset.expect_const Finset.univ_nonempty]

/-- Functions of disjoint subsets of a uniform Boolean assignment have
factorized product expectation. -/
theorem expect_prod_of_dependsOn_disjoint
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (B : ι → Set α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (f : ι → (α → Bool) → ℝ)
    (hf : ∀ i ε τ, (∀ a ∈ B i, ε a = τ a) → f i ε = f i τ) :
    (𝔼 ε : α → Bool, ∏ i, f i ε) = ∏ i, 𝔼 ε : α → Bool, f i ε := by
  let owner (a : α) : Option ι := if h : ∃ i, a ∈ B i then some (Classical.choose h) else none
  have howner {a : α} {i : ι} (ha : a ∈ B i) : owner a = some i := by
    have h : ∃ j, a ∈ B j := ⟨i, ha⟩
    rw [show owner a = some (Classical.choose h) from dif_pos h]
    congr 1
    by_contra hne
    exact Set.disjoint_left.mp (hB hne) (Classical.choose_spec h) ha
  let e := Equiv.piCongrFiberwise (f := owner) (γ₁ := fun _ => Bool)
    (γ₂ := fun j => {a : α // owner a = j} → Bool) fun _ => Equiv.refl _
  let g (j : Option ι) (v : {a : α // owner a = j} → Bool) : ℝ :=
    j.elim 1 fun i => f i (fun a => if ha : owner a = j then v ⟨a, ha⟩ else false)
  have heval (i : ι) (ε : α → Bool) : g (some i) (e ε (some i)) = f i ε := by
    apply hf i
    intro a ha
    simp [e, howner ha]
  calc
    _ = 𝔼 v : (j : Option ι) → ({a : α // owner a = j} → Bool), ∏ j, g j (v j) := by
      apply Fintype.expect_equiv e
      intro ε
      simp only [Fintype.prod_option, heval]
      exact (one_mul _).symm
    _ = ∏ j : Option ι, 𝔼 v : {a : α // owner a = j} → Bool, g j v := expect_prod_pi g
    _ = _ := by
      rw [Fintype.prod_option]
      simp only [show (𝔼 v : {a : α // owner a = none} → Bool, g none v) = 1 from
        Fintype.expect_const 1, one_mul]
      apply Finset.prod_congr rfl
      intro i _
      have hm := expect_apply_pi (α := fun j => {a : α // owner a = j} → Bool)
        (some i) (g (some i))
      exact hm.symm.trans (Fintype.expect_equiv e _ _ (fun ε => (heval i ε).symm)).symm


end

end SquareIce.ComponentSigns
